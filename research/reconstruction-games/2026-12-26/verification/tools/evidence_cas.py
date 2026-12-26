"""Offline byte-preserving evidence capture; no subprocesses or acceptance decisions.

Inputs JSON: {"inputs": [{"label": "evidence", "path": "/absolute/tree",
                         "kind": "directory"}, ...]}.
Files use their label as logical path; trees use label/relative/path. Only directories
named __pycache__ are excluded. A failed fresh destination is retained, never reused.
"""

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import gzip
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tarfile


CHUNK = 1024 * 1024
ARCHIVE = "objects.tar.gz"
SCHEMA = "evidence-cas-capture-v1"


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse_json(data):
    return json.loads(data, object_pairs_hook=unique_object)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def absolute_path(value):
    if not isinstance(value, (str, Path)):
        raise ValueError("Path must be text")
    value = str(value)
    path = Path(value)
    if not path.is_absolute() or path.root != "/" or ".." in path.parts or "\0" in value:
        raise ValueError("Expected safe absolute path")
    return path


def logical_path(value):
    if not isinstance(value, str) or not value or "\\" in value or "\0" in value:
        raise ValueError("Invalid logical path")
    path = PurePosixPath(value)
    if path.is_absolute() or any(part in {"", ".", ".."} for part in value.split("/")):
        raise ValueError("Unsafe logical path")
    return value


@contextmanager
def secure_open(path, directory=False):
    """Open each ancestor with O_NOFOLLOW; never traverse a symlink race."""
    path = absolute_path(path)
    fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY)
    try:
        for position, part in enumerate(path.parts[1:]):
            is_directory = directory or position < len(path.parts) - 2
            flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
            if is_directory:
                flags |= os.O_DIRECTORY
            following = os.open(part, flags, dir_fd=fd)
            os.close(fd)
            fd = following
        info = os.fstat(fd)
        if not (stat.S_ISDIR(info.st_mode) if directory else stat.S_ISREG(info.st_mode)):
            raise ValueError("Input is not an ordinary " + ("directory" if directory else "file"))
        yield fd
    finally:
        os.close(fd)


def regular_bytes(path):
    with secure_open(path) as fd:
        with os.fdopen(os.dup(fd), "rb") as stream:
            return stream.read()


def file_record(path):
    with secure_open(path) as fd:
        before = os.fstat(fd)
        digest = hashlib.sha256()
        size = 0
        while block := os.read(fd, CHUNK):
            digest.update(block)
            size += len(block)
        after = os.fstat(fd)
        identity = lambda info: (info.st_dev, info.st_ino, info.st_size,
                                 info.st_mode, info.st_mtime_ns, info.st_ctime_ns)
        if identity(before) != identity(after) or size != after.st_size:
            raise ValueError("File changed during read: " + str(path))
        return {"mode": stat.S_IMODE(after.st_mode), "bytes": size,
                "sha256": digest.hexdigest()}


def inputs_from_config(data, check_filesystem=True):
    config = parse_json(data)
    if not isinstance(config, dict) or set(config) != {"inputs"}:
        raise ValueError("Expected inputs config")
    rows = config["inputs"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("At least one input is required")
    labels = set()
    result = []
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"label", "path", "kind"}:
            raise ValueError("Unexpected input fields")
        label = row["label"]
        if not isinstance(label, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,127}", label):
            raise ValueError("Invalid input label")
        if label in labels:
            raise ValueError("Duplicate input label")
        labels.add(label)
        if row["kind"] not in {"directory", "file"}:
            raise ValueError("Unknown input kind")
        path = absolute_path(row["path"])
        if check_filesystem:
            with secure_open(path, row["kind"] == "directory"):
                pass
        result.append(dict(row))
    return result


def inventory(inputs):
    files, directories, excluded, physical = {}, {}, [], {}

    def add_file(path, logical):
        logical_path(logical)
        if logical in files or logical in directories:
            raise ValueError("Duplicate logical mapping")
        files[logical] = file_record(path)
        physical[logical] = path

    def visit(path, logical):
        logical_path(logical)
        if logical in files or logical in directories:
            raise ValueError("Duplicate logical mapping")
        with secure_open(path, True) as fd:
            directories[logical] = stat.S_IMODE(os.fstat(fd).st_mode)
            with os.scandir(fd) as listing:
                entries = sorted((entry.name, entry.stat(follow_symlinks=False).st_mode)
                                 for entry in listing)
        for name, mode in entries:
            child, key = path / name, logical + "/" + name
            if stat.S_ISDIR(mode):
                if name == "__pycache__":
                    excluded.append(key)
                else:
                    visit(child, key)
            elif stat.S_ISREG(mode):
                add_file(child, key)
            else:
                raise ValueError("Nonordinary input: " + str(child))

    for row in inputs:
        path = Path(row["path"])
        if row["kind"] == "file":
            add_file(path, row["label"])
        else:
            visit(path, row["label"])
    return {"files": files, "directories": directories,
            "excluded_pycache_directories": sorted(excluded)}, physical


def write_json(path, value):
    with path.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(value, indent=2, sort_keys=True) + "\n")


def validate_manifest(manifest):
    if manifest.get("schema") != SCHEMA or manifest.get("status") != "DRAFT_UNSEALED":
        raise ValueError("Not an unsealed capture manifest")
    if manifest.get("acceptance_claimed") is not False:
        raise ValueError("Capture must not claim acceptance")
    files = manifest["inventory"]["files"]
    directories = manifest["inventory"]["directories"]
    expected = {}
    for name, record in files.items():
        logical_path(name)
        if set(record) != {"mode", "bytes", "sha256"}:
            raise ValueError("Invalid file record")
        if type(record["bytes"]) is not int or record["bytes"] < 0:
            raise ValueError("Invalid size")
        if type(record["mode"]) is not int or not 0 <= record["mode"] <= 0o7777:
            raise ValueError("Invalid file mode")
        digest = record["sha256"]
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError("Invalid digest")
        member = "objects/sha256/" + digest
        if member in expected and expected[member] != record["bytes"]:
            raise ValueError("One object has conflicting sizes")
        expected[member] = record["bytes"]
    for name, mode in directories.items():
        logical_path(name)
        if name in files or type(mode) is not int or not 0 <= mode <= 0o7777:
            raise ValueError("Invalid directory record")
    for name in files:
        if any(str(parent) in files for parent in PurePosixPath(name).parents):
            raise ValueError("File used as logical directory")
    labels = {row["label"]: row["kind"] for row in
              inputs_from_config(json.dumps({"inputs": manifest["inputs"]}), False)}
    for name in list(files) + list(directories):
        parts = name.split("/")
        if parts[0] not in labels:
            raise ValueError("Logical path outside input labels")
        if labels[parts[0]] == "file":
            if len(parts) != 1 or name not in files:
                raise ValueError("File input used as directory")
        elif len(parts) == 1 and name not in directories:
            raise ValueError("Directory input missing directory record")
        if any(str(parent) != "." and str(parent) not in directories
               for parent in PurePosixPath(name).parents):
            raise ValueError("Missing logical parent directory")
    for label, kind in labels.items():
        if label not in (files if kind == "file" else directories):
            raise ValueError("Missing input root")
    for name in manifest["inventory"]["excluded_pycache_directories"]:
        logical_path(name)
        path = PurePosixPath(name)
        if path.name != "__pycache__" or str(path.parent) not in directories or name in files or name in directories:
            raise ValueError("Invalid exclusion")
    if any(type(size) is not int or size < 0 for size in manifest["objects"].values()):
        raise ValueError("Invalid object size")
    if manifest["archive"] != ARCHIVE or manifest["objects"] != expected:
        raise ValueError("Object manifest disagreement")
    return expected


def verify_package(destination):
    """Stream every object; never extract filesystem paths from an archive."""
    destination = absolute_path(destination)
    with secure_open(destination, True):
        pass
    manifest_bytes = regular_bytes(destination / "MANIFEST.json")
    manifest = parse_json(manifest_bytes)
    expected = validate_manifest(manifest)
    config = regular_bytes(destination / "INPUTS.json")
    if sha(config) != manifest["inputs_json_sha256"]:
        raise ValueError("Inputs config changed")
    if parse_json(config) != {"inputs": manifest["inputs"]}:
        raise ValueError("Inputs config/manifest disagreement")
    actual_archive = file_record(destination / ARCHIVE)
    if actual_archive["sha256"] != manifest["archive_sha256"]:
        raise ValueError("Archive hash mismatch")
    seen = set()
    with secure_open(destination / ARCHIVE) as fd:
        with os.fdopen(os.dup(fd), "rb") as stream, gzip.GzipFile(fileobj=stream, mode="rb") as unpacked:
            def exact(size):
                data = unpacked.read(size)
                if len(data) != size:
                    raise ValueError("Truncated archive")
                return data

            while True:
                header = exact(tarfile.BLOCKSIZE)
                if header == bytes(tarfile.BLOCKSIZE):
                    if exact(tarfile.BLOCKSIZE) != bytes(tarfile.BLOCKSIZE):
                        raise ValueError("Invalid archive end marker")
                    # Consume through gzip EOF/CRC, including concatenated streams.
                    while trailer := unpacked.read(CHUNK):
                        if any(trailer):
                            raise ValueError("Nonzero archive trailer")
                    break
                member = tarfile.TarInfo.frombuf(header, "utf-8", "strict")
                if header[257:265] != b"ustar\x0000":
                    raise ValueError("Only ordinary USTAR headers are accepted")
                logical_path(member.name)
                if member.name in seen or member.name not in expected:
                    raise ValueError("Duplicate or unexpected archive member")
                if member.type not in {tarfile.REGTYPE, tarfile.AREGTYPE}:
                    raise ValueError("Only plain ordinary object members are accepted")
                if member.size != expected[member.name]:
                    raise ValueError("Archive member size mismatch")
                seen.add(member.name)
                digest, count = hashlib.sha256(), 0
                while count < member.size:
                    block = exact(min(CHUNK, member.size - count))
                    digest.update(block)
                    count += len(block)
                if count != member.size or digest.hexdigest() != member.name.removeprefix("objects/sha256/"):
                    raise ValueError("Archive object bytes mismatch")
                padding = exact((-member.size) % tarfile.BLOCKSIZE)
                if any(padding):
                    raise ValueError("Nonzero member padding")
    if seen != set(expected):
        raise ValueError("Missing archive member")
    if file_record(destination / ARCHIVE) != actual_archive:
        raise ValueError("Archive changed during verification")
    if regular_bytes(destination / "MANIFEST.json") != manifest_bytes or regular_bytes(destination / "INPUTS.json") != config:
        raise ValueError("Package metadata changed during verification")
    return {"logical_files": len(manifest["inventory"]["files"]),
            "objects": len(expected), "archive_sha256": actual_archive["sha256"]}


def capture(config_path, destination):
    config_path, destination = absolute_path(config_path), absolute_path(destination)
    original_config = regular_bytes(config_path)
    inputs = inputs_from_config(original_config)
    for row in inputs:
        path = Path(row["path"])
        if destination == path or destination in path.parents or path in destination.parents:
            raise ValueError("Destination overlaps an input")
    if destination == config_path or destination in config_path.parents:
        raise ValueError("Destination overlaps config")
    with secure_open(destination.parent, True):
        pass
    destination.mkdir(exist_ok=False)
    try:
        before, physical = inventory(inputs)
        with (destination / "INPUTS.json").open("xb") as stream:
            stream.write(original_config)
        objects = {}
        with (destination / ARCHIVE).open("xb") as stream:
            with tarfile.open(fileobj=stream, mode="w:gz", format=tarfile.USTAR_FORMAT) as tar:
                for logical, record in sorted(before["files"].items()):
                    name = "objects/sha256/" + record["sha256"]
                    if name in objects:
                        continue
                    with secure_open(physical[logical]) as fd, os.fdopen(os.dup(fd), "rb") as source:
                        info = tarfile.TarInfo(name)
                        info.size, info.mode, info.mtime = record["bytes"], 0o600, 0
                        tar.addfile(info, source)
                    objects[name] = record["bytes"]
        manifest = {"schema": SCHEMA, "status": "DRAFT_UNSEALED",
                    "created_utc": datetime.now(timezone.utc).isoformat(),
                    "inputs": inputs, "inputs_json_sha256": sha(original_config),
                    "inventory": before, "archive": ARCHIVE,
                    "archive_sha256": file_record(destination / ARCHIVE)["sha256"],
                    "objects": objects, "acceptance_claimed": False}
        write_json(destination / "MANIFEST.json", manifest)
        verified = verify_package(destination)
        after, _ = inventory(inputs)
        if before != after or regular_bytes(config_path) != original_config:
            raise ValueError("Input inventory/config drift during capture")
        write_json(destination / "STATUS.json", {"status": "CAPTURED_UNSEALED",
                   "inputs_stable": True, "verification": verified,
                   "acceptance_claimed": False})
        return verified
    except Exception as error:
        write_json(destination / "STATUS.json", {"status": "CAPTURE_FAILED_UNSEALED",
                   "error": str(error), "acceptance_claimed": False})
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="operation", required=True)
    prepare = sub.add_parser("capture")
    prepare.add_argument("--inputs-json", required=True)
    prepare.add_argument("--output-directory", required=True)
    verify = sub.add_parser("verify")
    verify.add_argument("--package", required=True)
    args = parser.parse_args()
    result = capture(args.inputs_json, args.output_directory) if args.operation == "capture" else verify_package(args.package)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
