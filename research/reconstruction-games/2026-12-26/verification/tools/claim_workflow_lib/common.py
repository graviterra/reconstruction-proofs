"""Strict serialization and ordinary-file paths shared by claim operations."""
from __future__ import annotations

import hashlib
from contextlib import contextmanager
from contextvars import ContextVar
from functools import wraps
import json
import os
from pathlib import Path
import re
from typing import Any

from evidence_cas import absolute_path, file_record, logical_path, parse_json, regular_bytes, secure_open


class WorkflowError(ValueError):
    """An obligation is missing or an input does not match its frozen identity."""


def canonical(value: Any) -> bytes:
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode()


def digest(value: Any) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


def read_json(path: Path) -> Any:
    return parse_json(regular_bytes(path))


_HASH_TRANSACTION = ContextVar("claim_hash_transaction", default=None)


def _identity(path: Path) -> tuple:
    with secure_open(path) as descriptor:
        info = os.fstat(descriptor)
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def sha(path: Path) -> str:
    cache = _HASH_TRANSACTION.get()
    key = str(path)
    if cache is None:
        return file_record(path)["sha256"]
    if key in cache:
        return cache[key][1]
    before = _identity(path)
    value = file_record(path)["sha256"]
    if before != _identity(path):
        raise WorkflowError("Input changed while hashing: " + key)
    cache[key] = (before, value)
    return value


def hash_transaction(function):
    """Share reads in one validation; check every inode/version again before returning."""
    @wraps(function)
    def wrapped(*args, **kwargs):
        if _HASH_TRANSACTION.get() is not None:
            return function(*args, **kwargs)
        cache = {}
        token = _HASH_TRANSACTION.set(cache)
        try:
            result = function(*args, **kwargs)
            for name, (identity, _) in cache.items():
                if _identity(Path(name)) != identity:
                    raise WorkflowError("Input changed during validation: " + name)
            return result
        finally:
            _HASH_TRANSACTION.reset(token)
    return wrapped


def relative(value: str) -> str:
    try:
        return logical_path(value)
    except (TypeError, ValueError) as error:
        raise WorkflowError(str(error)) from error


def identifier(value: str, *, lean: bool = False) -> str:
    pattern = r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*" if lean else r"[a-z][a-z0-9-]{0,79}"
    if not isinstance(value, str) or not re.fullmatch(pattern, value):
        raise WorkflowError("Invalid identifier: " + repr(value))
    return value


def fields(value: Any, required: set[str], label: str) -> None:
    if not isinstance(value, dict) or set(value) != required:
        raise WorkflowError(f"Unexpected fields in {label}; expected {sorted(required)}")


def write_new(path: Path, data: bytes) -> None:
    with secure_open(path.parent, directory=True) as parent:
        fd = os.open(path.name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=parent)
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)


def write_json(path: Path, value: Any) -> None:
    write_new(path, canonical(value))


def fresh_directory(path: Path) -> None:
    absolute_path(path)
    with secure_open(path.parent, directory=True) as parent:
        os.mkdir(path.name, mode=0o700, dir_fd=parent)


def verify_pins(root: Path, pins: dict[str, str]) -> None:
    for path, expected in pins.items():
        if sha(root / relative(path)) != expected:
            raise WorkflowError("Changed pinned input: " + path)


def validate_hash(value: Any) -> str:
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value):
        raise WorkflowError("Expected SHA-256")
    return value
