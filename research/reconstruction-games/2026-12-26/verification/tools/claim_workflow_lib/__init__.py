"""Claim workflow controls always execute the source bytes recorded in their identity."""
from __future__ import annotations

import hashlib
import importlib.abc
import importlib.util
from pathlib import Path
import sys

TOOLS = Path(__file__).absolute().parent.parent
LOADED_SOURCE_HASHES: dict[str, str] = {}


def _record_running_source(frame) -> None:
    path = Path(frame.f_code.co_filename).absolute()
    if frame.f_code.co_name != "<module>" or not path.is_relative_to(TOOLS):
        return
    data = path.read_bytes()
    if compile(data, str(path), "exec", dont_inherit=True, optimize=0) != frame.f_code:
        raise RuntimeError("Loaded Python code differs from its pinned source: " + str(path))
    LOADED_SOURCE_HASHES[str(path)] = hashlib.sha256(data).hexdigest()


class _SourceLoader(importlib.abc.Loader):
    def __init__(self, path: Path):
        self.path = path

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        data = self.path.read_bytes()
        LOADED_SOURCE_HASHES[str(self.path)] = hashlib.sha256(data).hexdigest()
        module.__file__ = str(self.path)
        exec(compile(data, str(self.path), "exec", dont_inherit=True, optimize=0), module.__dict__)


class _SourceFinder(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname.startswith("claim_workflow_lib."):
            source = TOOLS / (fullname.replace(".", "/") + ".py")
        elif fullname in {"evidence_cas", "build_lean_project_bounded"}:
            source = TOOLS / (fullname + ".py")
        else:
            return None
        if source.is_file():
            return importlib.util.spec_from_file_location(fullname, source, loader=_SourceLoader(source))
        return None


# Check even this bootstrap's active code object, so stale .pyc bytes cannot acquire
# the current source's hash. Subsequent controls bypass bytecode caches entirely.
_frame = sys._getframe()
while _frame is not None:
    _record_running_source(_frame)
    _frame = _frame.f_back
sys.meta_path.insert(0, _SourceFinder())
