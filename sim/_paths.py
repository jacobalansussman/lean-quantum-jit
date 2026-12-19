"""Repo-relative default paths shared by the benchmark scripts.

Every default can be overridden from the environment:

    QJIT_LEAN_BIN     path to the `lean` executable (default: first of $PATH, ~/.elan/bin)
    QJIT_LEAN_ROOT    the Lake project directory     (default: <repo>/lean)
    QJIT_RESULTS_DIR  where result JSON is written   (default: <repo>/results)
    QJIT_WORK_DIR     scratch dir for generated certificates (default: <tmp>/qjit_work)
"""
from __future__ import annotations

import os
import shutil
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_ROOT = Path(os.environ.get("QJIT_LEAN_ROOT", REPO_ROOT / "lean"))
RESULTS_DIR = Path(os.environ.get("QJIT_RESULTS_DIR", REPO_ROOT / "results"))
WORK_DIR = Path(os.environ.get("QJIT_WORK_DIR", Path(tempfile.gettempdir()) / "qjit_work"))


def find_lean_bin() -> str:
    """Locate `lean` without assuming a particular machine layout."""
    env = os.environ.get("QJIT_LEAN_BIN")
    if env:
        return env
    found = shutil.which("lean")
    if found:
        return found
    elan = Path.home() / ".elan" / "bin" / "lean"
    if elan.exists():
        return str(elan)
    return "lean"  # fails loudly at the first subprocess call if Lean is not installed


LEAN_BIN = find_lean_bin()


def work_file(name: str) -> Path:
    """A path inside WORK_DIR (created on demand) for a generated certificate."""
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    return WORK_DIR / name
