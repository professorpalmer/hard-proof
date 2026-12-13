"""The languages of source files: which ones hpflow reads, and which ones it cannot read.

hpflow finds its targets in a language that it reads (Python). A changed file in another programming language
holds code too, and no reviewer reads it. Such a file must leave a not-reviewed row, so that `hpf gate` does not pass
on code that nobody read. Documentation, data, pictures and lock files are not code, and they leave no row.
"""
from __future__ import annotations

from pathlib import PurePosixPath
from typing import Optional

# The languages that hpflow reads: a target finder, a repro runner and briefs for each.
READ = {".py": "python"}

# Programming languages that hpflow does not read. A changed file with one of these extensions is code with no review.
UNREAD = {
    ".ts": "TypeScript", ".tsx": "TypeScript", ".mts": "TypeScript", ".cts": "TypeScript",
    ".js": "JavaScript", ".jsx": "JavaScript", ".mjs": "JavaScript", ".cjs": "JavaScript",
    ".vue": "Vue", ".svelte": "Svelte",
    ".rs": "Rust", ".go": "Go", ".java": "Java", ".kt": "Kotlin", ".kts": "Kotlin", ".scala": "Scala", ".groovy": "Groovy",
    ".swift": "Swift", ".m": "Objective-C", ".mm": "Objective-C",
    ".c": "C", ".h": "C", ".cc": "C++", ".cpp": "C++", ".cxx": "C++", ".hpp": "C++", ".hh": "C++", ".hxx": "C++",
    ".cs": "C#", ".fs": "F#", ".vb": "Visual Basic",
    ".rb": "Ruby", ".php": "PHP", ".pl": "Perl", ".pm": "Perl", ".lua": "Lua", ".dart": "Dart", ".zig": "Zig",
    ".ex": "Elixir", ".exs": "Elixir", ".erl": "Erlang", ".hs": "Haskell", ".ml": "OCaml", ".clj": "Clojure",
    ".jl": "Julia", ".r": "R", ".nim": "Nim", ".cr": "Crystal", ".pyx": "Cython", ".sol": "Solidity",
    ".sh": "shell", ".bash": "shell", ".zsh": "shell", ".ps1": "PowerShell", ".bat": "batch", ".cmd": "batch",
    ".sql": "SQL", ".wgsl": "WGSL", ".glsl": "GLSL", ".metal": "Metal", ".cu": "CUDA", ".lean": "Lean",
}

# Folders that hold only tests, in each language.
TEST_FOLDERS = ("tests", "test", "testing", "__tests__", "spec", "benches")


def suffix(path: str) -> str:
    return PurePosixPath(path).suffix.lower()


def language_of(path: str) -> Optional[str]:
    """The language that hpflow reads in the file `path` ("python"), or None."""
    return READ.get(PurePosixPath(path).suffix)


def unread_language(path: str) -> Optional[str]:
    """The name of the programming language of `path` when hpflow does not read it, else None. Data, documentation,
    pictures and lock files give None. A declaration file of TypeScript (`.d.ts`) holds no code."""
    if PurePosixPath(path).suffix in READ:
        return None
    name = PurePosixPath(path).name.lower()
    if name.endswith((".d.ts", ".d.mts", ".d.cts")):
        return None
    return UNREAD.get(suffix(path))


def is_test_path(path: str) -> bool:
    """True for a file that holds only tests: a file in a test folder, or a file with the name of a test file in its
    language. Python keeps the rule of hpflow 0.9 (`tests`, `test`, `testing`, `test_*.py`, `*_test.py`,
    `conftest.py`)."""
    parts = PurePosixPath(path).parts
    name = parts[-1] if parts else path
    if suffix(path) == ".py" or not suffix(path):
        return (any(p in ("tests", "test", "testing") for p in parts[:-1]) or name.startswith("test_")
                or name.endswith("_test.py") or name == "conftest.py")
    if any(p in TEST_FOLDERS for p in parts[:-1]):
        return True
    stem = name.lower()
    # `a.test.ts`, `a.spec.tsx`, `a_test.go`, `a_test.rs` (a common name of a test module file in Rust).
    return any(f".{w}." in stem for w in ("test", "spec")) or PurePosixPath(stem).stem.endswith("_test")
