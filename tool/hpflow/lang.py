"""The languages of source files: which ones hpflow reads, and which ones it cannot read.

hpflow finds its targets in a language that it reads (Python, Rust). A changed file in another programming language
holds code too, and no reviewer reads it. Such a file must leave a not-reviewed row, so that `hpf gate` does not pass
on code that nobody read. Documentation, data, pictures and lock files are not code, and they leave no row.
"""
from __future__ import annotations

from pathlib import PurePosixPath
from typing import Any, Dict, List, Optional, Tuple

# The languages that hpflow reads: a target finder, a repro runner and briefs for each.
READ = {".py": "python", ".rs": "rust"}

# Programming languages that hpflow does not read. A changed file with one of these extensions is code with no review.
UNREAD = {
    ".ts": "TypeScript", ".tsx": "TypeScript", ".mts": "TypeScript", ".cts": "TypeScript",
    ".js": "JavaScript", ".jsx": "JavaScript", ".mjs": "JavaScript", ".cjs": "JavaScript",
    ".vue": "Vue", ".svelte": "Svelte",
    ".go": "Go", ".java": "Java", ".kt": "Kotlin", ".kts": "Kotlin", ".scala": "Scala", ".groovy": "Groovy",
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
    """The language that hpflow reads in the file `path` ("python", "rust"), or None."""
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


# ---------------------------------------------------------------- one model of a target for each language
#
# A target is a function of a file: its qualified name, its lines, and `nth` (see `commands.functions_of`). The
# functions below give that record, the source of one function and its mutants, for the language of the file. Each
# later step (review, verify, fix check, gate, ledger) reads a target only through them and through `run_repro`.


def functions_of(path: str, text: str) -> List[Dict[str, Any]]:
    if language_of(path) == "rust":
        from . import rust
        return rust.functions_of(text)
    from .commands import functions_of as python_functions
    return python_functions(text)


def parses(path: str, text: str) -> bool:
    if language_of(path) == "rust":
        from . import rust
        return rust.parses(text)
    from .commands import parse_module
    return parse_module(text) is not None


def function_source(path: str, text: str, name: str, nth: int = 1) -> Optional[str]:
    if language_of(path) == "rust":
        from . import rust
        return rust.function_source(text, name, nth)
    from .mutation import function_source as python_source
    return python_source(text, name, nth)


def repro_suffix(path: str) -> str:
    """The suffix of the repro file of a function of `path`: a Rust repro is Rust code, else Python."""
    return ".rs" if language_of(path) == "rust" else ".py"


def split_spec(spec: str) -> Optional[Tuple[str, str]]:
    """FILE:NAME as (FILE, NAME), or None. The split is at the last colon that is not a part of `::`, so a Rust path
    (`src/a.rs:Shell::act`) keeps its name, and a Python name (`pkg/m.py:Cls.f`) splits as before."""
    for i in range(len(spec) - 1, 0, -1):
        if spec[i] == ":" and spec[i - 1] != ":" and (i + 1 >= len(spec) or spec[i + 1] != ":"):
            if i + 1 < len(spec):
                return spec[:i], spec[i + 1:]
            return None
    return None
