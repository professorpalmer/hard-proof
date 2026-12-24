"""The languages of source files: which ones hpflow reads, and which ones it cannot read.

hpflow finds its targets in a language that it reads (see `READ`). A changed file in another programming language
holds code too, and no reviewer reads it. Such a file must leave a not-reviewed row, so that `hpf gate` does not pass
on code that nobody read. Documentation, data, pictures and lock files are not code, and they leave no row.
"""
from __future__ import annotations

from pathlib import Path, PurePosixPath
from typing import Any, Dict, List, Optional, Tuple

# The languages that hpflow reads: a target finder, a repro runner and briefs for each.
READ = {".py": "python", ".rs": "rust", ".blood": "blood",
        ".ts": "typescript", ".tsx": "typescript", ".mts": "typescript", ".cts": "typescript",
        ".js": "typescript", ".jsx": "typescript", ".mjs": "typescript", ".cjs": "typescript"}

# A declaration file of TypeScript holds no code.
DECLARATION_SUFFIXES = (".d.ts", ".d.mts", ".d.cts")
# The manifest files of Blood have the suffix of its source files, and hold settings.
MANIFESTS = ("package.blood", "workspace.blood")

# Programming languages that hpflow does not read. A changed file with one of these extensions is code with no review.
UNREAD = {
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
    """The language that hpflow reads in the file `path` ("python", "rust", "typescript", "blood"), or None. A
    declaration file of TypeScript (`.d.ts`) and a manifest of Blood (`package.blood`) hold no code."""
    name = PurePosixPath(path).name.lower()
    if name.endswith(DECLARATION_SUFFIXES) or name in MANIFESTS:
        return None
    return READ.get(suffix(path))


def unread_language(path: str) -> Optional[str]:
    """The name of the programming language of `path` when hpflow does not read it, else None. Data, documentation,
    pictures and lock files give None. A declaration file of TypeScript (`.d.ts`) holds no code."""
    if suffix(path) in READ:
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
                or name.lower().endswith("_test.py") or name == "conftest.py")
    if any(p.lower() in TEST_FOLDERS for p in parts[:-1]):
        return True
    stem = name.lower()
    if suffix(path) == ".blood" and (stem == "tests.blood" or stem.endswith(("_tests.blood", "_spec.blood"))):
        # The names that the Blood compiler takes for test files.
        return True
    # `a.test.ts`, `a.spec.tsx`, `a_test.go`, `a_test.rs` (a common name of a test module file in Rust).
    return any(f".{w}." in stem for w in ("test", "spec")) or PurePosixPath(stem).stem.endswith("_test")


# ---------------------------------------------------------------- one model of each language
#
# A target is a function of a file: its qualified name, its lines, and `nth` (see `commands.functions_of`). Each step
# (targets, review, verify, fix, fix check, gate, ledger) reads a file only through the `Language` of the file, so a
# new language is one new subclass and one row of `READ`, with no new branch in the steps.


class Language:
    """The parts of the ladder that depend on the language of a file. The steps call only these methods."""

    name = ""
    # The suffix of a repro file (`finding_<n>.py`, `claim_<k>.py`).
    repro_suffix = ".py"
    # The extra seconds of a test command for the build of the code (none for Python, a cargo build for Rust).
    build_timeout = 0.0
    # The names that the error text gives for the languages that hpflow reads.
    title = ""

    # ---- targets

    # `path`: the file in the repository. `repo`: the repository folder with its installed tools, which a parse can
    # need (the `typescript` package). Python and Rust read neither. With `reads_tree` the parse of one file reads the
    # other files of its package too: then `repo` is a folder with the tree that the text of the file is from.
    reads_tree = False

    def unavailable(self, path: str, repo: Any) -> Optional[str]:
        """Why hpflow cannot read `path` on this machine (a missing tool), or None."""
        return None

    def repro_home_missing(self, path: str, tree: Any, repo: Any = None) -> Optional[str]:
        """Why no repro can run for a function of `path` in the tree `tree` of the repository `repo` (no crate holds
        the file, or no test runner is there), or None. A reviewer of such a file gives no claim that a repro can
        show, so the file is not reviewed."""
        return None

    def probe_snippet(self, path: str, import_root: str) -> Optional[str]:
        """A repro whose `run()` only loads the file `path` (its suffix is `repro_suffix`), or None when no repro of
        this language can name the file. `targets` runs it once for each file with a target: when it does not run,
        no repro of a function of the file can run, so the file is not reviewed."""
        return None

    def functions_of(self, path: str, text: str, repo: Any = None) -> List[Dict[str, Any]]:
        raise NotImplementedError

    def parses(self, path: str, text: str, repo: Any = None) -> bool:
        raise NotImplementedError

    def function_source(self, path: str, text: str, name: str, nth: int = 1, repo: Any = None) -> Optional[str]:
        raise NotImplementedError

    # ---- briefs and repros

    def brief(self, text: str) -> str:
        """The brief `text` (written for Python) for a target in a file of this language."""
        return text

    def run_repro(self, tree: Any, snippet: Any, file: Optional[str], home: Any, python: str, timeout: float,
                  import_root: str, also: Any, repo: Any = None) -> Dict[str, Any]:
        raise NotImplementedError

    # ---- mutants

    def mutants(self, path: str, source: str, name: str, limit: int, seed: int, nth: int,
                repo: Any = None) -> Tuple[List[Dict[str, Any]], int, int, Optional[int]]:
        """(the mutants, the number of sites, the limit that applies, the exit code of a mutant that does not build or
        None)."""
        raise NotImplementedError

    # ---- fix

    def test_file(self, file: str, tests_dir: str, slug: str, tree: Any = None) -> str:
        """The path of the regression test file of a fix of `file`."""
        raise NotImplementedError

    def fix_spec(self, out: Any, info: Any, audit: Dict[str, Any]) -> Dict[str, Any]:
        """The fields of spec.json that this language adds, and its scripts in `info` (see `fixcheck`)."""
        return {}

    def fix_brief_fields(self, spec: Dict[str, Any], audit: Dict[str, Any], file: str, test_file: str) -> Dict[str, str]:
        """`test_run` (the command that runs the new test file) and `module_line` of the fix briefs."""
        raise NotImplementedError

    def related_test_files(self, spec: Dict[str, Any], tree: Any, file: str, test_file: Any) -> List[Any]:
        """The test files that the fix check runs for `file`, which the write scope of the fix needs. Empty when the
        tests sit in the source files."""
        return []

    # ---- fix check (a separate process: it reads spec.json)

    def is_source(self, path: str) -> bool:
        """True for a source file of this language that is not a test file."""
        raise NotImplementedError

    def test_command(self, spec: Dict[str, Any], file: str, tests: List[str]) -> str:
        """The shell command that runs the test files `tests` of a fix of `file`."""
        raise NotImplementedError

    def red_failed(self, red: Dict[str, Any]) -> bool:
        """True when the run of the new test file on the old code failed, so the test shows the bug."""
        return bool(red["failed"])

    def suite_problems(self, spec: Dict[str, Any], tree: Any, files: List[str], test_file: Any,
                       run_tests: Any) -> Tuple[List[str], List[str]]:
        """Run the tests of the repository that the changed source files `files` reach: (problems, skipped files)."""
        raise NotImplementedError

    def keep_test_link(self, spec: Dict[str, Any], tree: Any, old: Dict[str, Optional[str]]) -> None:
        """Change `old` (the source files before the fix) so the new test file still runs on them."""

    # ---- ledger

    def ledger_command(self, audit: Dict[str, Any], file: str, test_file: str, tree: Any) -> str:
        from .common import shell_quote
        return audit["test_cmd"].format(python="{python}", tests=shell_quote(test_file))


class Python(Language):
    name, title, repro_suffix = "python", "Python", ".py"

    def probe_snippet(self, path, import_root):
        # A repro imports the module by its dotted name from the import root. A file outside the import root, or with
        # a folder or a name that is no identifier (`my-tool.py`), has no such name: then there is no probe.
        rel = PurePosixPath(path)
        if import_root:
            root = PurePosixPath(import_root)
            if root not in rel.parents:
                return None
            rel = rel.relative_to(root)
        parts = list(rel.with_suffix("").parts)
        if parts and parts[-1] == "__init__":
            parts.pop()
        if not parts or not all(p.isidentifier() for p in parts):
            return None
        return f"import importlib\n\n\ndef run():\n    importlib.import_module({'.'.join(parts)!r})\n    return 'loaded'\n"

    def functions_of(self, path, text, repo=None):
        from .commands import functions_of
        return functions_of(text)

    def parses(self, path, text, repo=None):
        from .commands import parse_module
        return parse_module(text) is not None

    def function_source(self, path, text, name, nth=1, repo=None):
        from .mutation import function_source
        return function_source(text, name, nth)

    def run_repro(self, tree, snippet, file, home, python, timeout, import_root, also, repo=None):
        from .common import run_snippet
        return run_snippet(tree, snippet, home, python, timeout=timeout, import_root=import_root, also=also)

    def mutants(self, path, source, name, limit, seed, nth, repo=None):
        from .mutation import mutant_files
        mutants, sites = mutant_files(source, name, limit, seed, nth)
        return mutants, sites, limit, None

    def test_file(self, file, tests_dir, slug, tree=None):
        return f"{tests_dir}/test_hpfix_{slug.replace('-', '_')}.py"

    def fix_brief_fields(self, spec, audit, file, test_file):
        from .common import shell_quote
        # Quoted as `test_command` does, so a python path with a space stays one argument.
        return {"test_run": audit["test_cmd"].format(python=shell_quote(audit["python"]), tests=shell_quote(test_file)),
                "module_line": ""}

    def related_test_files(self, spec, tree, file, test_file):
        from .fixcheck import related_tests
        return related_tests(spec, tree, file, test_file)

    def is_source(self, path: str) -> bool:
        from .fixcheck import is_test_name
        return language_of(path) == self.name and not is_test_name(path)

    def test_command(self, spec, file, tests):
        from .common import shell_quote
        return spec["test_cmd"].format(python=shell_quote(spec["python"]), tests=" ".join(shell_quote(t) for t in tests))

    def suite_problems(self, spec, tree, files, test_file, run_tests):
        from .fixcheck import python_suite_problems
        return python_suite_problems(spec, tree, files, test_file, run_tests)


class Rust(Language):
    name, title, repro_suffix = "rust", "Rust", ".rs"

    def probe_snippet(self, path, import_root):
        # The repro is a test module of the file: when it builds and runs, the file is a module of a test target.
        return "fn run() -> String {\n    String::from(\"loaded\")\n}\n"

    def repro_home_missing(self, path, tree, repo=None):
        from . import rust
        return rust.no_crate(tree, path)

    @property
    def build_timeout(self) -> float:  # type: ignore[override]
        from . import rust
        return rust.BUILD_TIMEOUT

    def functions_of(self, path, text, repo=None):
        from . import rust
        return rust.functions_of(text)

    def parses(self, path, text, repo=None):
        from . import rust
        return rust.parses(text)

    def function_source(self, path, text, name, nth=1, repo=None):
        from . import rust
        return rust.function_source(text, name, nth)

    def brief(self, text: str) -> str:
        from .briefs import RUST_PARTS
        for old, new in RUST_PARTS:
            text = text.replace(old, new)
        return text

    def run_repro(self, tree, snippet, file, home, python, timeout, import_root, also, repo=None):
        from . import rust
        return rust.run_repro(tree, snippet, file, home, timeout)

    def mutants(self, path, source, name, limit, seed, nth, repo=None):
        # A Rust mutant is made from tokens, so it can fail to compile: the test command then gives
        # `rust.BUILD_FAILED`, and the mutant is invalid, not killed. Each Rust mutant is a new build, so the limit is
        # lower.
        from . import rust
        limit = min(limit, rust.MUTANT_LIMIT)
        mutants, sites = rust.mutant_files(source, name, limit, seed, nth)
        return mutants, sites, limit, rust.BUILD_FAILED

    def test_file(self, file, tests_dir, slug, tree=None):
        # A Rust test file is a module of the crate: it sits beside the file, which declares it.
        from . import rust
        return rust.test_file_for(file)

    def fix_spec(self, out, info, audit):
        """The shell command that builds the crate and runs its tests (`cargo_test.py` of the info folder, then the
        file and the filter)."""
        import sys
        from . import rust
        from .commands import WINDOWS, check_script
        from .common import shell_quote
        (info / "cargo_test.py").write_text(check_script(info, "hpflow.rust", ["test"]), encoding="utf-8")
        utf8 = " -X utf8" if WINDOWS else ""
        command = (f"{shell_quote(sys.executable)}{utf8} {shell_quote(str(info / 'cargo_test.py'))} "
                   f"--target-dir {shell_quote(str(rust.target_dir_of(out)))}")
        return {"language": "rust", "rust_test": command}

    def fix_brief_fields(self, spec, audit, file, test_file):
        from . import rust
        return {"test_run": self.test_command(spec, file, [test_file]), "module_line": rust.module_line(file, test_file)}

    def is_source(self, path):
        return language_of(path) == self.name and not is_test_path(path)

    def test_command(self, spec, file, tests):
        """Build the crate of `file` and run its tests: with a test file, only the tests of that regression test file
        (see `rust.test_filter`). A Rust test file is a module of the crate: cargo runs it by its module path."""
        from . import rust
        from .common import shell_quote
        return spec["rust_test"] + " " + shell_quote(file) + (" " + shell_quote(rust.test_filter(tests[0])) if tests else "")

    def red_failed(self, red):
        # No test ran: the filter found no test, which does not show the bug.
        from . import rust
        return red["exit_code"] not in (0, rust.NO_TESTS, None) or bool(red.get("timed_out"))

    def suite_problems(self, spec, tree, files, test_file, run_tests):
        """Run each test of each crate that holds a changed Rust file. A crate with no test is no failure."""
        from . import rust
        from .common import run_group
        seen = set()
        for f in dict.fromkeys(files):
            # A deleted or renamed file counts too: the crate that held it is found from its folder.
            found = rust.crate_of(tree, f)
            key = (found[0], tuple(rust.target_args(found[1], f, tree))) if found else None
            if key is None or key in seen:
                continue
            seen.add(key)
            code, out, err = run_group(self.test_command(spec, f, []), tree, int(1500 + rust.BUILD_TIMEOUT), shell=True)
            if code not in (0, rust.NO_TESTS):
                return [f"tests of the crate {found[0]} fail after the change:\n" + (out + err)[-2000:]], []
        return [], []

    def keep_test_link(self, spec, tree, old):
        # The new test file is a module of the fixed file: the lines that declare it stay, else no test runs.
        from . import rust
        line = rust.module_line(spec["file"], spec["test_file"])
        try:
            fixed = (tree / spec["file"]).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            fixed = ""
        # Compare with plain line ends: a file with CRLF line ends holds the lines with "\r\n".
        plain = line.strip()
        before = old.get(spec["file"])
        if plain in fixed.replace("\r\n", "\n") and before is not None and plain not in before.replace("\r\n", "\n"):
            old[spec["file"]] = before.rstrip("\r\n") + ("\r\n\r\n" if "\r\n" in before else "\n\n") + line

    def ledger_command(self, audit, file, test_file, tree):
        # A plain cargo command: the ledger runs it in the repository later, with the build settings of the user.
        import shlex
        from . import rust
        found = rust.crate_of(tree, file)
        if not found:
            return super().ledger_command(audit, file, test_file, tree)
        return shlex.join(["cargo", "test", "-p", found[0], *rust.target_args(found[1], file, tree), "--",
                           rust.test_filter(test_file)])


class TypeScript(Language):
    """TypeScript and JavaScript (`.ts`, `.tsx`, `.js`, `.jsx` and the module forms), React components included. See
    `hpflow/ts.py`."""

    name, title, repro_suffix = "typescript", "TypeScript, JavaScript", ".ts"

    def probe_snippet(self, path, import_root):
        import json
        return (f"import * as m from {json.dumps('./' + PurePosixPath(path).name)};\n\n"
                "export function run() {\n  return typeof m;\n}\n")

    @property
    def build_timeout(self) -> float:  # type: ignore[override]
        from . import ts
        return ts.START_TIMEOUT

    def _ts_dir(self, path: str, repo: Any) -> Any:
        from . import ts
        return ts.find_typescript(repo, path)

    def repro_home_missing(self, path, tree, repo=None):
        from . import ts
        return ts.no_runner(tree, repo, path)

    def unavailable(self, path, repo):
        from . import ts
        try:
            self._ts_dir(path, repo)
            ts.node()
        except ts.Unavailable as e:
            return str(e)
        return None

    def functions_of(self, path, text, repo=None):
        from . import ts
        try:
            return ts.functions_of(text, path, self._ts_dir(path, repo))
        except ts.Unavailable:
            return []

    def parses(self, path, text, repo=None):
        from . import ts
        try:
            return ts.parses(text, path, self._ts_dir(path, repo))
        except ts.Unavailable:
            return False

    def function_source(self, path, text, name, nth=1, repo=None):
        from . import ts
        try:
            return ts.function_source(text, path, name, nth, self._ts_dir(path, repo))
        except ts.Unavailable:
            return None

    def brief(self, text: str) -> str:
        from .briefs import TS_PARTS
        for old, new in TS_PARTS:
            text = text.replace(old, new)
        return text

    def run_repro(self, tree, snippet, file, home, python, timeout, import_root, also, repo=None):
        from . import ts
        return ts.run_repro(tree, snippet, file, home, timeout, repo)

    def mutants(self, path, source, name, limit, seed, nth, repo=None):
        # Each mutant is a new vitest start, so the limit is lower. The sites come from the syntax tree, so each
        # mutant parses: no mutant is invalid.
        from . import ts
        limit = min(limit, ts.MUTANT_LIMIT)
        try:
            mutants, sites = ts.mutant_files(source, path, name, limit, seed, nth, self._ts_dir(path, repo))
        except ts.Unavailable as e:
            raise ValueError(str(e))
        return mutants, sites, limit, None

    def test_file(self, file, tests_dir, slug, tree=None):
        from . import ts
        return ts.test_file_for(file)

    def fix_spec(self, out, info, audit):
        """The shell command that runs vitest in the package of the fixed file (`ts_test.py` of the info folder, then
        the file and the tests), with the `node_modules` of the repository."""
        import sys
        from .commands import WINDOWS, check_script
        from .common import shell_quote
        (info / "ts_test.py").write_text(check_script(info, "hpflow.ts", ["test"]), encoding="utf-8")
        utf8 = " -X utf8" if WINDOWS else ""
        command = (f"{shell_quote(sys.executable)}{utf8} {shell_quote(str(info / 'ts_test.py'))} "
                   f"--repo {shell_quote(str(audit['repo']))}")
        return {"language": "typescript", "ts_test": command, "repo": str(audit["repo"])}

    def fix_brief_fields(self, spec, audit, file, test_file):
        return {"test_run": self.test_command(spec, file, [test_file]), "module_line": ""}

    def is_source(self, path):
        return language_of(path) == self.name and not is_test_path(path)

    def test_command(self, spec, file, tests):
        from .common import shell_quote
        return " ".join([spec["ts_test"], shell_quote(file), *(shell_quote(t) for t in tests)])

    def red_failed(self, red):
        # No test ran: the new test file was not found, which does not show the bug.
        from . import ts
        return red["exit_code"] not in (0, ts.NO_TESTS, None) or bool(red.get("timed_out"))

    def suite_problems(self, spec, tree, files, test_file, run_tests):
        """Run the tests of the package that import a changed file (`vitest related`). No such test is no failure."""
        from . import ts
        from .common import run_group, shell_quote
        root = Path(tree).resolve()
        # The changed files can be in more than one package: the tests of each package run with its own vitest.
        groups: Dict[Path, List[str]] = {}
        for f in dict.fromkeys(files):
            groups.setdefault(ts.package_dir(root, f) or root, []).append(f)
        for changed in groups.values():
            sources = [f for f in changed if (root / f).is_file()]
            if len(sources) < len(changed):
                # A deleted or renamed file is in no module graph, so `vitest related` cannot find the tests that
                # still import it: each test of the package runs.
                command = " ".join([spec["ts_test"], "--all", shell_quote(changed[0])])
            else:
                command = " ".join([spec["ts_test"], "--related", *(shell_quote(f) for f in [sources[0], *sources])])
            code, out, err = run_group(command, tree, int(1500 + ts.START_TIMEOUT), shell=True)
            if code not in (0, ts.NO_TESTS):
                return ["tests of the repository fail after the change:\n" + (out + err)[-2000:]], []
        return [], []

    def ledger_command(self, audit, file, test_file, tree):
        from . import ts
        return ts.ledger_command(file, test_file)


class Blood(Language):
    """Blood (`.blood`). The compiler gives the definitions of a file. See `hpflow/blood.py`."""

    name, title, repro_suffix = "blood", "Blood", ".blood"
    reads_tree = True

    def probe_snippet(self, path, import_root):
        # hpflow adds the namespace of the file: the repro runs only when the package of the file loads.
        from . import blood
        return f'fn {blood.REPRO_FN}() -> str {{ "loaded" }}\n'

    @property
    def build_timeout(self) -> float:  # type: ignore[override]
        from . import blood
        return blood.BUILD_TIMEOUT

    def unavailable(self, path, repo):
        from . import blood
        try:
            blood.on_path()
        except blood.Unavailable as e:
            return str(e)
        return None

    def repro_home_missing(self, path, tree, repo=None):
        from . import blood
        return blood.not_loaded(tree, path)

    def functions_of(self, path, text, repo=None):
        from . import blood
        try:
            return blood.definitions(repo, path, text)
        except (blood.Unavailable, blood.NotLoaded):
            return []

    def parses(self, path, text, repo=None):
        from . import blood
        try:
            blood.definitions(repo, path, text)
        except (blood.Unavailable, blood.NotLoaded):
            return False
        return True

    def function_source(self, path, text, name, nth=1, repo=None):
        from . import blood
        try:
            return blood.function_source(repo, path, text, name, nth)
        except (blood.Unavailable, blood.NotLoaded):
            return None

    def brief(self, text: str) -> str:
        from .briefs import BLOOD_PARTS
        for old, new in BLOOD_PARTS:
            text = text.replace(old, new)
        return text

    def run_repro(self, tree, snippet, file, home, python, timeout, import_root, also, repo=None):
        from . import blood
        return blood.run_repro(tree, snippet, file, home, timeout, repo)

    def mutants(self, path, source, name, limit, seed, nth, repo=None):
        # Each mutant is a new build, so the limit is lower. One that does not compile is invalid, not killed.
        from . import blood
        limit = min(limit, blood.MUTANT_LIMIT)
        try:
            mutants, sites = blood.mutant_files(repo, path, source, name, limit, seed, nth)
        except (blood.Unavailable, blood.NotLoaded) as e:
            raise ValueError(str(e))
        return mutants, sites, limit, blood.BUILD_FAILED

    def test_file(self, file, tests_dir, slug, tree=None):
        from . import blood
        return blood.test_file_for(file)

    def fix_spec(self, out, info, audit):
        """The shell command that runs the tests of a file (`blood_test.py` of the info folder, then the file and the
        test files). It takes the C files that git does not track from the repository."""
        import sys
        from .commands import WINDOWS, check_script
        from .common import shell_quote
        (info / "blood_test.py").write_text(check_script(info, "hpflow.blood", ["test"]), encoding="utf-8")
        utf8 = " -X utf8" if WINDOWS else ""
        command = (f"{shell_quote(sys.executable)}{utf8} {shell_quote(str(info / 'blood_test.py'))} "
                   f"--repo {shell_quote(str(audit['repo']))}")
        return {"language": "blood", "blood_test": command, "repo": str(audit["repo"])}

    def fix_brief_fields(self, spec, audit, file, test_file):
        return {"test_run": self.test_command(spec, file, [test_file]), "module_line": ""}

    def is_source(self, path):
        return language_of(path) == self.name and not is_test_path(path)

    def test_command(self, spec, file, tests):
        from .common import shell_quote
        return " ".join([spec["blood_test"], shell_quote(file), *(shell_quote(t) for t in tests)])

    def red_failed(self, red):
        # No test ran, which does not show the bug.
        from . import blood
        return red["exit_code"] not in (0, blood.NO_TESTS, None) or bool(red.get("timed_out"))

    def suite_problems(self, spec, tree, files, test_file, run_tests):
        """Run the tests that reach a changed file, in the package of each file. No such test is no failure."""
        from . import blood
        from .common import run_group, shell_quote
        files = list(dict.fromkeys(files))
        here = [f for f in files if (Path(tree) / f).is_file()]
        # A deleted or renamed file reaches no test: then each test of the workspace runs.
        packages: Dict[Any, List[str]] = {}
        for f in files or [spec["file"]]:
            packages.setdefault(blood.package_dir(Path(tree), f), []).append(f)
        whole = not files or len(here) != len(files)
        runs = [["--all", fs[0]] if whole else ["--related", fs[0], *fs]
                for package, fs in packages.items() if package is not None]
        for args in runs:
            command = " ".join([spec["blood_test"], *(shell_quote(a) for a in args)])
            code, out, err = run_group(command, tree, int(blood.RUN_TIMEOUT + blood.BUILD_TIMEOUT), shell=True)
            if code not in (0, blood.NO_TESTS):
                return ["tests of the repository fail after the change:\n" + (out + err)[-2000:]], []
        return [], []

    def ledger_command(self, audit, file, test_file, tree):
        from . import blood
        return blood.ledger_command(file, test_file)


LANGUAGES: Dict[str, Language] = {"python": Python(), "rust": Rust(), "typescript": TypeScript(), "blood": Blood()}


def of(path: str) -> Optional[Language]:
    """The `Language` of the file `path`, or None when hpflow does not read it."""
    name = language_of(path)
    return LANGUAGES[name] if name else None


def named(name: Optional[str]) -> Language:
    """The `Language` of a name in spec.json. A spec with no name is Python (hpflow 0.9)."""
    return LANGUAGES[name or "python"]


def read_titles() -> str:
    return ", ".join(lang.title for lang in LANGUAGES.values())


def reader(path: str) -> Optional[Language]:
    """The `Language` that reads `path`: its own, Python for a name with no suffix, and None for a file in a language
    that hpflow does not read (a `.d.ts` file, a Go file), which holds no code for hpflow."""
    language = of(path)
    if language is None and not suffix(path) and not PurePosixPath(path).name.lower().endswith(DECLARATION_SUFFIXES):
        return LANGUAGES["python"]
    return language


def reads_tree(path: str) -> bool:
    """True when a parse of `path` needs the tree of its text in place of the repository (`Language.reads_tree`)."""
    language = of(path)
    return bool(language and language.reads_tree)


def functions_of(path: str, text: str, repo: Any = None) -> List[Dict[str, Any]]:
    language = reader(path)
    return language.functions_of(path, text, repo) if language else []


def parses(path: str, text: str, repo: Any = None) -> bool:
    """True when the file parses. A file that hpflow does not read holds no code for hpflow, which is no parse
    failure."""
    language = reader(path)
    return language.parses(path, text, repo) if language else True


def function_source(path: str, text: str, name: str, nth: int = 1, repo: Any = None) -> Optional[str]:
    language = reader(path)
    return language.function_source(path, text, name, nth, repo) if language else None


def repro_suffix(path: str) -> str:
    """The suffix of the repro file of a function of `path`."""
    return (of(path) or LANGUAGES["python"]).repro_suffix


def split_spec(spec: str) -> Optional[Tuple[str, str]]:
    """FILE:NAME as (FILE, NAME), or None. The split is at the last colon that is not a part of `::`, so a Rust path
    (`src/a.rs:Shell::act`) keeps its name, and a Python name (`pkg/m.py:Cls.f`) splits as before."""
    for i in range(len(spec) - 1, 0, -1):
        if spec[i] == ":" and spec[i - 1] != ":" and (i + 1 >= len(spec) or spec[i + 1] != ":"):
            if i + 1 < len(spec):
                return spec[:i], spec[i + 1:]
            return None
    return None
