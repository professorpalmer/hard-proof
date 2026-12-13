"""The script check after a fix worker. Run it in the worktree of the fix.

    python3 -m hpflow.fixcheck INFO_DIR

1. Each changed file must be in the write scope of the fix.
2. Each repro of a confirmed bug must give a result that is different from the result before the fix.
3. The new test file must pass.
4. The tests of the repository that name the changed module must pass.
"""
from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any, Collection, Dict, List, Optional, Sequence

from . import mutation, slot
from .common import (UsageError, decode_source, target_nth, disk_spelling, git, git_status, project_python, repro_state, run_group,
                     run_repro, shell_quote)
from .ledger import LEDGER

MAX_RELATED_BYTES = 400_000
# The number of related test files in one test command.
RELATED_PART = 12
# Files that a test run leaves. They are not a change of the worker.
# The top-level modules of the standard library. Python 3.9 has no list of them, so there each import counts.
STDLIB = frozenset(getattr(sys, "stdlib_module_names", ()))
CACHE_PARTS = ("__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache")


def changed_files(tree: Path) -> Optional[List[str]]:
    """Each path that differs from the commit of the worktree: changed, added, deleted, renamed or new.
    None when git cannot read the status of the worktree.

    The list has no bytecode file and no file of a cache folder (`CACHE_PARTS`), tracked or not: a test run
    writes them, so they are not a change of the worker."""
    entries = git_status(tree)
    if entries is None:
        return None
    paths: List[str] = []
    for entry in entries:
        paths += [p for p in (entry["path"], entry["source"]) if p]
    return [p for p in paths if not (set(Path(p).parts) & set(CACHE_PARTS)) and not p.endswith(".pyc")]


def in_scope(path: str, scope: List[str]) -> bool:
    for entry in scope:
        if entry.endswith("/**"):
            if path.startswith(entry[:-2]):
                return True
        elif path == entry:
            return True
    return False


def out_of_scope(tree: Path, scope: List[str]) -> Optional[List[str]]:
    """The changed paths that are not in the write scope. None when git cannot read the status of the worktree."""
    changed = changed_files(tree)
    # hpflow writes the ledger into the worktree after an accepted fix. It is not a change of the worker.
    return None if changed is None else sorted(p for p in changed if not in_scope(p, scope) and p != LEDGER)


def module_name(file: str) -> str:
    """The name that a test uses for the module of a file: the stem, or for `pkg/__init__.py` the package `pkg`.
    Empty when the file is an `__init__.py` with no folder."""
    path = Path(file)
    return path.parent.name if path.stem == "__init__" else path.stem


def imports_module(source: str, stem: str, package: Sequence[str] = (), module: Sequence[str] = (),
                   stdlib: Collection[str] = (), exact: Collection[Sequence[str]] = ()) -> bool:
    """True when a test file imports the module `stem` in any form: `import mod`, `import pkg.mod`,
    `from pkg.mod import f`, `from mod import f`, `from pkg import a, mod`, with or without `as`, and a relative
    import (`from .. import f` in `pkg/tests`) that names it. `package`: the folders of the test file, from the root
    of the tree, which a relative import starts from.

    `module`: the path of the module from the root of the tree (`("pkg", "mod")` for `pkg/mod.py`). With it, a
    relative import counts only when it names that module or a name in it. A folder of the test tree that only
    has the name of the stem (`from .helpers import x` in `tests/core`) is not the module `app/core.py`.

    `stdlib`: top-level names of the standard library that the tree does not have. An absolute import below one of
    them (`import os.path`) is not the module `pkg/path.py`.

    `exact`: the dotted paths of the module (from the root of the tree, from the import root). When given, an absolute
    import counts only when it names one of them: `from pkg.b import mod` is not `pkg/a/mod.py`.

    The Python parser reads the imports, so the form of the line does not matter. A file that does not parse
    has no import that Python can run, so it is not related. A file too deep for the parser is not related either."""
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return False
    module = list(module)
    exact = [list(e) for e in exact if e]

    def names(parts: List[str]) -> bool:
        return any(parts[:len(e)] == e for e in exact)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            if exact:
                if any(names(alias.name.split(".")) for alias in node.names):
                    return True
                continue
            if any(stem in alias.name.split(".") and alias.name.split(".")[0] not in stdlib for alias in node.names):
                return True
        elif isinstance(node, ast.ImportFrom):
            if node.level == 0 and node.module == "__future__":
                # A feature of the compiler, not a module.
                continue
            name = (node.module or "").split(".")
            if not node.level and name[0] in stdlib:
                continue
            if node.level and node.level - 1 <= len(package):
                name = [p for p in (*package[:len(package) - node.level + 1], *name) if p]
                if module:
                    if any(c[:len(module)] == module for c in (name, *([*name, a.name] for a in node.names))):
                        return True
                    continue
            if exact and not node.level:
                if names(name) or any(names([*name, a.name]) for a in node.names):
                    return True
                continue
            if stem in name or any(alias.name == stem for alias in node.names):
                return True
    return False


def test_name(stem: str) -> str:
    """The name of a test file without the `test_` prefix or the `_test` suffix that each test file has. So a
    module named `test` does not match each test file."""
    # A file can have both (`test_foo_test.py`).
    if stem.startswith("test_"):
        stem = stem[len("test_"):]
    if stem.endswith("_test"):
        stem = stem[:-len("_test")]
    return stem


def is_test_name(path: str) -> bool:
    """True for a file that is a test by its name (`common.is_test_file` without its folder rule)."""
    name = Path(path).name
    return name.startswith("test_") or name.endswith("_test.py") or name == "conftest.py"


def related_tests(spec: Dict[str, Any], tree: Path, file: str, test_file: Path) -> List[Path]:
    """The test files of the worktree `tree` that test the module `file`: by name, or because they import it."""
    stem = module_name(file)
    # The stem must be a whole `_`-delimited part of the test name. An underscore at an end of the stem is
    # already a delimiter, so `_utils` still matches `test_utils`.
    part = ("" if stem.startswith("_") else "_") + stem + ("" if stem.endswith("_") else "_")
    # A package can hold its own tests folder (`pkg/tests`), so the test folders (`tests`, `test`, `testing`, as
    # in common.is_test_file) in each folder above the changed file are searched too. The root has no `tests`
    # folder of its own: its tests folder is `tests_dir`.
    dirs = [(tree / (spec.get("tests_dir") or "tests"), True)]
    dirs += [(tree / d / name, True) for d in Path(file).parents for name in ("tests", "test", "testing")
             if d != Path(".") or name != "tests"]
    # A test can sit beside its module (`pkg/test_mod.py`), so each folder above the changed file is searched
    # too. Not its subfolders: they are searched as tests folders, or they hold other modules.
    dirs += [(tree / d, False) for d in Path(file).parents]
    # A test of another subpackage (`pkg/sub/tests`) can import the module too, so the folder of the top package is
    # searched as a whole. Not the root: it holds each other folder of the repository (a venv also).
    # Only an import counts there: a test of the same name in another subpackage tests the module of that package.
    top = Path(file).parts[:1] if len(Path(file).parts) > 1 else ()
    dirs += [(tree / top[0], True)] if top else []
    by_import = {tree / top[0]} if top else set()
    # The root `tests` folder when `tests_dir` is another one (`pkg/tests`): a test there can import the module. Only
    # an import counts there, not the name: a test of the same name can test the module of another package.
    root_tests = tree / "tests"
    dirs += [(root_tests, True)] if root_tests != dirs[0][0] else []
    # The spelling on disk: git and the write scope give `Tests/...` for a folder `Tests`.
    dirs = [(tree / disk_spelling(tree, d.relative_to(tree)), deep) for d, deep in dirs]
    root_tests = tree / disk_spelling(tree, "tests")
    by_import = {tree / disk_spelling(tree, d.relative_to(tree)) for d in by_import}
    parts = Path(file).with_suffix("").parts
    module = parts[:-1] if parts[-1:] == ("__init__",) else parts
    # A name of the standard library that the tree also has at its import root can be the module of the tree.
    root = spec.get("import_root") or ""
    base = tree / root
    stdlib = {n for n in STDLIB if not (base / n).exists() and not (base / f"{n}.py").exists()}
    # The changed module itself is a module of the tree, also when the change deleted or renamed it.
    rel = Path(file).relative_to(root) if root and Path(file).is_relative_to(root) else Path(file)
    stdlib.discard(rel.parts[0][:-3] if rel.parts[0].endswith(".py") else rel.parts[0])
    # A module in a folder that is no package (`scripts/statistics.py`) is imported by its own name, with its folder
    # on sys.path: that name is the module of the tree too.
    # The top package of the file: the folders above it that are packages. For `scripts/email/sender.py` it is
    # `email`, for `scripts/statistics/__init__.py` `statistics`. Its name is a module of the tree.
    top, holder = Path(file).stem, Path(file).parent
    if Path(file).name == "__init__.py":
        # The package of the file, also when the change deleted it.
        top, holder = holder.name, holder.parent
    while holder != Path(".") and (tree / holder / "__init__.py").exists():
        top, holder = holder.name, holder.parent
    if top != "__init__":
        stdlib.discard(top)
    # The dotted paths of the module, for the folders where only an exact import counts.
    exact = [tuple(module), tuple(rel.with_suffix("").parts[:-1] if rel.name == "__init__.py" else rel.with_suffix("").parts)]
    seen = set()
    found: List[Path] = []
    for tests_dir, deep in ((d, deep) for d, deep in dirs if d.is_dir()):
        find = tests_dir.rglob if deep else tests_dir.glob
        by_name = (tests_dir != root_tests or root_tests == dirs[0][0]) and (tests_dir, deep) not in [
            (d, True) for d in by_import]
        # A file named *_test.py is a test file too (see common.is_test_file).
        for t in sorted(set(find("test_*.py")) | set(find("*_test.py"))):
            # A link whose target is missing is no test file.
            if t == test_file or t in seen or not t.is_file():
                continue
            seen.add(t)
            # As Python decodes it: a PEP 263 line can name another encoding.
            text = decode_source(t.read_bytes())
            strict = exact if (tests_dir, deep) in [(d, True) for d in by_import] else ()
            if stem and ((by_name and part in f"_{test_name(t.stem)}_")
                         or imports_module(text, stem, t.relative_to(tree).parent.parts, module, stdlib, strict)):
                found.append(t)
    return found


def is_rust(spec: Dict[str, Any]) -> bool:
    return spec.get("language") == "rust"


def rust_command(spec: Dict[str, Any], file: str, test_file: Optional[str] = None) -> str:
    """The shell command that builds the crate of `file` and runs its tests: with `test_file`, only the tests of that
    regression test file (see `rust.test_filter`)."""
    from . import rust
    return spec["rust_test"] + " " + shell_quote(file) + (" " + shell_quote(rust.test_filter(test_file)) if test_file else "")


def test_command(spec: Dict[str, Any], tests: List[str]) -> str:
    if is_rust(spec):
        # A Rust test file is a module of the crate of the fixed file: cargo runs it by its module path.
        return rust_command(spec, spec["file"], tests[0] if tests else None)
    return spec["test_cmd"].format(python=shell_quote(spec["python"]), tests=" ".join(shell_quote(t) for t in tests))


def is_source(spec: Dict[str, Any], f: str) -> bool:
    """True for a source file of the language of the fix that is not a test file."""
    if is_rust(spec):
        from .lang import is_test_path
        return f.endswith(".rs") and not is_test_path(f)
    return f.endswith(".py") and not is_test_name(f)


def run_tests(spec: Dict[str, Any], tree: Path, tests: List[str], timeout: int) -> subprocess.CompletedProcess:
    if is_rust(spec):
        # The build of the crate is a part of the run.
        from . import rust
        timeout = int(timeout + rust.BUILD_TIMEOUT)
    code, out, err = run_group(test_command(spec, tests), tree, timeout, shell=True)
    if code is None:
        return subprocess.CompletedProcess(tests, 124, out, err + f"\nthe tests did not end in {timeout} seconds")
    return subprocess.CompletedProcess(tests, code, out, err)


def drop_caches(here: Path, snap: Optional[Path]) -> None:
    """Remove from the slot `here` each cache folder (`CACHE_PARTS`) and bytecode file that the snapshot `snap` does
    not have. A test run of the fix worker leaves them in the worktree, and the code under test can list its own
    folder: an entry that only the worktree has must not make an unchanged repro give a new result."""
    for root, dirs, files in os.walk(here):
        rel = Path(root).relative_to(here)
        for name in [d for d in dirs if d in CACHE_PARTS]:
            if snap is None or not os.path.lexists(snap / rel / name):
                dirs.remove(name)
                slot.remove(Path(root) / name)
        for name in files:
            # lexists: a link of the snapshot is its entry also when its target is missing.
            if name.endswith(".pyc") and (snap is None or not os.path.lexists(snap / rel / name)):
                (Path(root) / name).unlink()
    # A folder that held only such entries, and that the snapshot does not have, goes too.
    for root, dirs, files in os.walk(here, topdown=False):
        rel = Path(root).relative_to(here)
        if root != str(here) and not os.listdir(root) and (snap is None or not os.path.lexists(snap / rel)):
            os.rmdir(root)


def check(info: Path, tree: Path) -> Dict[str, Any]:
    spec = json.loads((info / "spec.json").read_text(encoding="utf-8"))
    try:
        python = project_python(spec.get("python"))
    except UsageError as e:
        # With no Python of the project, no repro and no test can run, so nothing shows that the fix is good.
        return {"verdict": "reject", "problems": [str(e)], "large_test_files_not_run": []}
    problems = []
    skipped: List[str] = []
    mutation_report: Optional[Dict[str, Any]] = None
    stray = out_of_scope(tree, spec["scope"]) if spec.get("scope") else []
    if stray is None:
        # No list of the changed files is no proof that the change stays in its scope.
        problems.append("git status failed in the worktree, so the check of the write scope did not run")
    elif stray:
        problems.append("the change touches files outside the write scope (" + ", ".join(spec["scope"]) + "): "
                        + ", ".join(stray[:20]) + ". Put these files back as they were, or delete the new ones")
    # `result_now` was recorded in the slot of the audit folder (`<audit>/src`, see `slot.held`) with the home of the
    # audit (`<audit>/home`). `src` of spec.json is the snapshot of the audit folder (`<audit>/snapshot`, or
    # `<audit>/src` from hpflow 0.7 or older), so the audit folder is its parent.
    out = Path(spec["src"]).resolve().parent if spec.get("src") else None
    home = out / slot.HOME if out else info / "home"
    # The check writes the slot. A process that cannot (no write access to the audit folder) cannot run a repro at
    # the path where its result was recorded, so no repro shows the fix.
    no_slot = None
    try:
        snap = slot.snapshot(out) if out else None
    except (OSError, UsageError) as e:
        snap, no_slot = None, f"{type(e).__name__}: {e}"
    # The snapshot holds only the audit paths, as the gate tree does. So the repros run on those paths of the
    # worktree, with its changed and new files: a file of the commit outside them must not give a new result on
    # unchanged code. A spec.json of an older hpflow has no `paths`: there the audit paths are the scope less the
    # paths that the snapshot does not hold (`tests/**`), and less a folder whose snapshot holds only the entries
    # below it (`tests` for `tests/data`), as the scope adds `tests/**` to each audit. A spec.json with no scope has
    # the top folders of the snapshot. With no snapshot, the whole worktree runs.
    paths: Optional[List[str]] = None
    if snap is not None and snap.is_dir():
        paths = [e[:-3] if e.endswith("/**") else e for e in spec.get("scope") or []]
        paths = [p for p in paths if not any(q.startswith(p + "/") for q in paths) or any(
            not any(f"{f.relative_to(snap).as_posix()}/".startswith(q + "/") for q in paths if q.startswith(p + "/"))
            for f in (snap / p).rglob("*") if f.is_file())]
        paths = spec.get("paths") or paths or [p.name for p in snap.iterdir()]
        # A link is a path of the snapshot also when its target is not there.
        paths = [p for p in paths if os.path.lexists(snap / p)]
    import_root = spec.get("import_root") or ""
    for b in spec["bugs"]:
        for r in b["repros"]:
            if out is None:
                # With no audit folder the repro cannot run at the path where its result was recorded, so a result
                # that holds a path cannot be compared.
                problems.append(f"bug {b['id']}: spec.json has no snapshot path (src), so the repro {r['file']} "
                                "cannot run at the path of the audit")
                continue
            if no_slot:
                problems.append(f"bug {b['id']}: the repro {r['file']} cannot run in the slot {out / slot.SLOT} "
                                f"({no_slot[:200]})")
                continue
            # The file that review ran, while it is the same as the copy: a result can hold the path of the repro.
            repro = info / r["file"]
            try:
                if r.get("path") and Path(r["path"]).read_bytes() == repro.read_bytes():
                    repro = Path(r["path"])
            except OSError:
                pass
            # A module that only the snapshot has (the fix removed or renamed it) is a failed import, as in the gate.
            also = [snap / import_root] if snap is not None and snap.is_dir() else []
            try:
                # The worktree runs in the slot. Other fix checks wait for the lock of the slot in turn.
                with slot.held(out, tree, paths) as here:
                    drop_caches(here, snap)
                    got = run_repro(here, repro, home, python, import_root=import_root, also=also, file=spec["file"])
                state = repro_state(got, r["result_now"], r.get("result_flags"))
                again = None
                # A raised error is checked too: an error of the environment also comes on the unchanged snapshot.
                if state == "new" and snap is not None and snap.is_dir():
                    # As in the release gate: a result that changes from run to run is new on each run, so the
                    # snapshot must still give the stored result.
                    with slot.held(out) as here:
                        again = run_repro(here, repro, home, python, import_root=import_root, file=spec["file"])
            except (OSError, UsageError) as e:
                problems.append(f"bug {b['id']}: the repro {r['file']} cannot run in the slot {out / slot.SLOT} "
                                f"({type(e).__name__}: {str(e)[:200]})")
                continue
            if again is not None:
                before = again.get("result") if again.get("ok") and isinstance(again.get("result"), str) else None
                if before != r["result_now"]:
                    if before is None:
                        # The run gave no result text: the error is what it gave.
                        before = again.get("error") if not again.get("ok") else repr(again.get("result"))
                    problems.append(f"bug {b['id']}: the repro {r['file']} gives {str(before)[:150]!r} on the code "
                                    f"under audit, not {r['result_now'][:150]!r}, so its new result does not show "
                                    "a fix. Make the result steady from run to run")
                    continue
            if state == "same":
                problems.append(f"bug {b['id']}: the repro {r['file']} still gives the old result {r['result_now']!r}")
            elif state == "unknown":
                # The release gate does not close a bug on such a repro, so the check does not accept the fix.
                # An ok run has no error: it returned a missing name or ran after a call that did not fit.
                why = (f"{got.get('error')}: {str(got.get('message'))[:200]}" if not got.get("ok")
                       else f"run() returned {got.get('result')!r}" + (f" after {got['not_bound']}" if got.get("not_bound") else ""))
                problems.append(f"bug {b['id']}: the repro {r['file']} does not run after the change "
                                f"({why}). Keep the names that the repro uses")
    test_file = tree / spec["test_file"]
    if not test_file.exists():
        problems.append(f"the test file {spec['test_file']} does not exist")
    else:
        p = run_tests(spec, tree, [spec["test_file"]], 900)
        if p.returncode != 0:
            problems.append("the new test file fails:\n" + (p.stdout + p.stderr)[-1500:])
        elif spec.get("mutation"):
            mutation_report = test_strength(spec, tree)
            problems += mutation_report.pop("problems")
        related: Dict[Path, List[str]] = {}
        # The worker can change more source files than the one of the bug, so the tests of each changed module run.
        # A deleted or renamed module is in the list too (git status gives the old path): a test that still imports
        # it must run.
        # Only a test by its name is left out: a module below a folder named `testing` or `test` can be a product
        # module, and a helper of a tests folder has tests that import it too.
        changed = [f for f in changed_files(tree) or [] if is_source(spec, f)]
        if is_rust(spec):
            # Each test of each crate that a changed Rust file is in.
            rust_crate_tests(spec, tree, [spec["file"], *changed], problems)
        for file in ([] if is_rust(spec) else dict.fromkeys([spec["file"], *changed])):
            for t in related_tests(spec, tree, file, test_file):
                if t.stat().st_size > MAX_RELATED_BYTES:
                    # A very large test file can run for a long time. The CI of the repository runs it.
                    skipped.append(t.relative_to(tree).as_posix())
                    continue
                files = related.setdefault(t.parent, [])
                if t.relative_to(tree).as_posix() not in files:
                    files.append(t.relative_to(tree).as_posix())
        skipped = list(dict.fromkeys(skipped))
        # Each related test file runs. The parts keep a command line below the limit of the Windows shell.
        # Each folder has commands of its own: pytest stops when two folders hold test files of one name.
        batches = [files[i:i + RELATED_PART] for files in related.values() for i in range(0, len(files), RELATED_PART)]
        for batch in batches:
            p = run_tests(spec, tree, batch, 1500)
            # Exit code 5: no test ran, as for a helper file with a test name. That is no failure.
            if p.returncode not in (0, 5):
                problems.append("tests of the repository fail after the change:\n" + (p.stdout + p.stderr)[-2000:])
                break
    result = {"verdict": "accept" if not problems else "reject", "problems": problems, "large_test_files_not_run": skipped}
    if mutation_report is not None:
        result["mutation"] = mutation_report
    return result


def old_sources(spec: Dict[str, Any], tree: Path) -> Dict[str, Optional[str]]:
    """The text before the fix of each changed source file of the worktree (None: the file was not there), decoded
    with the encoding that the file declares (PEP 263). `mutation.source_bytes` gives its bytes back. The new test
    file and the other test files stay as the fix left them."""
    base = spec.get("base") or "HEAD"
    old: Dict[str, Optional[str]] = {}
    for f in changed_files(tree) or []:
        if not is_source(spec, f) or f == spec["test_file"]:
            continue
        code, text = git(tree, "show", f"{base}:{f}")
        # `git` keeps each byte that is not UTF-8 as a surrogate escape, so this gives the bytes of the file back.
        old[f] = mutation.source_text(text.encode("utf-8", "surrogateescape")) if code == 0 else None
    if is_rust(spec):
        # The new test file is a module of the fixed file: the lines that declare it stay, else no test runs.
        from . import rust
        line = rust.module_line(spec["file"], spec["test_file"])
        try:
            fixed = (tree / spec["file"]).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            fixed = ""
        if line.strip() in fixed and old.get(spec["file"]) is not None and line.strip() not in old[spec["file"]]:
            old[spec["file"]] = old[spec["file"]].rstrip("\n") + "\n\n" + line
    return old


def rust_crate_tests(spec: Dict[str, Any], tree: Path, files: List[str], problems: List[str]) -> None:
    """Run each test of each crate that holds a changed Rust file. A crate with no test is no failure."""
    from . import rust
    seen = set()
    for f in dict.fromkeys(files):
        # A deleted or renamed file counts too: the crate that held it is found from its folder.
        found = rust.crate_of(tree, f)
        key = (found[0], tuple(rust.target_args(found[1], f, tree))) if found else None
        if key is None or key in seen:
            continue
        seen.add(key)
        code, out, err = run_group(rust_command(spec, f), tree, int(1500 + rust.BUILD_TIMEOUT), shell=True)
        if code not in (0, rust.NO_TESTS):
            problems.append(f"tests of the crate {found[0]} fail after the change:\n" + (out + err)[-2000:])
            return


def test_strength(spec: Dict[str, Any], tree: Path) -> Dict[str, Any]:
    """Two checks of the new test file.

    1. Red: the test must fail on the code before the fix (the changed source files put back).
    2. Kill: for each fixed function, the test runs on each mutant of the function. The test must kill at least one
       mutant. A survivor can be an equivalent edit, so the report lists the survivors and they do not fail the check."""
    cfg = spec["mutation"]
    timeout = float(cfg.get("timeout") or mutation.DEFAULT_TIMEOUT)
    command = test_command(spec, [spec["test_file"]])
    problems: List[str] = []
    red = mutation.red_run(tree, command, old_sources(spec, tree), max(timeout, 120.0) + (rust_build() if is_rust(spec) else 0))
    if is_rust(spec):
        from . import rust
        # No test ran: the filter found no test, which does not show the bug.
        red["failed"] = red["exit_code"] not in (0, rust.NO_TESTS, None) or bool(red.get("timed_out"))
    if not red["failed"]:
        problems.append(f"the new test file {spec['test_file']} passes on the code before the fix, so it does not show "
                        "the bug. Write a test that fails on the old code")
    # A name and the number of its definition: two definitions of one name are two functions.
    functions = list(dict.fromkeys((b["function"], target_nth(dict(b, file=spec["file"])))
                                   for b in spec["bugs"] if b.get("function")))
    kills = []
    for name, nth in functions:
        k = mutation.kill_check(tree, spec["file"], name, command, int(cfg.get("limit") or mutation.DEFAULT_LIMIT),
                                int(cfg.get("seed", mutation.DEFAULT_SEED)),
                                timeout + (rust_build() if is_rust(spec) else 0), nth=nth)
        kills.append(k)
        valid = k["killed"] + k["survived"]
        if k.get("error"):
            problems.append(f"the mutation check cannot read {spec['file']}:{name} after the fix ({k['error']})")
        elif valid and not k["killed"]:
            problems.append(f"the new test file kills 0 of {valid} mutants of {spec['file']}:{name} (seed {k['seed']}). "
                            "Assert each field and output that the function changes, and try boundary values")
    return {"problems": problems, "red": red, "functions": kills}


def rust_build() -> float:
    """The time of a cargo build, which is a part of each Rust test command."""
    from . import rust
    return rust.BUILD_TIMEOUT


def main() -> int:
    result = check(Path(sys.argv[1]), Path.cwd())
    print(json.dumps(result, indent=1))
    return 0 if result["verdict"] == "accept" else 1


if __name__ == "__main__":
    sys.exit(main())
