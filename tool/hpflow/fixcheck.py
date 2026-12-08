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
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional

from .common import (UsageError, copy_tree, git_status, path_forms, project_python, repro_state, run_group, run_snippet,
                     shell_quote, snapshot_result)

MAX_RELATED_BYTES = 400_000
# The number of related test files in one test command.
RELATED_PART = 12
# Files that a test run leaves. They are not a change of the worker.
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
    return None if changed is None else sorted(p for p in changed if not in_scope(p, scope))


def module_name(file: str) -> str:
    """The name that a test uses for the module of a file: the stem, or for `pkg/__init__.py` the package `pkg`.
    Empty when the file is an `__init__.py` with no folder."""
    path = Path(file)
    return path.parent.name if path.stem == "__init__" else path.stem


def imports_module(source: str, stem: str) -> bool:
    """True when a test file imports the module `stem` in any form: `import mod`, `import pkg.mod`,
    `from pkg.mod import f`, `from mod import f`, `from pkg import a, mod`, with or without `as`.

    The Python parser reads the imports, so the form of the line does not matter. A file that does not parse
    has no import that Python can run, so it is not related."""
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError):
        return False
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            if any(stem in alias.name.split(".") for alias in node.names):
                return True
        elif isinstance(node, ast.ImportFrom):
            if stem in (node.module or "").split(".") or any(alias.name == stem for alias in node.names):
                return True
    return False


def test_command(spec: Dict[str, Any], tests: List[str]) -> str:
    return spec["test_cmd"].format(python=shell_quote(spec["python"]), tests=" ".join(shell_quote(t) for t in tests))


def run_tests(spec: Dict[str, Any], tree: Path, tests: List[str], timeout: int) -> subprocess.CompletedProcess:
    code, out, err = run_group(test_command(spec, tests), tree, timeout, shell=True)
    if code is None:
        return subprocess.CompletedProcess(tests, 124, out, err + f"\nthe tests did not end in {timeout} seconds")
    return subprocess.CompletedProcess(tests, code, out, err)


def check(info: Path, tree: Path) -> Dict[str, Any]:
    spec = json.loads((info / "spec.json").read_text(encoding="utf-8"))
    try:
        python = project_python(spec.get("python"))
    except UsageError as e:
        # With no Python of the project, no repro and no test can run, so nothing shows that the fix is good.
        return {"verdict": "reject", "problems": [str(e)], "large_test_files_not_run": []}
    problems = []
    skipped: List[str] = []
    stray = out_of_scope(tree, spec["scope"]) if spec.get("scope") else []
    if stray is None:
        # No list of the changed files is no proof that the change stays in its scope.
        problems.append("git status failed in the worktree, so the check of the write scope did not run")
    elif stray:
        problems.append("the change touches files outside the write scope (" + ", ".join(spec["scope"]) + "): "
                        + ", ".join(stray[:20]) + ". Put these files back as they were, or delete the new ones")
    # `result_now` was recorded with the home of the audit (`<audit>/home`, next to the snapshot `<audit>/src`),
    # so a repro that reads the home folder gives the same result only with that home.
    home = Path(spec["src"]).parent / "home" if spec.get("src") else info / "home"
    # The snapshot holds only the audit paths, as the gate tree does. So the repros run on those paths of the
    # worktree, with its changed and new files: a file of the commit outside them must not give a new result on
    # unchanged code. A spec.json of an older hpflow has no `paths`: there the audit paths are the scope less the
    # paths that the snapshot does not hold (`tests/**`), and less a folder whose snapshot holds only the entries
    # below it (`tests` for `tests/data`), as the scope adds `tests/**` to each audit. A spec.json with no scope has
    # the top folders of the snapshot. The copy has the name of the worktree.
    where = tree
    if spec.get("src") and Path(spec["src"]).is_dir():
        src = Path(spec["src"])
        paths = [e[:-3] if e.endswith("/**") else e for e in spec.get("scope") or []]
        paths = [p for p in paths if not any(q.startswith(p + "/") for q in paths) or any(
            not any(f"{f.relative_to(src).as_posix()}/".startswith(q + "/") for q in paths if q.startswith(p + "/"))
            for f in (src / p).rglob("*") if f.is_file())]
        paths = spec.get("paths") or paths or [p.name for p in src.iterdir()]
        holder = tempfile.TemporaryDirectory(prefix="hpflow-fixcheck-")
        where = Path(holder.name) / tree.name
        where.mkdir()
        for p in paths:
            if (src / p).exists() and (tree / p).exists():
                (where / p).parent.mkdir(parents=True, exist_ok=True)
                if (tree / p).is_dir():
                    copy_tree(tree / p, where / p)
                else:
                    shutil.copy2(tree / p, where / p)
    for b in spec["bugs"]:
        for r in b["repros"]:
            got = run_snippet(where, info / r["file"], home, python, import_root=spec.get("import_root") or "")
            if got.get("ok") and isinstance(got.get("result"), str):
                # As in the release gate: a path of the tree of the run in a result is the same path of the snapshot.
                if spec.get("src"):
                    got = dict(got, result=snapshot_result(got["result"], where, Path(spec["src"]), r["result_now"]))
                elif any(form in got["result"] for form in path_forms(tree)):
                    # With no snapshot path the result cannot be compared, so it does not show that the bug is closed.
                    problems.append(f"bug {b['id']}: the repro {r['file']} returns a path of the worktree and "
                                    "spec.json has no snapshot path (src) to compare it with")
                    continue
            state = repro_state(got, r["result_now"], r.get("result_flags"))
            # A raised error is checked too: an error of the environment also comes on the unchanged snapshot.
            if state == "new" and spec.get("src") and Path(spec["src"]).is_dir():
                # As in the release gate: the snapshot must still give the stored result from a copy named as this
                # worktree, as a result can hold a part of the path (the name of the root folder) that is not mapped.
                with tempfile.TemporaryDirectory(prefix="hpflow-fixcheck-") as tmp:
                    base = Path(tmp) / tree.name
                    copy_tree(Path(spec["src"]), base)
                    again = run_snippet(base, info / r["file"], home, python, import_root=spec.get("import_root") or "")
                    before = (snapshot_result(again["result"], base, Path(spec["src"]), r["result_now"])
                              if again.get("ok") and isinstance(again.get("result"), str) else None)
                if before != r["result_now"]:
                    if before is None:
                        # The run gave no result text: the error is what it gave.
                        before = again.get("error") if not again.get("ok") else repr(again.get("result"))
                    problems.append(f"bug {b['id']}: the repro {r['file']} gives {str(before)[:150]!r} on a copy of the "
                                    f"code under audit, not {r['result_now'][:150]!r}, so its new result does not show "
                                    "a fix. Make the result independent of the folder that holds the code")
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
    if where != tree:
        holder.cleanup()
    test_file = tree / spec["test_file"]
    if not test_file.exists():
        problems.append(f"the test file {spec['test_file']} does not exist")
    else:
        p = run_tests(spec, tree, [spec["test_file"]], 900)
        if p.returncode != 0:
            problems.append("the new test file fails:\n" + (p.stdout + p.stderr)[-1500:])
        stem = module_name(spec["file"])
        # The stem must be a whole `_`-delimited part of the test name. An underscore at an end of the stem is
        # already a delimiter, so `_utils` still matches `test_utils`.
        part = ("" if stem.startswith("_") else "_") + stem + ("" if stem.endswith("_") else "_")
        # A package can hold its own tests folder (`pkg/tests`), so the test folders (`tests`, `test`, `testing`, as
        # in common.is_test_file) in each folder above the changed file are searched too. The root has no `tests`
        # folder of its own: its tests folder is `tests_dir`.
        dirs = [(tree / (spec.get("tests_dir") or "tests"), True)]
        dirs += [(tree / d / name, True) for d in Path(spec["file"]).parents for name in ("tests", "test", "testing")
                 if d != Path(".") or name != "tests"]
        # A test can sit beside its module (`pkg/test_mod.py`), so each folder above the changed file is searched
        # too. Not its subfolders: they are searched as tests folders, or they hold other modules.
        dirs += [(tree / d, False) for d in Path(spec["file"]).parents]
        seen = set()
        related: Dict[Path, List[str]] = {}
        for tests_dir, deep in ((d, deep) for d, deep in dirs if d.is_dir()):
            find = tests_dir.rglob if deep else tests_dir.glob
            # A file named *_test.py is a test file too (see common.is_test_file).
            for t in sorted(set(find("test_*.py")) | set(find("*_test.py"))):
                if t == test_file or t in seen:
                    continue
                seen.add(t)
                if stem and (part in f"_{t.stem}_" or imports_module(t.read_text(encoding="utf-8-sig", errors="replace"), stem)):
                    if t.stat().st_size > MAX_RELATED_BYTES:
                        # A very large test file can run for a long time. The CI of the repository runs it.
                        skipped.append(t.relative_to(tree).as_posix())
                        continue
                    related.setdefault(t.parent, []).append(t.relative_to(tree).as_posix())
        # Each related test file runs. The parts keep a command line below the limit of the Windows shell.
        # Each folder has commands of its own: pytest stops when two folders hold test files of one name.
        batches = [files[i:i + RELATED_PART] for files in related.values() for i in range(0, len(files), RELATED_PART)]
        for batch in batches:
            p = run_tests(spec, tree, batch, 1500)
            # Exit code 5: no test ran, as for a helper file with a test name. That is no failure.
            if p.returncode not in (0, 5):
                problems.append("tests of the repository fail after the change:\n" + (p.stdout + p.stderr)[-2000:])
                break
    return {"verdict": "accept" if not problems else "reject", "problems": problems, "large_test_files_not_run": skipped}


def main() -> int:
    result = check(Path(sys.argv[1]), Path.cwd())
    print(json.dumps(result, indent=1))
    return 0 if result["verdict"] == "accept" else 1


if __name__ == "__main__":
    sys.exit(main())
