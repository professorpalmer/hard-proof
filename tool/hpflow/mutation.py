"""The mutation kill check of a regression test.

The AST mutator `proof/mutate.py` makes each mutant of one function. Here each mutant goes into a copy of the source
file, and the regression test runs on that copy in a child process. A test that fails on a mutant kills it.

A survivor is not a miss: a mutant can be an equivalent edit (the same behavior in other code). So the report lists
each survivor, and only a test that kills no mutant fails the check.
"""
from __future__ import annotations

import ast
import copy
import hashlib
import os
import random
import re
import shutil
import tempfile
import textwrap
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Tuple

from .common import run_group
from .proof import mutate

DEFAULT_LIMIT = 24
DEFAULT_SEED = 1
DEFAULT_TIMEOUT = 60.0
# The folders that a copy of the tree does not need. A test run in the copy uses the Python of the project by its path.
SKIP_PARTS = (".git", ".hg", ".venv", "venv", "node_modules", ".tox", ".nox", "__pycache__", ".pytest_cache",
              ".mypy_cache", ".ruff_cache", ".hpflow")
# The time of a test run changes from run to run, so the output digest does not hold it.
TIMES = re.compile(r"\d+(\.\d+)?\s?(s|sec|seconds)\b")


def find_def(tree: ast.Module, name: str) -> Optional[ast.AST]:
    """The first definition of `name` (`Class.method` for a method) in a module, or None."""
    stack: List[Tuple[List[ast.stmt], str]] = [(list(tree.body), "")]
    while stack:
        body, prefix = stack.pop(0)
        for node in body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and prefix + node.name == name:
                return node
            if isinstance(node, ast.ClassDef):
                stack.append((list(node.body), prefix + node.name + "."))
            elif not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                # A definition in an `if` or a `try` block binds the name in the module or the class.
                inner = [x for _, v in ast.iter_fields(node) if isinstance(v, list) for x in v if isinstance(x, ast.stmt)]
                if inner:
                    stack.append((inner, prefix))
    return None


def function_source(source: str, name: str) -> Optional[str]:
    """The text of the definition of `name`, with its decorators, dedented and with plain line ends. None when the
    file does not parse or has no such definition."""
    try:
        tree = ast.parse(source.lstrip("﻿"))
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    node = find_def(tree, name)
    if node is None:
        return None
    lines = source.lstrip("﻿").replace("\r\n", "\n").replace("\r", "\n").split("\n")
    start = min([node.lineno] + [d.lineno for d in node.decorator_list])
    text = "\n".join(line.rstrip() for line in lines[start - 1:node.end_lineno])
    return textwrap.dedent(text).strip("\n") + "\n"


def source_hash(text: Optional[str]) -> Optional[str]:
    return None if text is None else "sha256:" + hashlib.sha256(text.encode("utf-8", "surrogateescape")).hexdigest()


def mutant_files(source: str, name: str, limit: int, seed: int) -> Tuple[List[Dict[str, Any]], int]:
    """The mutants of the function `name` in the module text `source`.

    Returns (mutants, number of sites). Each mutant: `desc` and `source` (the whole new module text), or `source`
    None and `invalid` when the new module does not compile. Up to `limit` mutants: a sample with `seed` when the
    function has more sites."""
    text = source.lstrip("﻿").replace("\r\n", "\n").replace("\r", "\n")
    tree = ast.parse(text)
    node = find_def(tree, name)
    if node is None:
        raise ValueError(f"no function {name}")
    fn = copy.deepcopy(node)
    fn.decorator_list = []
    all_sites = mutate.sites(fn)
    rng = random.Random(seed)
    chosen = all_sites if len(all_sites) <= limit else rng.sample(all_sites, limit)
    chosen.sort(key=lambda s: (s.index, s.op, str(s.arg)))
    lines = text.split("\n")
    head = lines[node.lineno - 1]
    indent = head[:len(head) - len(head.lstrip())]
    out: List[Dict[str, Any]] = []
    for site in chosen:
        try:
            new, desc = mutate.apply(fn, site)
            body = textwrap.indent(ast.unparse(new), indent)
        except Exception as e:  # noqa: BLE001 - a mutant that cannot be made is invalid, not a crash of the check
            out.append({"desc": f"site {site.index} {site.op}", "source": None, "invalid": f"{type(e).__name__}: {e}"})
            continue
        # The decorators stay in place: only the lines from `def` to the end change.
        module = "\n".join(lines[:node.lineno - 1] + body.split("\n") + lines[node.end_lineno:])
        try:
            compile(module, "<mutant>", "exec", dont_inherit=True)
        except (SyntaxError, ValueError) as e:
            out.append({"desc": desc, "source": None, "invalid": f"{type(e).__name__}: {e}"})
            continue
        out.append({"desc": desc, "source": module})
    return out, len(all_sites)


def scrub(out: str, root: Path) -> str:
    """The output with the path of `root` as `<tree>`. The real path first: on macOS it is longer (`/private/var`)."""
    return out.replace(os.path.realpath(root), "<tree>").replace(str(root), "<tree>")


def output_digest(out: str, root: Path) -> str:
    """A digest of the test output that does not hold the path of the copy or a run time."""
    text = scrub(out, root)
    return "sha256:" + hashlib.sha256(TIMES.sub("<t>", text).encode("utf-8", "surrogateescape")).hexdigest()


def copy_tree(tree: Path, dest: Path) -> None:
    shutil.copytree(tree, dest, symlinks=True, ignore=shutil.ignore_patterns(*SKIP_PARTS, "*.pyc"))


def run_test(command: str, root: Path, timeout: float) -> Dict[str, Any]:
    """Run the test command in `root`. No bytecode: two mutants of one size in one second must not share a cache."""
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    code, out, err = run_group(command, root, timeout, shell=True, env=env)
    text = out + err
    return {"command": command, "exit_code": code, "timed_out": code is None,
            "output_digest": output_digest(text, root), "output_tail": scrub(text, root)[-800:]}


def red_run(tree: Path, command: str, old_files: Dict[str, Optional[str]], timeout: float) -> Dict[str, Any]:
    """Run the test on a copy of `tree` with the source files of `old_files` put back as they were before the fix
    (None: the file was not there). The test must fail there: else it does not show the bug."""
    with tempfile.TemporaryDirectory(prefix="hpflow-red-") as tmp:
        root = Path(tmp) / "tree"
        copy_tree(tree, root)
        for rel, text in old_files.items():
            path = root / rel
            if text is None:
                if path.exists():
                    path.unlink()
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
        got = run_test(command, root, timeout)
    got["failed"] = got["exit_code"] != 0
    return got


def kill_check(tree: Path, file: str, name: str, command: str, limit: int = DEFAULT_LIMIT, seed: int = DEFAULT_SEED,
               timeout: float = DEFAULT_TIMEOUT, log: Optional[Callable[[str], None]] = None) -> Dict[str, Any]:
    """Run the test `command` on each mutant of the function `name` in `file` of `tree`.

    A failed run or a timeout kills the mutant. The result has the counts, the seed, each survivor and the first
    killed mutant as red evidence. `score` counts a timeout as a kill. `score_without_timeouts` leaves the timeouts
    out of the two sides of the ratio."""
    source = (tree / file).read_text(encoding="utf-8")
    result: Dict[str, Any] = {"function": f"{file}:{name}", "seed": seed, "limit": limit, "timeout_seconds": timeout}
    try:
        mutants, n_sites = mutant_files(source, name, limit, seed)
    except (SyntaxError, ValueError) as e:
        result.update(error=f"{type(e).__name__}: {e}", sites=0, mutants=0, killed=0, survived=0, invalid=0,
                      timeouts=0, survivors=[], first_kill=None, score=None, score_without_timeouts=None)
        return result
    killed = survived = invalid = timeouts = 0
    survivors: List[str] = []
    invalids: List[Dict[str, str]] = []
    first_kill: Optional[Dict[str, Any]] = None
    with tempfile.TemporaryDirectory(prefix="hpflow-mut-") as tmp:
        root = Path(tmp) / "tree"
        copy_tree(tree, root)
        target = root / file
        for m in mutants:
            if m["source"] is None:
                invalid += 1
                invalids.append({"mutant": m["desc"], "why": m["invalid"][:200]})
                continue
            target.write_text(m["source"], encoding="utf-8")
            got = run_test(command, root, timeout)
            if log:
                log(f"{m['desc']}: exit {got['exit_code']}")
            if got["exit_code"] == 0:
                survived += 1
                survivors.append(m["desc"])
                continue
            killed += 1
            timeouts += got["timed_out"]
            if first_kill is None:
                first_kill = dict(got, mutant=m["desc"])
        target.write_text(source, encoding="utf-8")
    valid = killed + survived
    result.update(sites=n_sites, mutants=len(mutants), killed=killed, survived=survived, invalid=invalid,
                  timeouts=timeouts, survivors=survivors, invalid_mutants=invalids, first_kill=first_kill,
                  score=round(killed / valid, 4) if valid else None,
                  score_without_timeouts=round((killed - timeouts) / (valid - timeouts), 4) if valid - timeouts else None)
    return result
