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
import io
import os
import random
import re
import shutil
import tempfile
import tokenize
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
TIMES = re.compile(r"\b\d+(\.\d+)?\s?(ms|msec|milliseconds|s|sec|seconds)\b")


def _block_parts(node: ast.AST) -> List[ast.stmt]:
    """The statements in the blocks of a statement: also the bodies of `except` handlers and `match` cases."""
    inner: List[ast.stmt] = []
    for _, value in ast.iter_fields(node):
        if isinstance(value, list):
            for part in value:
                if isinstance(part, ast.stmt):
                    inner.append(part)
                elif isinstance(getattr(part, "body", None), list):
                    inner += [x for x in part.body if isinstance(x, ast.stmt)]
    return inner


def find_def(tree: ast.Module, name: str, nth: int = 1) -> Optional[ast.AST]:
    """Definition number `nth` of `name` (`Class.method` for a method) in a module, in source order, or None.

    The order and the blocks that are read are those of the function list of the audit, so `nth` names the same
    definition there and here."""
    found: List[Tuple[int, int, ast.AST]] = []
    stack: List[Tuple[List[ast.stmt], str]] = [(list(tree.body), "")]
    while stack:
        body, prefix = stack.pop()
        for node in body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if prefix + node.name == name:
                    start = min([node.lineno] + [d.lineno for d in node.decorator_list])
                    found.append((start, len(found), node))
            elif isinstance(node, ast.ClassDef):
                stack.append((list(node.body), prefix + node.name + "."))
            else:
                # A definition in an `if`, `try`, `except` or `case` block binds the name in the module or the class.
                inner = _block_parts(node)
                if inner:
                    stack.append((inner, prefix))
    found.sort(key=lambda f: (f[0], f[1]))
    return found[nth - 1][2] if 0 < nth <= len(found) else None


def _token_facts(text: str) -> Tuple[List[Tuple[int, int]], set]:
    """The positions of each `@` token, and the line numbers that are inside a string that spans lines (not its
    first line). Empty when the text does not tokenize."""
    ats: List[Tuple[int, int]] = []
    inside: set = set()
    spans = (tokenize.STRING, getattr(tokenize, "FSTRING_MIDDLE", -1), getattr(tokenize, "TSTRING_MIDDLE", -1))
    try:
        for tok in tokenize.generate_tokens(io.StringIO(text).readline):
            if tok.exact_type == tokenize.AT:
                ats.append(tok.start)
            elif tok.type in spans and tok.end[0] > tok.start[0]:
                inside.update(range(tok.start[0] + 1, tok.end[0] + 1))
    except (tokenize.TokenError, SyntaxError):
        pass
    return ats, inside


def function_source(source: str, name: str, nth: int = 1) -> Optional[str]:
    """The text of definition `nth` of `name`, from the `@` of its first decorator, with plain line ends. The indent
    of its first line goes away from each line that starts with it, except a line inside a string that spans lines:
    that line is a part of the value. No other space changes. None when the file does not parse or has no such
    definition."""
    text = source.lstrip("\ufeff").replace("\r\n", "\n").replace("\r", "\n")
    try:
        tree = ast.parse(text)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    node = find_def(tree, name, nth)
    if node is None:
        return None
    ats, inside = _token_facts(text)
    # The parse gives the line of a decorator expression, and `@(` can stand on a line of its own before it.
    start = min([node.lineno] + [max([p[0] for p in ats if p < (d.lineno, d.col_offset)], default=d.lineno)
                                 for d in node.decorator_list])
    lines = text.split("\n")
    head = lines[start - 1]
    indent = head[:len(head) - len(head.lstrip())]
    return "\n".join(line[len(indent):] if line.startswith(indent) and row not in inside else line
                     for row, line in enumerate(lines[start - 1:node.end_lineno], start=start)) + "\n"


def indent_code(code: str, indent: str) -> str:
    """`code` with `indent` before each line, but not before a line inside a string that spans lines (a docstring):
    that line is a part of the value of the string."""
    _, inside = _token_facts(code)
    return "\n".join(line if i in inside or not line.strip() else indent + line
                     for i, line in enumerate(code.split("\n"), start=1))


class _NegativeConstants(ast.NodeTransformer):
    """A negative number constant as `-n`: `ast.unparse` writes it with no parentheses, so `(-1) ** x` came out as
    `-1 ** x`, which is `-(1 ** x)`."""

    def visit_Constant(self, node: ast.Constant) -> ast.AST:
        value = node.value
        if isinstance(value, (int, float)) and not isinstance(value, bool) and value < 0:
            return ast.copy_location(ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=-value)), node)
        return node


def source_hash(text: Optional[str]) -> Optional[str]:
    return None if text is None else "sha256:" + hashlib.sha256(text.encode("utf-8", "surrogateescape")).hexdigest()


def mutant_files(source: str, name: str, limit: int, seed: int, nth: int = 1) -> Tuple[List[Dict[str, Any]], int]:
    """The mutants of the function `name` in the module text `source`.

    Returns (mutants, number of sites). Each mutant: `desc` and `source` (the whole new module text), or `source`
    None and `invalid` when the new module does not compile. Up to `limit` mutants: a sample with `seed` when the
    function has more sites."""
    text = source.lstrip("﻿").replace("\r\n", "\n").replace("\r", "\n")
    tree = ast.parse(text)
    node = find_def(tree, name, nth)
    if node is None:
        raise ValueError(f"no function {name}" + (f" (definition {nth})" if nth != 1 else ""))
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
            new = ast.fix_missing_locations(_NegativeConstants().visit(new))
            body = indent_code(ast.unparse(new), indent)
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


def _skip(folder: str, names: List[str]) -> List[str]:
    """The entries of `folder` that a copy leaves out: bytecode, and a folder of SKIP_PARTS. A `venv` folder only
    when it is a virtual environment: a package can have that name."""
    out = []
    for name in names:
        path = Path(folder) / name
        if name.endswith(".pyc") or name == ".git":
            out.append(name)
        elif name in SKIP_PARTS and path.is_dir() and not path.is_symlink():
            if name not in ("venv", ".venv") or (path / "pyvenv.cfg").exists():
                out.append(name)
    return out


def copy_tree(tree: Path, dest: Path) -> None:
    shutil.copytree(tree, dest, symlinks=True, ignore=_skip)


def run_test(command: str, root: Path, timeout: float) -> Dict[str, Any]:
    """Run the test command in `root`. No bytecode: two mutants of one size in one second must not share a cache."""
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    code, out, err = run_group(command, root, timeout, shell=True, env=env)
    text = out + err
    return {"command": command, "exit_code": code, "timed_out": code is None,
            "output_digest": output_digest(text, root), "output_tail": scrub(text, root)[-800:]}


def _declared(data: bytes) -> str:
    """The encoding that the source `data` declares (PEP 263), else UTF-8. A byte order mark gives plain UTF-8,
    not utf-8-sig: the mark then stays in the text as U+FEFF and comes back on the encode."""
    try:
        name = tokenize.detect_encoding(io.BytesIO(data).readline)[0]
    except SyntaxError:
        return "utf-8"
    return "utf-8" if name == "utf-8-sig" else name


def source_text(data: bytes) -> str:
    """The text of the source file `data` in the encoding that it declares. A byte that does not decode stays as a
    surrogate escape, so `source_bytes` gives the same bytes back."""
    try:
        return data.decode(_declared(data), "surrogateescape")
    except LookupError:
        return data.decode("utf-8", "surrogateescape")


def in_the_form_of(raw: bytes, text: str) -> bytes:
    """The bytes of the mutant `text` with the byte order mark and the line ends of the file `raw`. `mutant_files`
    of Python gives "\\n" line ends and no mark, and a test that reads the bytes of the file must see only the
    mutated lines change. The lines before the change and the lines after it are the lines of `raw` (a mutated
    function can have another number of lines), so each gets the end of its own line in `raw` ("\\r\\n", "\\r" or
    "\\n"). A changed line gets the end of the first changed line of `raw`. A mutant that has a "\\r" or the mark (a
    Rust mutant is the original text with one token changed) is in the form of `raw` already."""
    if "\r" in text or text.startswith("\ufeff"):
        return source_bytes(text)
    original = source_text(raw)
    bom = original.startswith("\ufeff")
    ends = re.findall(r"\r\n|\r|\n", original)
    old = re.split(r"\r\n|\r|\n", original[1:] if bom else original)
    new = text.split("\n")
    shift = len(old) - len(new)
    same = min(len(old), len(new))
    head = next((k for k in range(same) if old[k] != new[k]), same)
    tail = next((k for k in range(same - head) if old[-1 - k] != new[-1 - k]), same - head)
    fallback = ends[min(head, len(ends) - 1)] if ends else "\n"
    out = []
    for k, line in enumerate(new[:-1]):
        j = k if k < head else (k + shift if k >= len(new) - tail else -1)
        out.append(line + (ends[j] if 0 <= j < len(ends) else fallback))
    return source_bytes(("\ufeff" if bom else "") + "".join(out) + new[-1])


def source_bytes(text: str) -> bytes:
    """The bytes of the source `text` in the encoding that it declares: the reverse of `source_text`."""
    raw = text.encode("utf-8", "surrogateescape")
    try:
        return text.encode(_declared(raw), "surrogateescape")
    except (LookupError, UnicodeEncodeError):
        return raw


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
                path.write_bytes(source_bytes(text))
        got = run_test(command, root, timeout)
    got["failed"] = got["exit_code"] != 0
    return got


def kill_check(tree: Path, file: str, name: str, command: str, limit: int = DEFAULT_LIMIT, seed: int = DEFAULT_SEED,
               timeout: float = DEFAULT_TIMEOUT, log: Optional[Callable[[str], None]] = None,
               nth: int = 1) -> Dict[str, Any]:
    """Run the test `command` on each mutant of the function `name` in `file` of `tree`.

    A failed run or a timeout kills the mutant. The result has the counts, the seed, each survivor and the first
    killed mutant as red evidence. `score` counts a timeout as a kill. `score_without_timeouts` leaves the timeouts
    out of the two sides of the ratio."""
    # The encoding that the file declares (PEP 263): a mutant and the restored file keep it, so the bytes of each line
    # that the mutant does not change stay as they were.
    raw = (tree / file).read_bytes()
    source = source_text(raw)
    result: Dict[str, Any] = {"function": f"{file}:{name}", "nth": nth, "seed": seed, "limit": limit, "timeout_seconds": timeout}
    # A Rust mutant is made from tokens, so it can fail to compile: the test command then gives `rust.BUILD_FAILED`,
    # and the mutant is invalid, not killed. Each Rust mutant is a new build, so the limit is lower.
    invalid_code: Optional[int] = None
    try:
        if file.endswith(".rs"):
            from . import rust
            invalid_code, limit = rust.BUILD_FAILED, min(limit, rust.MUTANT_LIMIT)
            result["limit"] = limit
            mutants, n_sites = rust.mutant_files(source, name, limit, seed, nth)
        else:
            mutants, n_sites = mutant_files(source, name, limit, seed, nth)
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
            target.write_bytes(in_the_form_of(raw, m["source"]))
            got = run_test(command, root, timeout)
            if log:
                log(f"{m['desc']}: exit {got['exit_code']}")
            if got["exit_code"] == 0:
                survived += 1
                survivors.append(m["desc"])
                continue
            if invalid_code is not None and got["exit_code"] == invalid_code:
                invalid += 1
                invalids.append({"mutant": m["desc"], "why": "the mutant does not compile"})
                continue
            killed += 1
            timeouts += got["timed_out"]
            if first_kill is None:
                first_kill = dict(got, mutant=m["desc"])
        target.write_bytes(raw)
    valid = killed + survived
    result.update(sites=n_sites, mutants=len(mutants), killed=killed, survived=survived, invalid=invalid,
                  timeouts=timeouts, survivors=survivors, invalid_mutants=invalids, first_kill=first_kill,
                  score=round(killed / valid, 4) if valid else None,
                  score_without_timeouts=round((killed - timeouts) / (valid - timeouts), 4) if valid - timeouts else None)
    return result
