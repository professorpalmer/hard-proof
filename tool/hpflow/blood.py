"""Blood for hpflow: targets, repros, mutants and test runs.

The definitions of a file, with their names and lines, come from the Blood compiler (`blood lsp`, the document symbols),
not from a parser of hpflow. The compiler reads a whole package: it gives no definition of a file when a name of the
package does not resolve. So each read gets the tree of the file (`Language.reads_tree`), copies the Blood files of it
to a temporary folder, and asks the compiler there. Nothing is written in the tree.

A repro and a regression test are `test` blocks in a file of their own beside the file of the function, in its
namespace, so they can call its private functions. They run with `blood test` in the tree.

What hpflow reads by hand is small: the `namespace` line of a file, the quoted file names of a `package.blood`
(see `manifest_files`), and the tokens of a mutant (see `lex`).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path, PurePosixPath
from typing import Any, Dict, Iterator, List, Optional, Sequence, Tuple
from urllib.parse import unquote, urlsplit

from .common import WORKER_TRY, clean_text, copy_tree, digest, git, run_group, snippet_env

MANIFEST, WORKSPACE = "package.blood", "workspace.blood"
# The time of the check and the link of the tests, which a run adds to its own limit.
BUILD_TIMEOUT = float(os.environ.get("HPFLOW_BLOOD_TIMEOUT") or 1800)
# The time that all tests of one run get, after the build.
RUN_TIMEOUT = 1500
# The time of one read of a file by the compiler.
READ_TIMEOUT = 600
# The exit code of `test` when a test did not compile: for the mutation check that is an invalid mutant.
BUILD_FAILED = 86
# The exit code of a test run that found no test. pytest gives 5 for the same case.
NO_TESTS = 5
# The most mutants of one function: each mutant is a new build.
MUTANT_LIMIT = 8
# The function that a repro defines. Not `run`: the repro is in the namespace of the file, which can have a `run`.
REPRO_FN = "hpf_run"
# The words that start a definition with no code to review. Each other definition is a target, so a kind that hpflow
# does not know is reviewed and not lost. `extern` is a service whose operations are C functions.
NO_CODE = {"const", "struct", "enum", "type", "bundle", "extern"}
MODIFIERS = {"pub", "priv", "shareable", "linear"}
# Another process can hold the engine of the compiler for a short time.
BUSY = "query engine is unavailable"


class Unavailable(Exception):
    """No Blood compiler on this machine: hpflow cannot read the file."""


class NotLoaded(Exception):
    """The compiler gave no definitions of a file. `own`: the fault is in the text of the file itself."""

    def __init__(self, message: str, own: bool = False) -> None:
        super().__init__(message)
        self.own = own


# ---------------------------------------------------------------- the compiler

def on_path() -> str:
    found = shutil.which("blood")
    if not found:
        raise Unavailable("no `blood` on PATH: install the Blood compiler")
    return os.path.abspath(found)  # The compiler runs in another folder than hpflow.


def compiler(folder: Path) -> str:
    """The compiler for the package folder `folder`: the version that its `toolchain` line pins, when it is installed.
    hpflow does not download a compiler that the code under audit names: then this raises NotLoaded."""
    exe = on_path()
    # `blood -V` does not look at the pin. `blood guide list` does, and it starts the pinned version from the home folder.
    # With an empty home it works only when `exe` is the right version, and else it names the version that it needs.
    with tempfile.TemporaryDirectory(prefix="hpflow-blood-") as home:
        code, out, err = run_group([exe, "guide", "list"], folder, 60,
                                   env=dict(os.environ, HOME=home, BLOOD_TOOLCHAIN_AUTO="0"))
    if code == 0:
        return os.path.realpath(exe)
    m = re.search(r"toolchain (\d[\w.+-]*) is not installed", err)
    pinned = Path.home() / ".blood" / "toolchains" / f"v{m.group(1)}" / "blood" if m else None
    if pinned is None or not pinned.is_file():
        raise NotLoaded("the Blood compiler of the package does not start: " + short(err or out))
    return str(pinned)


def blood_env(base: Dict[str, str]) -> Dict[str, str]:
    """`base` for a run of the compiler that `compiler` gave: no other version, no download of one, and the caches of
    the user, also when `base` has another HOME. No stored verdict: each run is a run."""
    cache = os.environ.get("BLOOD_CACHE_DIR") or os.path.join(
        os.environ.get("XDG_CACHE_HOME") or os.path.join(os.path.expanduser("~"), ".cache"), "blood")
    env = {k: v for k, v in os.environ.items() if k.startswith("BLOOD_")}
    env.update(base, BLOOD_TOOLCHAIN="local", BLOOD_TOOLCHAIN_AUTO="0", BLOOD_CACHE_DIR=cache, BLOOD_NO_VERDICT_CACHE="1")
    env.setdefault("BLOOD_PKG_CACHE", os.path.join(cache, "pkgs"))
    env.pop("BLOOD_DB", None)
    return env


def short(text: str, size: int = 600) -> str:
    return " ".join(text.split())[:size]


# ---------------------------------------------------------------- packages

def package_dir(tree: Path, file: str) -> Optional[Path]:
    """The nearest folder of `file` in `tree` with a package.blood, or None. Also None for a path that leaves the tree."""
    root = Path(tree).resolve()
    here = Path(os.path.normpath(root / file)).parent
    if here != root and root not in here.parents:
        return None
    for d in [here, *here.parents]:
        if (d / MANIFEST).is_file():
            return d
        if d == root:
            break
    return None


def project_dir(tree: Path, package: Path) -> Path:
    """The highest folder of `tree` above `package` (or it) that has a package.blood or a workspace.blood: the packages
    that the compiler can read for `package` are below it."""
    root, package = Path(tree).resolve(), Path(os.path.normpath(package))
    if package != root and root not in package.parents:
        package = package.resolve()  # The caller has the tree through a link.
    if package != root and root not in package.parents:
        return package
    top = package
    for d in [package, *package.parents]:
        if (d / MANIFEST).is_file() or (d / WORKSPACE).is_file():
            top = d
        if d == root:
            break
    return top


def no_package(tree: Path, file: str) -> Optional[str]:
    return None if package_dir(tree, file) else f"no Blood package ({MANIFEST}) holds {file}"


def source_files(top: Path) -> Dict[str, bytes]:
    """The bytes of each file below `top` that the compiler reads for the definitions: the `.blood` files and the lock
    file, by path. Not a folder whose name starts with a dot (`.git`, the store `.blood`)."""
    out = {}
    for root, dirs, files in os.walk(top):
        dirs[:] = sorted(d for d in dirs if not d.startswith("."))
        for name in sorted(files):
            path = Path(root) / name
            if (name.lower().endswith(".blood") or name == "package.lock") and path.is_file():
                out[path.relative_to(top).as_posix()] = path.read_bytes()
    return out


def manifest_files(text: str) -> List[str]:
    """The quoted strings of a package.blood that can be the name of a file with C code (`c_sources`). The caller looks
    which of them are files, so a string with another meaning does nothing. A string in a comment is none."""
    strings = [m.group(1) for m in re.finditer(r'//[^\r\n]*|"((?:[^"\\\r\n]|\\.)*)"', text)]
    return [s for s in strings if s and "\\" not in s and re.search(r"\.(c|cc|cpp|cxx|m|mm|s|S|a|o|h|hpp)$", s)]


# ---------------------------------------------------------------- the definitions of a file

def messages(data: bytes) -> Iterator[Dict[str, Any]]:
    """The messages of a language server."""
    while data:
        head, _, rest = data.partition(b"\r\n\r\n")
        m = re.search(rb"(?:^|\r\n)Content-Length: *(\d+)", head, re.I)
        if not m or len(rest) < int(m.group(1)):
            raise NotLoaded("the Blood language server gave an answer that hpflow cannot read")
        try:
            message = json.loads(rest[:int(m.group(1))].decode("utf-8"))
        except ValueError:
            raise NotLoaded("the Blood language server gave an answer that hpflow cannot read") from None
        yield message
        data = rest[int(m.group(1)):]


def ask(exe: str, folder: Path, path: Path, text: str) -> Tuple[List[Dict[str, Any]], Dict[Path, List[str]]]:
    """(the document symbols of the file `path` with the text `text`, the errors of the compiler by file)."""
    doc = {"uri": path.as_uri()}
    calls = [{"id": 1, "method": "initialize", "params": {"processId": None, "rootUri": folder.as_uri(),
                                                          "capabilities": {}}},
             {"method": "initialized", "params": {}},
             {"method": "textDocument/didOpen",
              "params": {"textDocument": dict(doc, languageId="blood", version=1, text=text)}},
             {"id": 2, "method": "textDocument/documentSymbol", "params": {"textDocument": doc}},
             {"id": 3, "method": "shutdown"}, {"method": "exit"}]
    bodies = [json.dumps(dict(c, jsonrpc="2.0")).encode("utf-8") for c in calls]
    data = b"".join(b"Content-Length: %d\r\n\r\n" % len(b) + b for b in bodies)
    symbols, errors = None, {}
    try:
        p = subprocess.run([exe, "lsp"], input=data, capture_output=True, cwd=str(folder), timeout=READ_TIMEOUT,
                           env=blood_env(dict(os.environ)))
    except (OSError, subprocess.TimeoutExpired) as e:
        raise NotLoaded(f"the Blood language server did not answer: {type(e).__name__}")
    for m in messages(p.stdout):
        if m.get("id") == 2:
            symbols = m.get("result")
        elif m.get("method") == "textDocument/publishDiagnostics":
            where = Path(unquote(urlsplit(m["params"]["uri"]).path))
            # The last message about a file replaces the ones before it.
            errors[where] = [f"line {d['range']['start']['line'] + 1}: {d.get('message')}"
                             for d in m["params"]["diagnostics"] if d.get("severity", 1) == 1]
    if not isinstance(symbols, list):
        raise NotLoaded("the Blood language server gave no definitions: " + short(p.stderr.decode("utf-8", "replace")))
    return symbols, {k: v for k, v in errors.items() if v}


def index_of(text: str) -> Any:
    """A function from a position of the language server (a line, a UTF-16 offset in it) to the index in `text`. A line
    ends at "\\r\\n", at "\\n" and at a lone "\\r", as in the protocol. An offset after the end of a line is its end."""
    starts = [0] + [m.end() for m in re.finditer(r"\r\n|\n|\r", text)]

    def index(at: Dict[str, int]) -> int:
        if at["line"] >= len(starts):
            return len(text)
        i, units = starts[at["line"]], at["character"]
        while units > 0 and i < len(text) and text[i] not in "\r\n":
            units -= 2 if ord(text[i]) > 0xFFFF else 1
            i += 1
        return i
    return index


def lines_of(text: str) -> List[str]:
    """The lines of a file as the compiler counts them. `splitlines` also ends a line at characters such as U+2028."""
    return re.split(r"\r\n|\n|\r", text[1:] if text.startswith("\ufeff") else text)


def namespace_of(text: str) -> Optional[str]:
    """The first `namespace` of a file: its first line that is not blank and not a comment. None when another line comes
    first."""
    for line in lines_of(text):
        if line.strip() and not line.strip().startswith("//"):
            m = re.match(r"\s*namespace\s+([\w.#]+)", line)
            return m.group(1) if m else None
    return None


def has_definitions(text: str) -> bool:
    lines = [x.strip() for x in lines_of(text)]
    return any(x and not x.startswith("//") and not re.fullmatch(r"namespace\s+[\w.#]+\s*;?\s*(//.*)?", x) for x in lines)


_memo: Dict[str, Any] = {}
_memo_lock = threading.Lock()


def definitions(tree: Path, file: str, text: str) -> List[Dict[str, Any]]:
    """The definitions with code of `file` in the tree `tree`, when the file has the text `text`: functions, `impl`,
    `layer`, `trait` and `service` blocks, and tests. Each has its name, its first line (doc comments and attributes
    included) and last line (lines of git), `nth` and `of`, and the offsets `at`, `name_end` and `to`.

    A NotLoaded when the compiler does not take the file: also when only one definition of it has an error, because
    the compiler then leaves that definition out."""
    package = package_dir(tree, file)
    if package is None:
        raise NotLoaded(str(no_package(tree, file)))
    top = project_dir(tree, package)
    files = source_files(top)
    rel = (Path(tree).resolve() / file).relative_to(top).as_posix()
    body = text[1:] if text.startswith("﻿") else text
    files[rel] = body.encode("utf-8", "replace")
    exe = compiler(package)
    h = hashlib.sha256(f"{exe}\0{rel}".encode("utf-8"))
    for name, data in sorted(files.items()):
        h.update(f"\0{name}\0{len(data)}\0".encode("utf-8", "surrogateescape") + data)
    key = h.hexdigest()
    with _memo_lock:
        got = _memo.get(key)
    if got is None:
        try:
            got = read(exe, files, package.relative_to(top), rel, body)
        except NotLoaded as e:
            if BUSY in str(e):
                raise
            got = e
        with _memo_lock:
            if len(_memo) > 200:
                _memo.clear()
            _memo[key] = got
    if isinstance(got, NotLoaded):
        raise got
    shift = len(text) - len(body)
    return [dict(d, at=d["at"] + shift, name_end=d["name_end"] + shift, to=d["to"] + shift) for d in got]


def read(exe: str, files: Dict[str, bytes], package: Path, rel: str, text: str) -> List[Dict[str, Any]]:
    """`definitions` in a copy of the files `files`, with no memory of an earlier read: the compiler keeps the last
    state that it accepted in its store, and gives its definitions for a file with an error."""
    with tempfile.TemporaryDirectory(prefix="hpflow-blood-") as tmp:
        root = Path(tmp).resolve() / "tree"
        for name, data in files.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
        for wait in (3, 6, 12, 0):
            symbols, errors = ask(exe, root / package, root / rel, text)
            busy = next((x for v in errors.values() for x in v if BUSY in x), None)
            if not busy:
                break
            if not wait:
                raise NotLoaded(busy)
            time.sleep(wait)
    own = errors.pop(root / rel, None)
    if own:
        # With an error in another file too, the fault can be there: a name of that file is then not known here.
        others = [f"{k.name}, {v[0]}" for k, v in errors.items()]
        raise NotLoaded(short("; ".join([*own[:3], *others[:2]])), own=not others)
    if errors:
        where, what = next(iter(errors.items()))
        name = where.relative_to(root).as_posix() if root in where.parents else where.name
        raise NotLoaded(f"the Blood package does not load: {name}, {short(what[0])}")
    if not symbols and has_definitions(text):
        raise NotLoaded("the Blood compiler gives no definition of the file")
    index = index_of(text)
    out = []
    for s in symbols:
        words = str(s.get("detail") or "").split()
        while words and words[0] in MODIFIERS:
            words.pop(0)
        word = words[0] if words else ""
        if word in NO_CODE:
            continue
        at, to = index(s["range"]["start"]), index(s["range"]["end"])
        name_at, name_end = index(s["selectionRange"]["start"]), index(s["selectionRange"]["end"])
        name = str(s["name"])
        if word == "fn":
            # The name as the source writes it: for `fn a.b.c` the compiler selects only `c`.
            if text[name_at:name_end] != name or not at <= name_at < to:
                raise NotLoaded(f"the lines of `{name}` from the Blood compiler do not fit the file")
            spelled = re.search(r"(?:[\w#]+\s*\.\s*)*[\w#]+$", text[at:name_end])
            name = re.sub(r"\s+|\br#", "", spelled.group(0)) if spelled else name
        out.append({"function": name, "start": text.count("\n", 0, at) + 1,
                    "end": text.count("\n", 0, max(at, to - 1)) + 1, "at": at, "name_end": name_end if word == "fn" else at,
                    "to": to, "test": word == "test"})
    out.sort(key=lambda d: d["at"])
    count: Dict[str, int] = {}
    for d in out:
        d["nth"] = count[d["function"]] = count.get(d["function"], 0) + 1
    return [dict(d, of=count[d["function"]]) for d in out]


def not_loaded(tree: Path, file: str) -> Optional[str]:
    """Why no repro of `file` can run in `tree`: no package holds it, or the package does not load for a reason that is
    not in the file. None when it loads, and when the fault is in the file (then the file does not parse)."""
    missing = no_package(tree, file)
    path = Path(tree) / file
    if missing or not path.is_file():
        return missing
    try:
        definitions(tree, file, path.read_bytes().decode("utf-8", "replace"))
    except NotLoaded as e:
        return None if e.own else str(e)
    return None


def find(tree: Path, file: str, text: str, name: str, nth: int) -> Optional[Dict[str, Any]]:
    found = [d for d in definitions(tree, file, text) if d["function"] == name]
    return found[nth - 1] if 0 < nth <= len(found) else None


def function_source(tree: Path, file: str, text: str, name: str, nth: int = 1) -> Optional[str]:
    """The text of definition `nth` of `name`, from its doc comment to its end, with plain line ends."""
    d = find(tree, file, text, name, nth)
    return None if d is None else re.sub(r"\r\n?", "\n", text[d["at"]:d["to"]]) + "\n"


# ---------------------------------------------------------------- mutants

SWAPS = {"==": ["!="], "!=": ["=="], "<": ["<=", ">="], "<=": ["<", ">"], ">": [">=", "<="], ">=": [">", "<"],
         "&&": ["||"], "||": ["&&"], "+": ["-"], "-": ["+"], "*": ["/"], "/": ["*"]}
WORDS = {"true": "false", "false": "true"}
_TOKEN = re.compile(r"""(?P<skip>\s+|//[^\n]*|r(?P<h>\#*)".*?"(?P=h)|'(?:\\.[^'\n]*|[^'\\\n])')"""
                    r"""|(?P<word>(?:r\#)?[A-Za-z_]\w*|\d\w*(?:\.\d\w*)*)"""
                    r"""|(?P<op>->|=>|\.\.=|\.\.|\?\?|==|!=|<=|>=|&&|\|\||<<|>>|[^\w\s])""", re.S)


def _string_end(text: str, i: int) -> int:
    """The index after the string whose first quote is at `i`. An expression in `${ }` can hold strings."""
    i += 1
    while i < len(text):
        if text[i] == "\\":
            i += 2
        elif text[i] == '"':
            return i + 1
        elif text.startswith("$$", i):
            i += 2
        elif text.startswith("${", i):
            depth, i = 1, i + 2
            while depth and i < len(text):
                if text[i] == '"':
                    i = _string_end(text, i)
                    continue
                m = _TOKEN.match(text, i)
                if m is None:
                    raise ValueError("a string of the function does not lex")
                depth += {"{": 1, "}": -1}.get(m.group(0), 0)
                i = m.end()
        else:
            i += 1
    raise ValueError("a string of the function has no end")


def lex(text: str, i: int, end: int) -> List[Tuple[str, int, int]]:
    """The words, numbers and operators of `text[i:end]` as (token, start, end), with no comment and no string. Only the
    mutants use it. A wrong token gives a mutant that does not compile, which is no kill."""
    out = []
    while i < end:
        if text[i] == '"':
            i = _string_end(text, i)
            continue
        m = _TOKEN.match(text, i)
        if m is None:
            raise ValueError(f"line {text.count(chr(10), 0, i) + 1} does not lex")
        if m.group("skip") is None:
            out.append((m.group(0), i, m.end()))
        i = m.end()
    return out


def mutant_files(tree: Path, file: str, text: str, name: str, limit: int, seed: int,
                 nth: int = 1) -> Tuple[List[Dict[str, Any]], int]:
    """The mutants of a function: (mutants, number of sites), as `mutation.mutant_files` gives them. The sites are after
    the name of the function, so its doc comment and its attributes have none."""
    d = find(tree, file, text, name, nth)
    if d is None:
        raise ValueError(f"no function {name}" + (f" (definition {nth})" if nth != 1 else ""))
    sites: List[Tuple[int, int, str, str]] = []
    for token, a, b in lex(text, d["name_end"], d["to"]):
        # An operator with a space on each side, as Blood code has it: `<` of a type list and a unary `-` are no sites.
        if token in SWAPS and text[a - 1:a].isspace() and text[b:b + 1].isspace():
            sites += [(a, b, token, new) for new in SWAPS[token]]
        elif token in WORDS:
            sites.append((a, b, token, WORDS[token]))
        elif re.fullmatch(r"[0-9]+", token):
            sites.append((a, b, token, "1" if token == "0" else "0"))
    chosen = sites if len(sites) <= limit else random.Random(seed).sample(sites, limit)
    out = []
    for a, b, old, new in sorted(chosen):
        line = text.count("\n", 0, a) + 1
        out.append({"desc": f"line {line}: {old} -> {new}", "source": text[:a] + new + text[b:]})
    return out, len(sites)


# ---------------------------------------------------------------- runs

def tracked(repo: Path, path: Path) -> bool:
    code, _ = git(repo, "ls-files", "--error-unmatch", "--", path.relative_to(repo).as_posix())
    return code == 0


def missing_inputs(tree: Path, top: Path) -> List[Path]:
    """The C files that a package.blood below `top` names and that `tree` does not have, as paths in `tree`."""
    root, top, out = Path(tree).resolve(), Path(top).resolve(), []
    for name, data in source_files(top).items():
        if PurePosixPath(name).name == MANIFEST:
            for item in manifest_files(data.decode("utf-8", "replace")):
                target = Path(os.path.normpath((top / name).parent / item))
                if root in target.parents and target not in out and not target.exists():
                    out.append(target)
    return out


def add_inputs(tree: Path, repo: Optional[Path], top: Path) -> List[Path]:
    """Put each C file that a package.blood of `top` names, that `tree` does not have and that git does not track, from
    the work tree of `repo` into `tree` (for example the source of SQLite, which a script of the project downloads):
    with its folder, or with the headers beside it when the tree has the folder. The new paths."""
    from .ts import main_worktree
    root = Path(tree).resolve()
    added: List[Path] = []
    if repo is None:
        return added
    repos = [r for r in dict.fromkeys([Path(repo).resolve(), main_worktree(Path(repo))]) if r is not None and r != root]
    for target in missing_inputs(root, top):
        for r in repos:
            source = r / target.relative_to(root)
            if target.exists() or not source.is_file() or r not in source.resolve().parents or tracked(r, source):
                continue
            if not target.parent.exists():
                # The highest new folder, so the clean-up leaves nothing.
                new = next(d for d in [target.parent, *target.parent.parents] if d.parent.exists())
                new.mkdir()
                added.append(new)
                target.parent.mkdir(parents=True, exist_ok=True)
                copy_tree(source.parent, target.parent)
            else:
                headers = [h for h in source.parent.iterdir() if h.suffix in (".h", ".hpp", ".inc") and h.is_file()]
                for f in [source, *headers]:
                    if not (target.parent / f.name).exists():
                        shutil.copy(f, target.parent / f.name)
                        added.append(target.parent / f.name)
    return added


def run_tests(tree: Path, repo: Optional[Path], package: Path, args: Sequence[str], db: Path, timeout: float,
              env: Dict[str, str], limit: float) -> Tuple[Optional[int], Dict[str, Any], str]:
    """Run `blood test --json <args>` in the package folder `package` of `tree`: (exit code or None at the time limit,
    the report, the text of an error). What the run needs and leaves in the tree is removed after it."""
    exe = compiler(package)
    top = project_dir(tree, package)
    stores = [d / ".blood" for d in dict.fromkeys([package, top]) if not (d / ".blood").exists()]
    added: List[Path] = []
    cmd = [exe, "test", "--json", "--db", str(db), "--timeout", str(max(1, math.ceil(limit))), *args]
    try:
        added = add_inputs(tree, repo, top)
        gone = [p.relative_to(Path(tree).resolve()).as_posix() for p in missing_inputs(tree, top)]
        for wait in (3, 6, 12, 0):
            code, out, err = run_group(cmd, package, timeout, env=blood_env(env))
            if code in (0, None) or BUSY not in out + err or not wait:
                break
            time.sleep(wait)
    finally:
        for path in [*added, *stores]:
            if path.is_dir() and not path.is_symlink():
                shutil.rmtree(path, ignore_errors=True)
            else:
                path.unlink(missing_ok=True)
    try:
        report = json.loads(out)
    except ValueError:
        report = None
    if code != 0 and gone:
        # The compiler does not name the file ("missing package input").
        err = f"the repository does not have {', '.join(gone)}, which a {MANIFEST} names. {err}"
    return code, report if isinstance(report, dict) else {}, err or ("" if report else out)


def refusals(report: Dict[str, Any]) -> List[str]:
    """The reasons of the compiler for each test that it did not run."""
    return [str(r.get("why")) for r in report.get("refusals") or []]


def repro_file(file: str, key: str) -> str:
    """The name of the file that holds a repro, beside `file`. With the ending of a test file: a test in another file
    cannot provide services."""
    return f"{PurePosixPath(file).stem}_hpfrepro_{key}_tests.blood"


def wrapper(snippet: str, namespace: str, key: str) -> str:
    """The test file of a repro: its text, in the namespace of the file of the function when it names none, and a test
    that prints the result of `hpf_run()` between two marks. `dbg` needs no service, so it also works in a package that
    declares no capabilities."""
    head = "" if namespace_of(snippet) else f"namespace {namespace}\n\n"
    return (f'{head}{snippet.rstrip()}\n\ntest "hpf repro {key}" {{\n    provide {{ std.sys.Host }} {{\n'
            f'        let hpf_result: str = {REPRO_FN}()\n'
            f'        let _ = dbg("<{key}|${{hpf_result}}|{key}>")\n    }}\n}}\n')


def run_repro(tree: Path, snippet: Path, file: Optional[str], home: Path, timeout: float = 60,
              repo: Optional[Path] = None) -> Dict[str, Any]:
    """Run `hpf_run()` of the Blood repro `snippet` as a test of the package of `file`, in the tree `tree`. The result
    has the form of `common.run_snippet`. A repro that does not compile is `before_run`, as a Python repro that does not
    import. A trap of the code is the result `trap: <code>`."""
    def no_run(message: str, error: str = "no run", **more: Any) -> Dict[str, Any]:
        return {"ok": False, "error": error, "message": message, "before_run": True, **more}

    if not file:
        return no_run("a Blood repro needs the file of its function")
    root = Path(tree).resolve()
    package = package_dir(root, file)
    if package is None:
        return no_run(str(no_package(root, file)))
    try:
        text = (root / file).read_bytes().decode("utf-8", "replace")
        body = snippet.read_bytes().decode("utf-8", "replace")
    except OSError as e:
        return no_run(f"{file}: {e}", not_bound=True)
    namespace = namespace_of(text)
    if namespace is None:
        return no_run(f"{file} does not start with a namespace")
    key = digest("repro", str(snippet.resolve()))[:12]
    path = (root / file).with_name(repro_file(file, key))
    home.mkdir(parents=True, exist_ok=True)
    try:
        path.write_text(wrapper(body.lstrip("﻿"), namespace, key), encoding="utf-8")
        code, report, err = run_tests(root, repo, package,
                                      ["--show-output", "--engine", "native", "-k", f"hpf repro {key}"],
                                      db_of(root.parent), timeout + BUILD_TIMEOUT, snippet_env(home), timeout)
    except (Unavailable, NotLoaded) as e:
        return no_run(str(e))
    finally:
        path.unlink(missing_ok=True)
    if code is None:
        return no_run(f"the test did not build and run in {timeout + BUILD_TIMEOUT:.0f} seconds", "no build")
    ran = [c for c in report.get("choices") or [] if c.get("observation")]
    if len(ran) != 1:
        why = [err, *refusals(report)] if err or report.get("refusals") else ["the compiler found no test of the repro"]
        return no_run("\n".join(w for w in why if w)[:1500], "no build")
    seen = ran[0]["observation"]
    detail = clean_text(str(seen.get("detail") or ""))
    if seen.get("stop") == "Timeout":
        return {"ok": False, "error": "time limit", "message": f"{REPRO_FN}() did not return in {timeout} seconds"}
    m = re.search(f"<{key}\\|(.*)\\|{key}>", str(seen.get("stderr") or ""), re.S)
    if seen.get("stop") == "Complete" and m:
        return {"ok": True, "result": clean_text(m.group(1))}
    trap = re.search(r"blood trap: (\w+).*", detail)
    if trap:
        # Blood code cannot catch a trap, so a trap is a result. Only its code: the text has the line of the code, which
        # another edit of the file moves, and the backtrace has addresses.
        return {"ok": True, "result": f"trap: {trap.group(1)}", "message": trap.group(0)[:300]}
    return {"ok": False, "error": "no output", "message": (detail or err)[:300]}


def db_of(out: Path) -> Path:
    """The store of the compiler for the repros of the audit folder `out`. The store finds a change by the bytes of the
    files. The lock of the slot lets one repro run at a time."""
    return out / "blood"


# ---------------------------------------------------------------- regression tests of a fix

def test_file_for(file: str) -> str:
    """The regression test file of a fix of `file`: `<stem>_hpfix_tests.blood`, beside it."""
    p = PurePosixPath(file)
    return str(p.with_name(f"{p.stem}_hpfix_tests.blood"))


def test(tree: Path, repo: Optional[Path], file: str, tests: Sequence[str], related: bool, whole: bool,
         limit: float) -> int:
    """Run the tests of the files `tests` with the package of `file`. With `related`, the tests that reach the files
    `tests`. With `whole`, each test. `limit`: the most seconds of one test. The exit code: 0, NO_TESTS, BUILD_FAILED, or a failure."""
    root = tree.resolve()
    package = package_dir(root, file)
    if package is None:
        print(f"hpflow: {no_package(root, file)}", file=sys.stderr)
        return 2
    names = [os.path.relpath(root / t, package) for t in tests]
    timeout = max(RUN_TIMEOUT, limit) + BUILD_TIMEOUT
    args = [] if whole else ["--all-reaching", *names] if related else names
    # A store of its own: the check of a fix can run beside other checks.
    with tempfile.TemporaryDirectory(prefix="hpflow-blood-") as tmp:
        try:
            code, report, err = run_tests(root, repo, package, args, Path(tmp) / "store", timeout, dict(os.environ), limit)
        except (Unavailable, NotLoaded) as e:
            print(f"hpflow: {e}", file=sys.stderr)
            return 2
    for c in report.get("choices") or []:
        seen = c.get("observation") or {}
        if seen.get("stop") != "Complete":
            print(f"{c.get('name')}: {c.get('refusal') or seen.get('detail') or seen.get('stop')}"[:3000])
    print(f"{report.get('passed', 0)} passed, {report.get('failed', 0)} failed, {report.get('refused', 0)} did not compile")
    if code is None:
        print(f"hpflow: the tests did not end in {timeout:.0f} seconds", file=sys.stderr)
        return 124
    if report.get("failed"):
        return 1
    if report.get("refused"):
        if not report.get("picked") and refusals(report) and set(refusals(report)) <= {"no matching tests", "unknown test target"}:
            return NO_TESTS
        print("\n".join(refusals(report))[:3000])
        return BUILD_FAILED
    if not report or not report.get("picked"):
        sys.stderr.write(err[-3000:])
        return NO_TESTS if report else code or 2
    return code


def ledger_command(file: str, test_file: str) -> str:
    """The ledger command of a fix of `file`: the test command of the fix check, run in the repository. `hpf ledger run`
    puts its own Python in place of `{hpflow_python}`."""
    from .common import shell_quote
    return " ".join(["{hpflow_python}", "-m", "hpflow.blood", "test", "--repo", ".", shell_quote(file),
                     shell_quote(test_file)])


def repro(folder: Path, repo: Optional[Path], file: str, snippet: Path, limit: float) -> int:
    """Run one repro for a worker, in a new copy of the `project` of its folder. The exit code is 0 when it ran."""
    file = PurePosixPath(os.path.normpath(file)).as_posix()
    file = file[len("project/"):] if file.startswith("project/") else file
    # The folder keeps the build of the last run, so only the first run is slow. hpflow deletes it after the worker.
    place = folder / WORKER_TRY
    tree = place / "project"
    shutil.rmtree(tree, ignore_errors=True)
    copy_tree(folder / "project", tree)
    got = run_repro(tree, snippet if snippet.is_file() else folder / snippet, file, place / "home", limit, repo)
    print(got["result"] if got.get("ok") else f"{got.get('error')}: {got.get('message')}")
    return 0 if got.get("ok") else 1


def main(argv: Optional[List[str]] = None) -> int:
    """`python -m hpflow.blood test [--repo R] [--related | --all] [--timeout S] FILE [TESTS...]`: the test command of a
    fix check, run in the current folder (the tree).
    `python -m hpflow.blood repro --folder D [--repo R] FILE SNIPPET`: one repro of a worker whose folder is D."""
    ap = argparse.ArgumentParser(prog="hpflow.blood")
    ap.add_argument("command", choices=["test", "repro"])
    ap.add_argument("--repo")
    ap.add_argument("--folder", default=".")
    ap.add_argument("--related", action="store_true", help="run each test that reaches one of the files TESTS")
    ap.add_argument("--all", action="store_true", help="run each test of the workspace of FILE")
    ap.add_argument("--timeout", type=float, default=300, help="the most seconds of one test")
    ap.add_argument("file")
    ap.add_argument("tests", nargs="*")
    a = ap.parse_args(argv)
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    if a.command == "repro":
        if len(a.tests) != 1:
            ap.error("repro needs the file of the function and one file with the repro")
        return repro(Path(a.folder).resolve(), Path(a.repo) if a.repo else None, a.file, Path(a.tests[0]), 60)
    return test(Path.cwd(), Path(a.repo) if a.repo else None, a.file, a.tests or [a.file], a.related, a.all,
                a.timeout)


if __name__ == "__main__":
    sys.exit(main())
