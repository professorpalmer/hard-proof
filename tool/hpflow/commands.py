"""The commands of hpflow. Each one reads and writes JSON files in the audit folder."""
from __future__ import annotations

import ast
import difflib
import glob
import hashlib
import io
import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import tokenize
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
from typing import Any, Callable, Dict, Iterator, List, Optional, Sequence, Tuple

from . import adapters, blood, briefs, lang, ledger, mutation, outside, slot
from .lang import split_spec
from .mutation import function_source, source_hash
from .common import (COST_NOTE, DEFAULT_CONCURRENCY, MISSING, TOOL_DIR, WINDOWS, CommitTree, StepError, UsageError,
                     copy_tree,
                     decode_source, digest, disk_spelling, target_nth,
                     find_python, git, git_status, is_test_file, lines_of, project_python, read_json, repro_state,
                     run_flags, run_repro, run_snippet, shell_python, shell_quote, write_commit, write_json)
from .fixcheck import CACHE_PARTS, check as fix_check
from .direct import check_template
from .runner import Runner, agent_graph

DEFAULT_TEST_CMD = "{python} -m pytest -q -p no:cacheprovider {tests}"
EXTRA_PATHS = ("tests", "docs", "README.md", "pyproject.toml")
# The files that the steps write for the commit of the audit. `init` onto another commit sets them aside.
STEP_FILES = ("targets.json", "review.json", "change.json", "imports.json", "verify.json", "confirmed.json", "REPORT.md",
              "fix.json", "waivers.json")


class Context:
    """The audit folder, the runner and the shared options of one call."""

    def __init__(self, out: Path, runner: Runner, redo: bool = False, concurrency: int = DEFAULT_CONCURRENCY,
                 lean: bool = True, adapter: Optional[str] = None, agent_cmd: Optional[str] = None,
                 effort: str = adapters.DEFAULT_EFFORT):
        self.lean = lean
        self.given_adapter = adapter
        self.given_agent_cmd = agent_cmd
        self.effort = effort
        self.out = out.resolve()
        self.runner = runner
        self.redo = redo
        self.concurrency = max(1, concurrency)
        self.lock = threading.Lock()

    @property
    def src(self) -> Path:
        """The snapshot of the audited commit, `<out>/snapshot`. Nothing moves it, so a reader needs no lock.

        A repro does not run here: it runs in the slot `<out>/src` (see `slot.held`)."""
        return slot.snapshot(self.out)

    @property
    def home(self) -> Path:
        return self.out / slot.HOME

    def audit(self) -> Dict[str, Any]:
        a = read_json(self.out / "audit.json")
        if not a:
            raise UsageError(f"no audit in {self.out}: run `init` first")
        return a

    def repo(self) -> Optional[Path]:
        """The repository of the audit: its installed tools (`node_modules`) serve each tree of the audit. None with
        no audit.json: a repro of Python or Rust does not read it."""
        a = read_json(self.out / "audit.json")
        return Path(a["repo"]) if a and a.get("repo") else None

    def python(self) -> str:
        """The Python of the project that runs the repros. A usage error when audit.json has none that runs."""
        return project_python(self.audit().get("python"))

    def adapter(self) -> str:
        """The adapter of the workers of this call.

        The rule: an `--adapter` option wins and becomes the adapter of the audit folder (the key `adapter` of
        audit.json). With no option, a command uses the adapter of the audit folder, else `claude-code`. So a later
        `verify`, `fix` or `status` uses the adapter of the last command that named one."""
        return self.given_adapter or self.audit().get("adapter") or adapters.DEFAULT_ADAPTER

    def agent_cmd(self) -> Optional[str]:
        """The command template of `--adapter command`, with the same rule as the adapter (the key `agent_cmd`)."""
        return self.given_agent_cmd or self.audit().get("agent_cmd")

    def check_adapter(self) -> Tuple[str, Optional[str]]:
        """The adapter and the command template of this call. A usage error when they cannot start a worker."""
        adapter, template = self.adapter(), self.agent_cmd()
        adapters.check(adapter, template)
        if adapter == adapters.COMMAND:
            check_template(str(template))
        return adapter, template if adapter == adapters.COMMAND else None

    def keep_adapter(self) -> None:
        """Store `--adapter` and `--agent-cmd` in audit.json. A command calls it after its options are valid."""
        audit = self.audit()
        new = dict(audit)
        if self.given_adapter:
            new["adapter"] = self.given_adapter
        if self.given_agent_cmd:
            new["agent_cmd"] = self.given_agent_cmd
        if new != audit:
            write_json(self.out / "audit.json", new)

    def record_path(self, rid: str) -> Path:
        return self.out / "records" / f"{rid}.json"

    def stored(self, rid: str) -> Optional[Dict[str, Any]]:
        """A stored worker result, or None when the run must happen (no record, an error record, or --redo)."""
        if self.redo:
            return None
        r = read_json(self.record_path(rid))
        if not r or r.get("error"):
            return None
        return r

    def save(self, rid: str, record: Dict[str, Any]) -> None:
        with self.lock:
            write_json(self.record_path(rid), record)


def adapter_key(adapter: str, agent_cmd: Optional[str] = None, effort: str = adapters.DEFAULT_EFFORT) -> List[str]:
    """The worker part of a record id: the adapter, the command template and the effort.

    The default adapter and the default effort add nothing, so the ids of hpflow 0.4 stay valid (its workers
    ran on Claude Code, and Puppetmaster gave them `--effort medium`)."""
    key = [] if adapter == adapters.DEFAULT_ADAPTER else [adapter]
    if agent_cmd:
        key.append(agent_cmd)
    # The command adapter does not pass the effort to its tool, so the effort does not change its result.
    if effort != adapters.DEFAULT_EFFORT and adapter != adapters.COMMAND:
        key.append(f"effort={effort}")
    return key


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def pool_map(ctx: Context, fn: Callable[[Any], Any], items: List[Any]) -> List[Any]:
    if not items:
        return []
    with ThreadPoolExecutor(max_workers=ctx.concurrency) as pool:
        return list(pool.map(fn, items))


def costs(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    """The cost and the time of worker records. One run with an unknown cost makes the total unknown (None)."""
    known = round(sum(r.get("cost_usd") or 0 for r in records), 4)
    unknown = sum(1 for r in records if "cost_usd" in r and r["cost_usd"] is None)
    out: Dict[str, Any] = {"cost_usd_api_equivalent": None if unknown else known,
                           "seconds": round(sum(r.get("seconds") or 0 for r in records)), "cost_note": COST_NOTE}
    if unknown:
        out.update(cost_unknown_runs=unknown, cost_usd_of_the_other_runs=known)
    return out


def adapter_report(ctx: Context, adapter: str) -> Dict[str, Any]:
    out = {"adapter": adapter, "adapter_notes": adapters.notes(adapter, ctx.lean)}
    if adapter != adapters.COMMAND:
        out["effort"] = ctx.effort
    return out


# ---------------------------------------------------------------- init

def commit_of(repo: Path, ref: str) -> Optional[str]:
    """The commit id of a ref, or None when the ref names no commit. The ref is resolved before the peel: git reads
    a `^{commit}` after a ref such as `:/text` as a part of the text."""
    if ref.startswith("-"):
        # Alone, such a text would be an option of rev-parse. No ref name starts with "-".
        return None
    code, oid = git(repo, "rev-parse", "--verify", ref)
    if code != 0:
        return None
    code, commit = git(repo, "rev-parse", "--verify", f"{oid.strip()}^{{commit}}")
    # rev-parse gives `^<id>` with exit code 0 for an exclusion such as `^HEAD`, which names no commit.
    return commit.strip() if code == 0 and re.fullmatch(r"[0-9a-f]{40,64}", commit.strip()) else None


def repo_path(text: str, option: str) -> str:
    """One form for a path of the repository: forward slashes, no `./`, no `..`, no slash at the end. "" is the root.

    git gives each name in this form, so a path of the user in another form (`./pkg`, `pkg/`, `a/../pkg`) would
    match no file."""
    norm = posixpath.normpath(text.replace("\\", "/"))
    if norm.startswith("/") or norm == ".." or norm.startswith("../") or re.match(r"^[A-Za-z]:", norm):
        raise UsageError(f"{option} takes a path inside the repository, not {text}")
    return "" if norm == "." else norm


def cmd_init(ctx: Context, repo: str, ref: str, paths: Optional[List[str]], python: Optional[str],
             test_cmd: Optional[str], import_root: Optional[str] = None) -> Dict[str, Any]:
    try:
        with slot.file_lock(ctx.out / slot.INIT_LOCK):
            return init_locked(ctx, repo, ref, paths, python, test_cmd, import_root)
    except BaseException:
        # A failed `init` leaves no folder that holds only the lock files, also when another `init` made the folder.
        # The decision reads the folder while this run holds the lock again, so a run that works in it now keeps it.
        if ctx.out.is_dir():
            with slot.file_lock(ctx.out / slot.INIT_LOCK, wait=False) as got:
                drop = got and {p.relative_to(ctx.out).as_posix() for p in ctx.out.rglob("*")} <= {
                    slot.STATE, slot.INIT_LOCK, slot.LOCK}
            # After the lock is free: Windows does not remove a file that is open.
            if drop:
                shutil.rmtree(ctx.out, ignore_errors=True)
        raise


def init_locked(ctx: Context, repo: str, ref: str, paths: Optional[List[str]], python: Optional[str],
                test_cmd: Optional[str], import_root: Optional[str]) -> Dict[str, Any]:
    """`init` while it holds the lock of `init` of the audit folder."""
    root = Path(repo).expanduser().resolve()
    code, top = git(root, "rev-parse", "--show-toplevel")
    if code != 0:
        raise UsageError(f"{root} is not a git repository")
    # Only the line end of git: a folder name can end in a space.
    root = Path(top.removesuffix("\n"))
    commit = commit_of(root, ref)
    if commit is None:
        raise UsageError(f"the ref {ref} is not a commit of {root}")

    def present(p: str) -> bool:
        return git(root, "cat-file", "-e", f"{commit}:{p}")[0] == 0

    old = read_json(ctx.out / "audit.json")
    # Only the paths of --paths and --import-root are user text. The stored paths are already in the form of the
    # repository, and a second pass through `repo_path` can change them (a backslash in a folder name on POSIX).
    given, given_root = bool(paths), import_root is not None
    if old and old.get("commit") == commit:
        # A second `init` of the same commit keeps each option that it does not give: the repair that
        # `project_python` names gives only --python. Paths found below another --import-root are not kept.
        same_root = import_root is None or repo_path(import_root, "--import-root") == (old.get("import_root") or "")
        if not paths and same_root:
            paths = old.get("review_paths") or old.get("paths")
        if import_root is None:
            import_root = old.get("import_root")
        test_cmd = test_cmd or old.get("test_cmd")
    import_root = repo_path(import_root or ".", "--import-root") if given_root else (import_root or "")
    if import_root and not present(import_root):
        raise UsageError(f"the import root {import_root} is not in {commit[:12]}")
    if import_root and git(root, "cat-file", "-t", f"{commit}:{import_root}")[1].strip() != "tree":
        # The import root goes on sys.path of each repro, so it must be a folder.
        raise UsageError(f"--import-root takes a folder, and {import_root} is a file")
    if paths:
        # One entry for each path, in the order of the option: `pkg` and `pkg/` are one path.
        paths = list(dict.fromkeys(repo_path(p, "--paths") if given else p for p in paths))
        if "" in paths:
            raise UsageError("--paths takes folders and files of the repository, not the repository root")
        missing = [p for p in paths if not present(p)]
        if missing:
            raise UsageError(f"these paths are not in {commit[:12]}: {', '.join(missing)}")
    else:
        base = f"{import_root}/" if import_root else ""
        # With -z git does not quote a name with non-ASCII characters, and a name can hold a space.
        _, listing = git(root, "ls-tree", "-z", "--name-only", "-d", f"{commit}:{import_root}" if import_root else commit)
        # The extra paths are names at the repository root. Below --import-root a package can have such a name.
        paths = [base + d for d in listing.split("\0")
                 if d and (import_root or d not in EXTRA_PATHS) and present(f"{base}{d}/__init__.py")]
        # The folders of the crates of a Rust workspace at the root, and `src` of a crate at the root.
        paths += [d for d in rust_build_paths(root, commit)[0] if d not in paths]
        if present("Cargo.toml") and present("src") and "src" not in paths:
            paths.append("src")
        # The top-level folders with a node package (TypeScript or JavaScript), and `src` of a package at the root.
        paths += [d for d in node_build_paths(root, commit, [])[0] if d not in paths]
        if present("package.json") and present("src") and "src" not in paths:
            paths.append("src")
        # The top-level folders and files with Blood code, when the commit has a Blood package.
        paths += [d for d in blood_build_paths(root, commit)[0] if d not in paths]
        # Check before the extra paths: they hold no package, so an audit of only them reviews no code.
        if not paths:
            raise UsageError("no package folder (a folder with __init__.py at the top level or below --import-root, "
                             "a folder with a Rust crate, a folder with a package.json, or a Blood package) found: give --paths, and "
                             "--import-root for a layout such as src/")
        paths += [p for p in EXTRA_PATHS if present(p) and p not in paths]
    # The paths whose changes are targets. The snapshot also needs the files of a cargo build: each crate folder of
    # the workspace and its manifest files. They are not targets unless the paths name them.
    review_paths = list(paths)
    folders, files = rust_build_paths(root, commit)
    # A test run of a node package reads its package.json, tsconfig and vitest config, also when the paths name only
    # its `src` folder.
    files += node_build_paths(root, commit, review_paths)[1]
    # The Blood compiler loads each package of the workspace, so it needs all of them.
    blood_folders, blood_files = blood_build_paths(root, commit)
    folders = folders + [d for d in blood_folders if d not in folders]
    files += blood_files
    paths += [p for p in folders + files if not any(p == q or p.startswith(q + "/") for q in paths)]
    kept_python = None
    if python is None and old and old.get("commit") == commit and old.get("python"):
        # The stored --python is an option of the audit too. A stored Python that no longer runs is not kept.
        try:
            kept_python = find_python(str(old["python"]), root)
        except UsageError:
            kept_python = None
    python = kept_python or find_python(python, root)
    if old and old.get("commit") != commit and not ctx.redo:
        raise UsageError(f"{ctx.out} holds an audit of {old.get('commit', '')[:12]}: use a new --out or --redo")
    audit = {"repo": str(root), "ref": ref, "commit": commit, "paths": paths, "python": python,
             "test_cmd": test_cmd or DEFAULT_TEST_CMD, "created": (old or {}).get("created") or now()}
    if review_paths != paths:
        audit["review_paths"] = review_paths
    if import_root:
        audit["import_root"] = import_root
    for key in ("adapter", "agent_cmd"):
        if (old or {}).get(key):
            audit[key] = old[key]
    snapshot = "kept"
    # The marker stays until the new audit.json is written: a killed or interrupted rewrite leaves a partial snapshot
    # beside the old audit.json, and the next `init` must not keep it.
    # Not `src.incomplete`: in a folder of hpflow 0.7 that name says that the slot is partial, and a failed `init`
    # here leaves the slot as it was. While this marker is there, the other commands refuse the snapshot.
    incomplete = ctx.out / slot.INIT_MARK
    # `ctx.src` is not read: its read can write a lost snapshot from the repository path of the old audit.json,
    # and this call writes the snapshot anyway.
    if ctx.redo or not old or old.get("paths") != paths or not (ctx.out / slot.SNAPSHOT).is_dir() or incomplete.exists():
        ctx.out.mkdir(parents=True, exist_ok=True)
        # The marker of an earlier `init` that stopped after its renames stays until one is complete.
        earlier = incomplete.exists()
        incomplete.write_text("", encoding="utf-8")
        # The lock of the slot: a repro must not run in the slot while the snapshot changes.
        snap = ctx.out / slot.SNAPSHOT
        gone = ctx.out / (slot.SNAPSHOT + ".old")
        with slot.file_lock(ctx.out / slot.LOCK):
            # The new snapshot is written beside the old one, and takes its place only when it is complete. Two
            # renames swap them, so `snapshot` is never partial: a stop between them leaves no snapshot, which a hold
            # writes again from the commit of the old audit.json.
            # The name of hpflow 0.8.0 before this rule.
            slot.remove(ctx.out / (slot.SNAPSHOT + ".new"))
            new, index = slot.new_part(ctx.out, slot.SNAPSHOT + ".new")
            try:
                code, detail = write_commit(root, commit, paths, new, index)
            finally:
                index.unlink(missing_ok=True)
            if code != 0:
                slot.remove(new)
                # Nothing changed yet: the old snapshot and audit.json still name one commit.
                if not earlier:
                    incomplete.unlink(missing_ok=True)
                raise StepError(f"git checkout-index failed: {detail[-300:]}")
            # The slot can hold the old snapshot: a marker that says that it holds none makes `settle` fill it again.
            # It is written before the renames, so a stop between them cannot leave a marker that calls the slot
            # the new snapshot.
            slot.mark(ctx.out, None)
            slot.remove(gone)
            if snap.is_dir():
                snap.rename(gone)
            new.rename(snap)
            slot.remove(gone)
            slot.settle(ctx.out)
        snapshot = "written"
    report = {"command": "init", "ok": True, "audit": audit, "snapshot": snapshot, "src": str(ctx.out / slot.SNAPSHOT)}
    if old and old.get("commit") != commit:
        # The results of the steps are of the old commit: `status` and `gate` must not count them for the new one.
        aside = ctx.out / "old" / str(old.get("commit") or "unknown")[:12]
        # A move back to a commit and away again must not write over the results and waivers set aside before.
        n = 1
        while aside.exists():
            n += 1
            aside = aside.with_name(f"{str(old.get('commit') or 'unknown')[:12]}-{n}")
        moved = []
        for name in STEP_FILES:
            if (ctx.out / name).exists():
                aside.mkdir(parents=True, exist_ok=True)
                (ctx.out / name).replace(aside / name)
                moved.append(name)
        if moved:
            report["set_aside"] = {"folder": str(aside), "files": moved}
    write_json(ctx.out / "audit.json", audit)
    incomplete.unlink(missing_ok=True)
    if snapshot == "written":
        # The marker of a stopped `init` of hpflow 0.7: the slot now holds the new snapshot.
        (ctx.out / "src.incomplete").unlink(missing_ok=True)
    return report


# The files at the root of a Rust workspace that a cargo build reads.
CARGO_ROOT_FILES = ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "rust-toolchain", ".cargo")


def rust_build_paths(root: Path, commit: str) -> Tuple[List[str], List[str]]:
    """(the top-level folders that hold a Cargo.toml, the cargo files at the root) of a commit. A cargo build of one
    crate loads each member of the workspace, so the snapshot needs all of them. ([], []) with no Cargo.toml."""
    code, listing = git(root, "ls-tree", "-r", "-z", "--name-only", commit)
    names = listing.split("\0") if code == 0 else []
    folders = sorted({n.split("/", 1)[0] for n in names if n.endswith("/Cargo.toml") and "/" in n})
    if not folders and "Cargo.toml" not in names:
        return [], []
    tops = {n.split("/", 1)[0] for n in names if n}
    files = [f for f in CARGO_ROOT_FILES if f in names or f in tops]
    return folders, files


# The files of a node package that a test run or a parse reads, beside its package.json.
NODE_BUILD_FILES = ("package.json", "package-lock.json", "npm-shrinkwrap.json", "yarn.lock", "pnpm-lock.yaml",
                    "pnpm-workspace.yaml", ".npmrc", "jsconfig.json", "babel.config.js", "babel.config.json", ".babelrc")
NODE_BUILD_PREFIXES = ("tsconfig", "vitest.config.", "vite.config.", "vitest.workspace.", "vitest.setup.")


def node_build_paths(root: Path, commit: str, review: Sequence[str]) -> Tuple[List[str], List[str]]:
    """(the top-level folders that hold a package.json, the build files of each package that holds a path of
    `review` or such a folder) of a commit: package.json, lock files, tsconfig files and vitest config. A test run of
    a package reads them, so the snapshot needs them. ([], []) with no package.json."""
    code, listing = git(root, "ls-tree", "-r", "-z", "--name-only", commit)
    names = listing.split("\0") if code == 0 else []
    packages = sorted({str(PurePosixPath(n).parent) for n in names if PurePosixPath(n).name == "package.json"})
    if not packages:
        return [], []
    folders = sorted(p for p in packages if p != "." and "/" not in p)
    held = list(review) + folders
    # A package holds a path when the path is in its folder. The root package holds each path.
    used = {p for p in packages if p == "." or any(h == p or h.startswith(p + "/") for h in held)}
    files = []
    for n in names:
        parent, base = str(PurePosixPath(n).parent), PurePosixPath(n).name
        if parent in used and (base in NODE_BUILD_FILES or base.startswith(NODE_BUILD_PREFIXES)):
            files.append(n)
    return folders, files


def blood_build_paths(root: Path, commit: str) -> Tuple[List[str], List[str]]:
    """(the top-level folders and files with Blood code, the manifests at the root and the C files that a manifest
    names) of a commit. ([], []) with no package.blood."""
    code, listing = git(root, "ls-tree", "-r", "-z", "--name-only", commit)
    names = {n for n in listing.split("\0") if n} if code == 0 else set()
    manifests = sorted(n for n in names if PurePosixPath(n).name == blood.MANIFEST)
    if not manifests:
        return [], []
    code_files = [n for n in names if lang.language_of(n) == "blood"]
    # A folder with only test files is no code under audit. The compiler still loads it.
    folders = sorted({n.split("/", 1)[0] for n in code_files if not is_test_file(n)})
    files = [n for n in (blood.MANIFEST, blood.WORKSPACE, "package.lock") if n in names]
    files += sorted({n.split("/", 1)[0] for n in code_files} - set(folders))
    for m in manifests:
        for item in blood.manifest_files(git_source(root, commit, m)):
            path = os.path.normpath(PurePosixPath(m).parent / item).replace(os.sep, "/")
            if path in names:
                # The folder of a C file has its headers. The root of the repository is no such folder.
                files.append(str(PurePosixPath(path).parent) if "/" in path else path)
    folders += sorted({n.split("/", 1)[0] for n in manifests if "/" in n} - set(folders) - set(files))
    return folders, [f for f in dict.fromkeys(files) if f.split("/", 1)[0] not in folders]


def review_paths(audit: Dict[str, Any]) -> List[str]:
    """The paths whose changed functions are targets. `paths` can hold more: the files of a cargo build."""
    return audit.get("review_paths") or audit["paths"]


# ---------------------------------------------------------------- targets

def source_text(path: Path) -> str:
    """The text of a source file for `functions_of`. Bytes, not text mode: text mode makes a line end of each lone
    carriage return, and git does not, so the line numbers would not be those of git."""
    return decode_source(path.read_bytes())


def git_source(repo: Path, ref: str, path: str) -> str:
    """The text of a Python file at a commit, decoded as `decode_source` does. "" when git cannot show it."""
    try:
        p = subprocess.run(["git", "-C", str(repo), "show", f"{ref}:{path}"], capture_output=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired):
        return ""
    return decode_source(p.stdout) if p.returncode == 0 else ""


def parse_module(source: str) -> Optional[ast.Module]:
    """The syntax tree of a module, or None when it does not parse. A file that an editor saved with a byte order
    mark is valid Python, and the mark is not a line."""
    try:
        return ast.parse(source[1:] if source.startswith("\ufeff") else source)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        # A source with a null byte gives ValueError, and a very deep expression (generated code) RecursionError.
        return None


def functions_of(source: str) -> List[Dict[str, Any]]:
    """The functions and methods of a module: qualified name, first line (decorators included), last line.

    A function in a function is not in the list: it is a part of the outer function.

    Two definitions can have one qualified name (a property getter and its setter, or a function that a later
    `def` replaces). `nth` is the number of the definition among those with its name, in source order, and `of`
    is how many there are. The name and `nth` together are the identity of a function in its file."""
    tree = parse_module(source)
    if tree is None:
        return []
    # Python ends a line at "\r\n", at "\r" and at "\n", and git only at "\n". The lines of a diff hunk are lines of
    # git, so each line number of the parse becomes the line of git that holds the start of that line.
    git_line, n = [1], 1
    for m in re.finditer(r"\r\n|\r|\n", source):
        n += m.group() != "\r"
        git_line.append(n)

    def line(k: int) -> int:
        return git_line[min(k, len(git_line)) - 1]

    out: List[Dict[str, Any]] = []
    ats: Optional[List[Tuple[int, int]]] = None

    def at_line(d: ast.expr) -> int:
        # The parse gives the line of the expression of a decorator, and `@(` can stand on a line of its own before
        # it. The `@` of the decorator is the last one before its expression. The file is only read when it has one.
        nonlocal ats
        if ats is None:
            text = source[1:] if source.startswith("\ufeff") else source
            try:
                # Universal newlines, as the parse also ends a line at "\r".
                ats = [t.start for t in tokenize.generate_tokens(io.StringIO(text, newline=None).readline)
                       if t.exact_type == tokenize.AT]
            except (tokenize.TokenError, SyntaxError):
                ats = []
        return max([p[0] for p in ats if p < (d.lineno, d.col_offset)], default=d.lineno)

    # A stack, not recursion: each elif is an `if` in the `orelse` of the one before it, so a long chain is deep.
    # The stack holds iterators, so the visit order stays the source order: the sort below keeps that order for two
    # definitions on one git line (a lone "\r" ends a line only for the parse), and `nth` depends on it.
    stack: List[Tuple[Iterator[Any], str]] = [(iter(tree.body), "")]
    while stack:
        node = next(stack[-1][0], None)
        prefix = stack[-1][1]
        if node is None:
            stack.pop()
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            start = min([node.lineno] + [at_line(d) for d in node.decorator_list])
            out.append({"function": prefix + node.name, "start": line(start), "end": line(node.end_lineno or node.lineno)})
        elif isinstance(node, ast.ClassDef):
            stack.append((iter(node.body), prefix + node.name + "."))
        else:
            # A block statement (if, try, with, for, while, match) can hold a definition. Its name has no
            # part from the block: Python binds it in the module or the class, as a definition outside one.
            inner: List[Any] = []
            for _, value in ast.iter_fields(node):
                if isinstance(value, list):
                    inner += [x for x in value if isinstance(x, ast.stmt)]
                    for part in value:
                        # The handlers of a try statement and the cases of a match statement.
                        if not isinstance(part, ast.stmt) and isinstance(getattr(part, "body", None), list):
                            inner += part.body
            stack.append((iter(inner), prefix))

    out.sort(key=lambda fn: fn["start"])
    count: Dict[str, int] = {}
    for fn in out:
        count[fn["function"]] = count.get(fn["function"], 0) + 1
        fn["nth"] = count[fn["function"]]
    for fn in out:
        fn["of"] = count[fn["function"]]
    return out


HUNK = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def hunk_ranges(diff: str) -> Dict[str, List[Tuple[int, int]]]:
    """The line ranges of the hunks of a `git diff -U0` of one file: `old_ranges` are the lines that the change
    removed from the old file, and `new_ranges` are the lines that it added to the new file.

    Only a hunk header starts with "@@ ": each content line of a diff starts with "+", "-" or a backslash. The
    file headers are not read here, so the text of a changed line cannot be taken for one. A hunk that only adds
    lines has no old range, and a hunk that only removes lines has no new range."""
    out: Dict[str, List[Tuple[int, int]]] = {"old_ranges": [], "new_ranges": []}
    for line in lines_of(diff):
        m = HUNK.match(line)
        if not m:
            continue
        old_start, old_count = int(m.group(1)), 1 if m.group(2) is None else int(m.group(2))
        new_start, new_count = int(m.group(3)), 1 if m.group(4) is None else int(m.group(4))
        if old_count:
            out["old_ranges"].append((old_start, old_start + old_count - 1))
        if new_count:
            out["new_ranges"].append((new_start, new_start + new_count - 1))
    return out


def changed_files(repo: Path, a: str, b: str, paths: List[str]) -> List[Dict[str, Any]]:
    """Each file that differs between two commits: its old and new path and the line ranges of its hunks.

    The names come from `git diff --name-status -z`: a list with NUL between the fields, which git does not
    quote. So a name with a space, a tab, a quote or a non-ASCII character is the real name. The diff of one
    file gets its name as a literal path (see `common.git`), so a name such as `a[b].py` selects only that file."""
    code, out = git(repo, "diff", "--name-status", "-z", "--no-ext-diff", "-M", a, b, "--", *paths)
    if code != 0:
        raise StepError(f"git diff failed: {out[-300:]}")
    fields = out.split("\0")
    files: List[Dict[str, Any]] = []
    i = 0
    while i < len(fields) and fields[i]:
        status = fields[i]
        if status[0] in "RC":
            old, new = fields[i + 1], fields[i + 2]
            i += 3
        else:
            old = None if status[0] == "A" else fields[i + 1]
            new = None if status[0] == "D" else fields[i + 1]
            i += 2
        # The hunks must be the changed lines of the files themselves: no merge of near hunks (diff.interHunkContext),
        # no binary diff for a file marked `-diff` or `binary`, and no textconv text with other line numbers.
        code, diff = git(repo, "diff", "-U0", "--inter-hunk-context=0", "--text", "--no-textconv", "--no-color",
                         "--no-ext-diff", "-M", a, b, "--", *[p for p in (old, new) if p])
        if code != 0:
            raise StepError(f"git diff failed: {diff[-300:]}")
        hunks = [(int(m.group(1)), 1 if m.group(2) is None else int(m.group(2)), 1 if m.group(4) is None else int(m.group(4)))
                 for m in (HUNK.match(line) for line in lines_of(diff)) if m]
        files.append(dict({"old": old, "new": new, "hunks": hunks}, **hunk_ranges(diff)))
    return files


def new_line(line: int, hunks: List[Tuple[int, int, int]]) -> Optional[int]:
    """The line of the new file that holds an old line, or None when the change removed or replaced it. `hunks`
    holds the old start, the old count and the new count of each hunk of a `-U0` diff."""
    shift = 0
    for start, old_count, new_count in hunks:
        if old_count and start <= line < start + old_count:
            return None
        # A hunk with no old lines adds its lines after the old line `start`.
        if (old_count and start + old_count <= line) or (not old_count and start < line):
            shift += new_count - old_count
    return line + shift


def pair_definitions(old_fns: List[Dict[str, Any]], new_fns: List[Dict[str, Any]],
                     hunks: List[Tuple[int, int, int]]) -> Dict[int, Dict[str, Any]]:
    """The old definition of each new one, by the index of the new one in `new_fns`.

    Two definitions with one name pair when the unchanged lines of the old one are in the new one: a change can
    remove or add an earlier definition with the name, and then `nth` does not name the same definition. The
    definitions with no such line pair in their order, as `nth` paired them before."""
    pairs: Dict[int, Dict[str, Any]] = {}
    scores = []
    for o in old_fns:
        moved = [x for x in (new_line(k, hunks) for k in range(o["start"], o["end"] + 1)) if x is not None]
        for j, n in enumerate(new_fns):
            if n["function"] == o["function"]:
                score = sum(1 for x in moved if n["start"] <= x <= n["end"])
                if score:
                    scores.append((-score, o["start"], n["start"], id(o), j, o))
    used: set = set()
    for _, _, _, oid, j, o in sorted(scores, key=lambda s: s[:3]):
        if oid not in used and j not in pairs:
            used.add(oid)
            pairs[j] = o
    left_old: Dict[str, List[Dict[str, Any]]] = {}
    for o in old_fns:
        if id(o) not in used:
            left_old.setdefault(o["function"], []).append(o)
    for j, n in enumerate(new_fns):
        if j not in pairs and left_old.get(n["function"]):
            pairs[j] = left_old[n["function"]].pop(0)
    return pairs


def overlaps(fn: Dict[str, Any], ranges: List[Tuple[int, int]]) -> bool:
    return any(a <= fn["end"] and fn["start"] <= b for a, b in ranges)


def top_of(file: str, import_root: str = "") -> str:
    """The top-level module of a file: its first folder below the import root."""
    if import_root and file.startswith(import_root + "/"):
        file = file[len(import_root) + 1:]
    parts = Path(file).parts
    return parts[0] if len(parts) > 1 else Path(file).stem


def make_target(file: str, fn: Dict[str, Any], how: str, import_root: str = "") -> Dict[str, Any]:
    """The target of one function. `fn` is a record of `functions_of`.

    The id comes from the identity of the function: the file, the qualified name and `nth`. The first definition
    of a name has the id that hpflow 0.4 gave it, so an audit folder of 0.4 keeps its stored runs. A later
    definition of the same name has its number in the id, so it is a target of its own."""
    nth = fn["nth"]
    identity = (file, fn["function"]) if nth == 1 else (file, fn["function"], nth)
    return {"id": digest("target", *identity), "file": file, "function": fn["function"], "nth": nth, "of": fn["of"],
            "top": top_of(file, import_root),
            "lines": [fn["start"], fn["end"]], "length": fn["end"] - fn["start"] + 1, "source": how}


def target_label(t: Dict[str, Any]) -> str:
    """The name of a target for a worker. A name with more than one definition in its file gets the line of this one."""
    if (t.get("of") or 1) == 1:
        return t["function"]
    return f"{t['function']} (definition {t['nth']} of {t['of']} with this name, at line {t['lines'][0]})"


def in_paths(file: str, paths: List[str]) -> bool:
    return any(file == p or file.startswith(p.rstrip("/") + "/") for p in paths)


def cmd_targets(ctx: Context, changed: Optional[str], functions: Optional[List[str]], files: Optional[List[str]],
                max_lines: int, max_n: Optional[int]) -> Dict[str, Any]:
    audit = ctx.audit()
    import_root = audit.get("import_root") or ""
    repo = Path(audit["repo"])
    candidates: List[Dict[str, Any]] = []
    skipped: List[Dict[str, Any]] = []
    if changed:
        a, b = range_refs(repo, changed)
        end = commit_of(repo, b) or ""
        if end != audit["commit"]:
            # The reviewers read the snapshot of the audit commit, so the targets and their lines must be of it.
            raise UsageError(f"the audit is of {audit['commit'][:12]}, and {changed} ends at {end[:12]}: "
                             "the targets of a change need a range that ends at the commit of the audit")
        # The files before the change, for a language whose parse of one file reads its package.
        before = CommitTree(repo, a)
        for f in changed_files(repo, a, b, audit["paths"]):
            old_lang = lang.language_of(f["old"]) if f["old"] else None
            new_lang = lang.language_of(f["new"]) if f["new"] else None
            if old_lang and new_lang != old_lang and f["new"] and not new_lang:
                # The functions left the code that hpflow reads, as when the file is deleted.
                f = dict(f, new=None)
            if new_lang and f["old"] and new_lang != old_lang:
                # The functions are new to the code of their language, as when the file is added.
                f = dict(f, old=None)
            path = f["new"] or f["old"]
            if not path or not in_paths(path, review_paths(audit)):
                continue
            if not lang.language_of(path):
                name = lang.unread_language(f["new"]) if f["new"] else None
                if name and not is_test_file(f["new"]) and not in_paths(f["new"], list(EXTRA_PATHS)):
                    # Code that no reviewer reads: a row that is not reviewed, so the gate does not pass on it.
                    # The extra paths (`docs`, ...) are context of the audit, not code under audit: a site script in
                    # `docs/` changes in each release and gives no row.
                    skipped.append({"file": f["new"], "function": None, "reason": f"{UNREAD_REASON} ({name})",
                                    "lines": [list(r) for r in f["new_ranges"]]})
                continue
            missing = lang.of(path).unavailable(path, repo)
            if missing:
                # The tool that reads the file is not here: the code is not reviewed, so the gate does not pass on it.
                # A deleted file and a test file hold no code under audit, and the extra paths are context, as for a
                # language that hpflow does not read.
                if not f["new"] or is_test_file(path) or in_paths(path, list(EXTRA_PATHS)):
                    continue
                skipped.append({"file": path, "function": None,
                                "reason": f"{UNREAD_REASON} on this machine ({lang.of(path).title}): {missing}",
                                "lines": [list(r) for r in f["new_ranges"]]})
                continue
            homeless = lang.of(path).repro_home_missing(path, ctx.src, ctx.repo()) if f["new"] else None
            if homeless:
                # A repro of a function of the file cannot run, so no claim about it can be shown: the code is not
                # reviewed, and the gate does not pass on it. A test file and the extra paths hold no code under audit.
                if not is_test_file(path) and not in_paths(path, list(EXTRA_PATHS)):
                    skipped.append({"file": path, "function": None, "reason": f"{NO_REPRO_REASON}: {homeless}",
                                    "lines": [list(r) for r in f["new_ranges"]]})
                continue
            new_text = git_source(repo, b, f["new"]) if f["new"] else ""
            tree = lang.of(path).reads_tree
            new_root = ctx.src if tree else repo
            if f["new"] and not lang.parses(path, new_text, new_root):
                # Not "removed": the functions can still be there, and no function of the file can be a target.
                # A test file is never a target, so its reason stays "test file" (it holds no code under audit).
                reason = "test file" if is_test_file(path) else "the file does not parse at the end of the range"
                skipped.append({"file": path, "function": None, "reason": reason})
                continue
            new_fns = lang.functions_of(path, new_text, new_root) if f["new"] else []
            old_text = git_source(repo, a, f["old"]) if f["old"] else ""
            old_root = before.path() if tree and f["old"] else repo
            old_fns = lang.functions_of(f["old"] or path, old_text, old_root) if f["old"] or not tree else []
            old_parsed = lang.parses(f["old"] or path, old_text, old_root) if f["old"] or not tree else True
            how = "changed"
            if tree and f["old"] and f["new"] and not old_parsed:
                # The package before the change does not load (an old compiler version, a missing dependency), which
                # says nothing about the file. The functions that lost only lines are not known, so each one counts.
                f, how = dict(f, old=None), "changed: the package before the change does not load"
            # The change touched a function of the new file when a hunk added a line to it, when a hunk removed a
            # line from the definition that it had before, or when it now holds an old line from outside that
            # definition (a removed `def` line joins the body of the next function to it).
            pairs = pair_definitions(old_fns, new_fns, f.get("hunks") or [])
            kept = {id(o) for o in pairs.values()}
            moves: List[Tuple[int, Optional[int]]] = []

            def touched(j: int) -> bool:
                was, fn = pairs.get(j), new_fns[j]
                if not f["old"]:
                    return True
                if overlaps(fn, f["new_ranges"]) or (was is not None and overlaps(was, f["old_ranges"])):
                    return True
                if was is None:
                    # A new qualified name: an edit of an outer line (a class line) can rename a method and leave
                    # each line of it, and the old name is then reported removed. An old file that did not parse
                    # has no names, so there only the added lines count.
                    return old_parsed
                if not moves:
                    moves.extend((k, new_line(k, f.get("hunks") or [])) for k in range(1, old_text.count("\n") + 2))
                # An old line can also leave it: an added `def` line takes the tail of the function.
                return any(x is not None and (was["start"] <= k <= was["end"]) != (fn["start"] <= x <= fn["end"])
                           for k, x in moves)

            if is_test_file(path):
                hit = [fn for j, fn in enumerate(new_fns) if touched(j)]
                for fn in hit:
                    skipped.append({"file": path, "function": fn["function"], "reason": "test file"})
                if not hit:
                    skipped.append({"file": path, "function": None, "reason": "test file"})
                continue
            for fn in old_fns:
                # A definition that the new file does not have under its qualified name. A renamed one is a target
                # under its new name (see `touched`).
                if id(fn) not in kept:
                    skipped.append({"file": path, "function": fn["function"], "reason": "removed"})
            for j, fn in enumerate(new_fns):
                if touched(j):
                    if fn.get("test"):
                        # A Rust test function, or a function of a `#[cfg(test)]` module: no code under audit.
                        skipped.append({"file": path, "function": fn["function"], "reason": "test code"})
                        continue
                    candidates.append(make_target(f["new"], fn, how, import_root))
        before.close()
    else:
        wanted: List[Tuple[str, Optional[str]]] = []
        for spec in functions or []:
            parts = split_spec(spec)
            if parts is None:
                raise UsageError(f"--function takes FILE:NAME, not {spec}")
            file, name = parts
            wanted.append((repo_path(file, "--function"), name))
        # The form of git, so `./pkg/m.py` and `pkg/m.py` give one target with the id that `--changed` gives it.
        wanted += [(repo_path(file, "--file"), None) for file in files or []]
        for file, name in wanted:
            path = ctx.src / file
            if not path.is_file():
                raise UsageError(f"{file} is not in the snapshot {ctx.src}")
            text = source_text(path)
            if lang.reader(file) is None:
                skipped.append({"file": file, "function": None,
                                "reason": f"not a file in a language that hpflow reads ({lang.read_titles()})"})
                continue
            missing = lang.of(file).unavailable(file, repo) if lang.of(file) else None
            if missing:
                raise UsageError(f"hpflow cannot read {file} on this machine: {missing}")
            homeless = lang.of(file).repro_home_missing(file, ctx.src, ctx.repo()) if lang.of(file) else None
            if homeless:
                raise UsageError(f"no repro can run for {file}: {homeless}")
            root = ctx.src if lang.reads_tree(file) else repo
            if name is None and not lang.parses(file, text, root):
                # As `--changed` does: the user must see that the named file is not in the review.
                skipped.append({"file": file, "function": None, "reason": "the file does not parse"})
                continue
            fns = lang.functions_of(file, text, root)
            if name is None:
                fns = [fn for fn in fns if not fn.get("test")]
            if name is not None:
                fns = [fn for fn in fns if fn["function"] == name]
                if not fns:
                    raise UsageError(f"no function {name} in {file}")
            for fn in fns:
                candidates.append(make_target(file, fn, "function" if name else "file", import_root))
    seen, targets = set(), []
    for t in sorted(candidates, key=lambda t: (t["file"], t["lines"][0])):
        if t["id"] in seen:
            continue
        seen.add(t["id"])
        if t["length"] > max_lines:
            skipped.append({"file": t["file"], "function": t["function"],
                            "reason": f"too long ({t['length']} lines, the limit is {max_lines})"})
        elif max_n is not None and len(targets) >= max_n:
            skipped.append({"file": t["file"], "function": t["function"], "reason": f"over --max {max_n}"})
        else:
            targets.append(t)
    unrunnable = probe_files(ctx, list(dict.fromkeys(t["file"] for t in targets)), import_root)
    if unrunnable and not changed:
        file, why = next(iter(unrunnable.items()))
        raise UsageError(f"no repro can run for {file}: {why}")
    for file, why in unrunnable.items():
        # A repro that only loads the file did not run, so no repro of a function of the file can: its code is not
        # reviewed, and the gate does not pass on it.
        lines = [t["lines"] for t in targets if t["file"] == file]
        skipped.append({"file": file, "function": None, "reason": f"{NO_REPRO_REASON}: {why}", "lines": lines})
    targets = [t for t in targets if t["file"] not in unrunnable]
    data = {"mode": "changed" if changed else "named", "changed": changed, "max_lines": max_lines, "targets": targets,
            "skipped": skipped}
    write_json(ctx.out / "targets.json", data)
    return {"command": "targets", "ok": True, "targets": [f"{t['file']}:{t['function']}" for t in targets],
            "skipped": skipped}


def probe_files(ctx: Context, files: List[str], import_root: str, timeout: float = 60) -> Dict[str, str]:
    """For each file of `files` whose probe repro (see `Language.probe_snippet`) does not run in the slot: why not.

    The probe runs as a repro of the review runs: in the same slot, with the same runner (the Python of the audit, the
    crate, the vitest). So each cause that stops a repro (a missing package of the project, a crate that does not
    build, a file that is no module of a test target, a file whose imports do not resolve) gives a row here."""
    if not files or not ctx.src.is_dir():
        # No snapshot (`init` makes it): no repro can run here, and the review copies the snapshot too.
        return {}
    python: Optional[str] = None
    repo, found = ctx.repo(), {}
    with tempfile.TemporaryDirectory(prefix="hpflow-probe-") as tmp:
        for n, file in enumerate(files):
            language = lang.of(file)
            text = language.probe_snippet(file, import_root) if language else None
            if text is None:
                continue
            if python is None and language.name == "python":
                # Only a Python repro uses it. An audit folder with no `python` is a usage error, as in the review.
                python = ctx.python()
            snippet = Path(tmp) / f"probe_{n}{language.repro_suffix}"
            snippet.write_text(text, encoding="utf-8")
            with slot.held(ctx.out) as here:
                got = run_repro(here, snippet, ctx.home, python or "", timeout=timeout, import_root=import_root,
                                file=file, repo=repo)
            if not got.get("ok"):
                message = " ".join(str(got.get("message") or "").split())
                found[file] = f"a repro that only loads the file did not run ({got.get('error')}: {message[:400]})"
    return found


# ---------------------------------------------------------------- review

def prepare_folder(ctx: Context, folder: Path) -> None:
    if folder.exists():
        shutil.rmtree(folder)
    folder.mkdir(parents=True)
    copy_tree(ctx.src, folder / "project")
    if next((folder / "project").rglob("package.blood"), None):
        # A worker has no other way to run a Blood repro: Claude Code refuses `cp -r`, and `project/` does not have the
        # C files that git does not track.
        (folder / briefs.BLOOD_RUN).write_text(
            check_script(folder, "hpflow.blood", ["repro", "--repo", str(ctx.repo()), "--folder", str(folder)]), encoding="utf-8")


def review_groups(targets: List[Dict[str, Any]], group: str, group_size: int) -> List[List[Dict[str, Any]]]:
    """The targets of one reviewer session: one function, or the functions of one file in parts of `group_size`."""
    if group == "function":
        return [[t] for t in targets]
    by_file: Dict[str, List[Dict[str, Any]]] = {}
    for t in targets:
        by_file.setdefault(t["file"], []).append(t)
    out: List[List[Dict[str, Any]]] = []
    for ts in by_file.values():
        ts = sorted(ts, key=lambda t: t["lines"][0])
        out += [ts[i:i + group_size] for i in range(0, len(ts), group_size)]
    return out


def unsteady(ctx: Context, tree: Optional[Path], snippet: Path, python: str, repro_timeout: float, import_root: str,
             first: Dict[str, Any], file: Optional[str] = None) -> Optional[str]:
    """The reason when a second run of a repro that ran gives another result on the same tree, else None.

    `tree`: the tree of `first`, None for the snapshot (see `slot.held`). Each run is in the slot, so two results are
    compared as plain text. The second run has a hold of its own, so a write of the first run in the slot does not
    change the tree of the second.

    Each repro runs in a new process, so a result that holds a time, a random value or the address of an object can
    change from run to run. Such a result cannot show later that the code changed. (The hash seed is fixed, see
    `snippet_env`, so the repr of a set of strings is steady.)"""
    with slot.held(ctx.out, tree) as here:
        again = run_repro(here, snippet, ctx.home, python, timeout=repro_timeout, import_root=import_root, file=file,
                          repo=ctx.repo())
    if again.get("ok") and again.get("result") == first["result"]:
        return None
    second = again.get("result") if again.get("ok") else again.get("error")
    return f"the repro gives two results on one source: {first['result']!r:.150} and {second!r:.150}"


def finding_id(used: set, run: str, n: Any) -> str:
    """The id of a finding of one run. A reviewer can repeat `n`, and each later finding with it gets a number, so
    no two claims share an id in `verify`, `status` and confirmed.json."""
    fid, k = f"{run}-{n}", 1
    while fid in used:
        k += 1
        fid = f"{run}-{n}-{k}"
    used.add(fid)
    return fid


def repro_grade(ctx: Context, snippet: Path, python: str, repro_timeout: float, import_root: str,
                file: Optional[str] = None) -> Dict[str, Any]:
    """The script gate of one finding: grade 1 and the result when the repro runs on the source under audit and
    gives the same result on a second run, else grade 0 and the reason. No model call."""
    if not snippet.exists():
        return {"grade": 0, "reason": "no repro file"}
    with slot.held(ctx.out) as here:
        got = run_repro(here, snippet, ctx.home, python, timeout=repro_timeout, import_root=import_root, file=file,
                        repo=ctx.repo())
    # The later steps compare a new run with this result.
    reason = unsteady(ctx, None, snippet, python, repro_timeout, import_root, got, file) if got.get("ok") else None
    if got.get("ok"):
        if reason:
            return {"run_result": got, "grade": 0, "result": got["result"], "reason": reason}
        return {"run_result": got, "grade": 1, "result": got["result"]}
    if got.get("error") == "time limit":
        reason = f"the repro timed out ({repro_timeout} seconds)"
    elif got.get("error") == "no run":
        # The runner names the cause: no run() function, or no package or crate that holds the file.
        reason = got.get("message") or "the repro file defines no run() function"
    elif got.get("error") == "no output":
        # The interpreter stopped (os._exit, a crash), so nothing was raised.
        reason = "the repro process ended without a result" + (f": {got.get('message')}" if got.get("message") else "")
    elif got.get("not_imported") and not got.get("in_code") and (got.get("error") in MISSING or got.get("before_run")):
        # A module of the tree can raise another error at its top level. When that stops the import of the repro,
        # run() is never called, so "run() raised" would be false.
        reason = f"the repro cannot import the function: {got.get('error')}: {got.get('message')}"
    elif got.get("error") == "no build":
        reason = f"the Rust repro does not build: {got.get('message')}"
    elif got.get("before_run"):
        # The top level of the repro file raised (or did not compile), so run() was never called.
        reason = f"the repro failed before run() was called: {got.get('error')}: {got.get('message')}"
    elif got.get("error") in MISSING:
        # The function can raise such an error itself, so the class name does not show a failed import.
        reason = f"run() raised {got.get('error')} (a name may be missing): {got.get('message')}"
    else:
        reason = f"run() raised {got.get('error')}: {got.get('message')}"
    return {"run_result": got, "grade": 0, "reason": reason}


def redo_set(targets: List[Dict[str, Any]], specs: Optional[List[str]]) -> set:
    """The (file, function) pairs of `--redo-function FILE:NAME`. A usage error when a pair is not a target."""
    known = {(t["file"], t["function"]) for t in targets}
    out = set()
    for spec in specs or []:
        parts = split_spec(spec)
        if parts is None:
            raise UsageError(f"--redo-function needs FILE:NAME, not {spec!r}")
        file, name = parts
        file = file.replace("\\", "/")
        pair = (file[2:] if file.startswith("./") else file, name)
        if pair not in known:
            raise UsageError(f"--redo-function {spec}: no target with this file and name in targets.json")
        out.add(pair)
    return out


def cmd_review(ctx: Context, model: Optional[str], shell: bool, passes: int, repro_timeout: float, group: str = "function",
               group_size: int = 6, short_prompt: bool = False, redo_functions: Optional[List[str]] = None) -> Dict[str, Any]:
    """Review each target, or take its stored review. `redo_functions` names targets whose review runs again: a
    repro that does not run on a fixed commit gets a new one, and `verify` then judges the new claims."""
    audit = ctx.audit()
    import_root = audit.get("import_root") or ""
    # The folder of a worker that is first on the import path of a repro.
    root = "project/" + (f"{import_root}/" if import_root else "")
    targets = (read_json(ctx.out / "targets.json") or {}).get("targets")
    if targets is None:
        raise UsageError("no targets.json: run `targets` first")
    redo = redo_set(targets, redo_functions)
    python = ctx.python()
    adapter, template = ctx.check_adapter()
    mid = adapters.model_id(adapter, adapters.model_or_default(adapter, model, "sonnet", "--model"))
    payload = adapters.payload(adapter, shell=shell, lean=ctx.lean, effort=ctx.effort, agent_cmd=template, reviewer=short_prompt)
    key = adapter_key(adapter, template, ctx.effort)
    if short_prompt and ctx.lean and adapter == adapters.DEFAULT_ADAPTER:
        # The short prompt changes the system prompt and the brief, so its records are not those of the default prompt.
        # It changes neither on another adapter or with the user's settings, and the record of that prompt is reused.
        key.append("short_prompt")
    # An older hpflow put `short_prompt` in the id also where it had no effect, and such a record is reused too.
    keys = [key] + ([key + ["short_prompt"]] if short_prompt and "short_prompt" not in key else [])
    ctx.keep_adapter()
    arm = "shell" if shell else "plain"
    arm_text = briefs.REVIEW_ARM[arm] + (adapters.review_hint(adapter) if ctx.lean and short_prompt else "")
    jobs = [(ts, p) for ts in review_groups(targets, group, group_size) for p in range(1, passes + 1)]

    def one(job: Tuple[List[Dict[str, Any]], int]) -> Tuple[Dict[str, Any], bool]:
        ts, p = job
        t = ts[0]
        single = group == "function"
        rids = [digest("review", audit["commit"], t["id"], p, *k, mid, arm) if single
                else digest("review", audit["commit"], "file", *[x["id"] for x in ts], p, *k, mid, arm) for k in keys]
        rid = rids[0]
        fresh = any((x["file"], x["function"]) in redo for x in ts)
        for r in ([] if fresh else map(ctx.stored, rids)):
            if r:
                return r, False
        folder = ctx.out / "runs" / rid
        prepare_folder(ctx, folder)
        language = lang.of(t["file"]) or lang.named(None)
        arm_here = language.brief(arm_text)
        if single:
            task = language.brief(briefs.REVIEW).format(
                function=target_label(t), file=t["file"], top=t["top"], arm_text=arm_here, root=root)
            check = shell_python(briefs.REVIEW_CHECK)
        else:
            write_json(folder / "functions.json", [target_label(x) for x in ts])
            task = language.brief(briefs.REVIEW_FILE).format(
                functions="\n".join(f"- `{target_label(x)}`" for x in ts), file=t["file"], top=t["top"], root=root,
                per_function=briefs.PER_FUNCTION, arm_text=arm_here)
            check = shell_python(briefs.REVIEW_FILE_CHECK)
        graph = agent_graph(f"hpf-{rid}", task, ["findings.json", "finding_*" + lang.repro_suffix(t["file"])], adapter, mid,
                            payload, check=check, python=python, timeout=2400)
        r = ctx.runner.run(graph, folder)
        r.update(kind="review", run=rid, folder=str(folder), target=t["id"], targets=[x["id"] for x in ts], pass_n=p,
                 adapter=adapter, model=mid, arm=arm, finished=now())
        ctx.save(rid, r)
        return r, True

    results = pool_map(ctx, one, jobs)
    records = [r for r, _ in results]
    findings: List[Dict[str, Any]] = []
    by_id = {t["id"]: t for t in targets}

    def gate(r: Dict[str, Any]) -> List[Dict[str, Any]]:
        folder = Path(r["folder"])
        items = read_json(folder / "findings.json")
        if not isinstance(items, list):
            # Store the note: `status` and `gate` read the record, and a run with no report is not a review.
            r["note"] = "no valid findings.json"
            ctx.save(r["run"], r)
            return []
        out = []
        mine = [by_id[i] for i in (r.get("targets") or [r["target"]])]
        by_name = {target_label(t): t for t in mine}
        seen: Dict[str, int] = {}
        used: set = set()
        dropped: List[str] = []
        # The group decides the brief, so it decides the rules: a file chunk can hold one function.
        single = group == "function"
        for i, f in enumerate(items[:5] if single else items):
            if not isinstance(f, dict):
                continue
            n = f.get("n", i + 1)
            t = mine[0] if single else by_name.get(str(f.get("function")))
            if t is None:
                dropped.append(f"finding {n} names a function that is not in the list")
                continue
            seen[t["id"]] = seen.get(t["id"], 0) + 1
            if not single and seen[t["id"]] > briefs.PER_FUNCTION:
                continue
            repro = folder / f"finding_{n}{lang.repro_suffix(t['file'])}"
            row = {"id": finding_id(used, r["run"], n), "run": r["run"], "n": n, "target": t["id"], "file": t["file"],
                   "function": t["function"], "model": r["model"], "claim": str(f.get("claim"))[:600],
                   "expected": str(f.get("expected"))[:300], "confidence": f.get("confidence"),
                   "repro": str(repro)}
            row.update(repro_grade(ctx, repro, python, repro_timeout, import_root, t["file"]))
            out.append(row)
        if dropped:
            # Not `note`: the run reviewed its functions. The record must still show each finding that was dropped.
            r["note_unknown_function"] = "; ".join(dropped)
            ctx.save(r["run"], r)
        return out

    for rows in pool_map(ctx, gate, records):
        findings.extend(rows)
    write_json(ctx.out / "review.json", {"adapter": adapter, "model": mid, "arm": arm, "passes": passes, "group": group,
                                         "runs": [r["run"] for r in records], "findings": findings})
    failed = [{"run": r["run"], "target": r["target"], "error": r.get("error") or r.get("note") or r.get("status")}
              for r in records if r.get("error") or r.get("note")]
    report = {"command": "review", "ok": not failed, "runs": len(records), "worker_runs": sum(1 for _, n in results if n),
              "reused": sum(1 for _, n in results if not n), "group": group, "findings": len(findings),
              "grade_1": sum(1 for f in findings if f["grade"] == 1),
              "grade_0": [{"id": f["id"], "reason": f["reason"]} for f in findings if f["grade"] == 0],
              "failed_runs": failed,
              "dropped_findings": [{"run": r["run"], "reason": r["note_unknown_function"]}
                                   for r in records if r.get("note_unknown_function")]}
    report.update(adapter_report(ctx, adapter))
    report.update(costs(records))
    return report


# ---------------------------------------------------------------- import

NO_ANSWER_REASON = "the worker gave no answer for this claim"


def place_claim(ctx: Context, audit: Dict[str, Any], e: Dict[str, Any]) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    """The function of the snapshot that an outside claim is about: the claim with its target, or the reason why
    the ladder cannot take it. The ladder works on one Python function of the audited paths."""
    file = e["file"].replace("\\", "/")
    try:
        if Path(file).is_absolute():
            # Some tools give the full path of the file on the machine of the run.
            file = Path(file).resolve().relative_to(Path(audit["repo"]).resolve()).as_posix()
        file = repo_path(file, "file")
    except (UsageError, ValueError, OSError):
        return None, "the path is not inside the repository"
    if lang.language_of(file) is None:
        return None, f"not a file in a language that hpflow reads ({lang.read_titles()})"
    if is_test_file(file):
        return None, "a test file"
    path = ctx.src / file
    if not in_paths(file, review_paths(audit)) or not path.is_file():
        return None, "the file is not in the snapshot of the audit (paths: " + ", ".join(review_paths(audit)) + ")"
    fns = [fn for fn in lang.functions_of(file, source_text(path), ctx.src if lang.reads_tree(file) else Path(audit["repo"])) if not fn.get("test")]
    name, line = e["function"], e["line"]
    # A tool can give a method with no class name, so a name fits its exact match and each method with that name.
    named = [fn for fn in fns if fn["function"] == name or fn["function"].endswith("." + name)] if name else []
    inside = [fn for fn in named or fns if line is not None and fn["start"] <= line <= fn["end"]]
    if inside:
        # The line is the exact place: among the functions with the name, or in the file when no function has it.
        found = inside
    elif not named:
        return None, f"line {line} is in no function" if line is not None else f"no function {name} in the file"
    else:
        # No line, or a line outside each function with the name: the name decides, and the exact name comes first.
        found = [fn for fn in named if fn["function"] == name] or named
        if len(found) > 1:
            return None, f"{len(found)} functions have the name {name}: give " + ("the line" if line is None else "a line inside one of them")
    target = make_target(file, found[0], "import", audit.get("import_root") or "")
    return {"id": digest("outside", file, target["function"], target["nth"], e["claim"]), "file": file,
            "function": target["function"], "target": target, "claim": e["claim"], "source": e["source"]}, None


def cmd_import(ctx: Context, files: List[str], source: Optional[str], model: Optional[str], repro_timeout: float) -> Dict[str, Any]:
    """Take the findings of another reviewer into the ladder. A worker must show each claim with a repro. A claim
    with a repro that runs is a finding of grade 1, and `verify` judges it like a finding of `review`."""
    audit = ctx.audit()
    import_root = audit.get("import_root") or ""
    root = "project/" + (f"{import_root}/" if import_root else "")
    python = ctx.python()
    adapter, template = ctx.check_adapter()
    mid = adapters.model_id(adapter, adapters.model_or_default(adapter, model, "sonnet", "--model"))
    payload = adapters.payload(adapter, shell=True, lean=ctx.lean, effort=ctx.effort, agent_cmd=template)
    key = adapter_key(adapter, template, ctx.effort)
    claims: Dict[str, Dict[str, Any]] = {}
    skipped: List[Dict[str, Any]] = []
    for name in files:
        entries, bad = outside.read(Path(name).expanduser(), source)
        skipped += bad
        for e in entries:
            claim, why = place_claim(ctx, audit, e)
            if claim is None:
                skipped.append({"file": name, "index": e["index"], "reason": why, "place": e["file"]})
            else:
                # Two tools, or one tool two times, can give the same text for one function.
                claims.setdefault(claim["id"], claim)
    ctx.keep_adapter()
    by_target: Dict[str, List[Dict[str, Any]]] = {}
    for c in claims.values():
        by_target.setdefault(c["target"]["id"], []).append(c)
    jobs = [cs[i:i + briefs.IMPORT_PART] for cs in by_target.values() for i in range(0, len(cs), briefs.IMPORT_PART)]

    def one(cs: List[Dict[str, Any]]) -> Tuple[Dict[str, Any], bool]:
        t = cs[0]["target"]
        rid = digest("import", audit["commit"], t["id"], *key, mid, *[c["id"] for c in cs])
        r = ctx.stored(rid)
        if r:
            return r, False
        folder = ctx.out / "runs" / rid
        prepare_folder(ctx, folder)
        write_json(folder / "outside_claims.json", [{"n": n, "claim": c["claim"], "from": c["source"]} for n, c in enumerate(cs, 1)])
        language = lang.of(t["file"]) or lang.named(None)
        task = language.brief(briefs.IMPORT).format(
            n=len(cs), function=target_label(t), file=t["file"], top=t["top"], root=root,
            arm_text=language.brief(briefs.REVIEW_ARM["shell"]))
        graph = agent_graph(f"hpf-{rid}", task, ["findings.json", "finding_*" + lang.repro_suffix(t["file"]), "not_shown.json"],
                            adapter, mid, payload,
                            check=shell_python(briefs.IMPORT_CHECK), timeout=2400, python=python)
        r = ctx.runner.run(graph, folder)
        r.update(kind="import", run=rid, folder=str(folder), target=t["id"], claims=[c["id"] for c in cs], adapter=adapter,
                 model=mid, finished=now())
        ctx.save(rid, r)
        return r, True

    results = pool_map(ctx, one, jobs)
    records = [r for r, _ in results]

    def gate(r: Dict[str, Any]) -> List[Dict[str, Any]]:
        folder = Path(r["folder"])
        shown, not_shown = read_json(folder / "findings.json"), read_json(folder / "not_shown.json")
        if not isinstance(shown, list) or not isinstance(not_shown, list):
            shown, not_shown = [], []
            r["note"] = "no valid findings.json and not_shown.json"
        by_n = {f.get("n"): f for f in shown if isinstance(f, dict)}
        no_n = {f.get("n"): f for f in not_shown if isinstance(f, dict)}
        out = []
        for n, cid in enumerate(r["claims"], 1):
            c = claims[cid]
            t = c["target"]
            row = {"id": f"{r['run']}-{n}", "run": r["run"], "n": n, "target": t["id"], "file": t["file"], "function": t["function"],
                   "model": r["model"], "source": c["source"], "outside": cid, "outside_claim": c["claim"],
                   "repro": str(folder / f"finding_{n}{lang.repro_suffix(t['file'])}")}
            if n in by_n:
                f = by_n[n]
                row.update(claim=str(f.get("claim"))[:600], expected=str(f.get("expected"))[:300], confidence=f.get("confidence"))
                row.update(repro_grade(ctx, Path(row["repro"]), python, repro_timeout, import_root, t["file"]))
            elif n in no_n:
                row.update(claim=c["claim"][:600], grade=0, not_shown=True,
                           reason="not shown by a repro: " + str(no_n[n].get("reason"))[:400])
            else:
                # A claim with no answer is not a claim that is false. The run counts as failed.
                row.update(claim=c["claim"][:600], grade=0, reason=NO_ANSWER_REASON)
                r["note"] = r.get("note") or f"no answer for claim {n}"
            out.append(row)
        if r.get("note"):
            ctx.save(r["run"], r)
        return out

    findings: List[Dict[str, Any]] = []
    for rows in pool_map(ctx, gate, records):
        findings.extend(rows)
    write_json(ctx.out / "imports.json", {"adapter": adapter, "model": mid, "files": [str(f) for f in files],
                                          "claims": [{k: c[k] for k in ("id", "file", "function", "claim", "source")}
                                                     for c in claims.values()],
                                          "skipped": skipped, "runs": [r["run"] for r in records], "findings": findings})
    failed = [{"run": r["run"], "target": r["target"], "error": r.get("error") or r.get("note") or r.get("status")}
              for r in records if r.get("error") or r.get("note")]
    report = {"command": "import", "ok": not failed, "claims": len(claims), "skipped": skipped,
              "runs": len(records), "worker_runs": sum(1 for _, n in results if n), "reused": sum(1 for _, n in results if not n),
              "grade_1": sum(1 for f in findings if f["grade"] == 1),
              "not_shown": [{"id": f["id"], "reason": f["reason"]} for f in findings if f.get("not_shown")],
              "grade_0": [{"id": f["id"], "reason": f["reason"]} for f in findings if f["grade"] == 0 and not f.get("not_shown")],
              "failed_runs": failed}
    report.update(adapter_report(ctx, adapter))
    report.update(costs(records))
    return report


# ---------------------------------------------------------------- change

CHANGE_SOURCE = "hpf change"


def range_refs(repo: Path, changed: str) -> Tuple[str, str]:
    """The two commit ids of `A..B`. A usage error when the text is not such a range or a ref is not a commit.

    The ids, not the refs: a caller adds `:path` to them, and git reads `:/text:path` as one search text."""
    if ".." not in changed or "..." in changed:
        raise UsageError("--changed takes A..B")
    a, b = changed.split("..", 1)
    b = b or "HEAD"
    ids = []
    for ref in (a, b):
        commit = commit_of(repo, ref)
        if commit is None:
            raise UsageError(f"the ref {ref} is not a commit of {repo}")
        ids.append(commit)
    return ids[0], ids[1]


def remove_dead_parts(tree: Path) -> None:
    """Remove the part folders of `tree` that a killed process left: their process no longer runs.

    Only on POSIX, where signal 0 only asks if a process runs. On Windows `os.kill` ends the process, so the part
    folders of a killed run stay there. A process that now has the pid of a dead run keeps its folder too."""
    if WINDOWS:
        return
    for part in tree.parent.glob(f"{glob.escape(tree.name)}.part-*"):
        pid = part.name[len(tree.name) + len(".part-"):].split("-")[0]
        if not pid.isdigit() or int(pid) == os.getpid():
            continue
        try:
            os.kill(int(pid), 0)
        except ProcessLookupError:
            try:
                slot.remove(part)
            except FileNotFoundError:
                # A second gate of the audit folder removes it at the same time.
                pass
        except OSError:
            # The process runs as another user.
            continue


def commit_tree(ctx: Context, repo: Path, commit: str, paths: List[str], kind: str) -> Path:
    """The folder `<out>/<kind>/<commit>-<paths>` with the audited paths of a commit. A path that the commit does
    not have is left out. The folder is written one time. The paths are a part of the name: an `init` with other
    paths must not get the folder of the old paths.

    hpflow 0.7 ran its repros in such a folder, so a folder of 0.7 can hold what they wrote. The name of 0.8 is
    another one, and a tree of 0.7 is never used."""
    # JSON of the list: `digest` joins its parts with "|", so ["a", "b"] and ["a|b"] would get one name.
    tree = ctx.out / kind / f"{commit[:12]}-{digest('tree', json.dumps(paths))[-8:]}"
    if tree.is_dir():
        return tree
    # A folder of another name until it is complete: an interrupted or killed run must not leave a partial tree.
    # Each process and thread has its own part folder and git index: two gates of one audit folder can write a tree at one
    # time, and one must not write its commit into the tree of the other.
    own = f"{os.getpid()}-{threading.get_ident()}"
    part = tree.with_name(f"{tree.name}.part-{own}")
    index = ctx.out / f"{kind}.{own}.index"
    remove_dead_parts(tree)
    slot.remove(part)
    part.mkdir(parents=True)
    try:
        code, detail = write_commit(repo, commit, paths, part, index)
    except BaseException:
        # Ctrl-C too: no later run has the name of this part folder, so it must go now.
        slot.remove(part)
        raise
    finally:
        for f in (index, index.with_name(index.name + ".lock")):
            f.unlink(missing_ok=True)
    if code != 0:
        slot.remove(part)
        raise StepError(f"git checkout-index failed: {detail[-300:]}")
    try:
        part.rename(tree)
    except OSError:
        # Another process wrote the same tree first: it holds the same files.
        slot.remove(part)
        if not tree.is_dir():
            raise
    return tree


def change_grade(ctx: Context, base: Path, snippet: Path, kind: Any, python: str, repro_timeout: float,
                 import_root: str) -> Dict[str, Any]:
    """The script gate of one finding of the change review. No model call.

    The repro of such a finding can start a command of the product, so it must give one result on two runs: the
    later steps compare its result with this one. `result_base` is what the same repro gives on the source before
    the change. A finding that says "regression" and has the same result there is not one."""
    row = repro_grade(ctx, snippet, python, repro_timeout, import_root)
    if row["grade"] == 0:
        return row
    # In the slot, as the run on the snapshot: a path in the result is the same path on the two trees.
    with slot.held(ctx.out, base) as here:
        before = run_snippet(here, snippet, ctx.home, python, timeout=repro_timeout, import_root=import_root,
                             also=[ctx.out / slot.SNAPSHOT / import_root])
    if before.get("ok"):
        row["result_base"] = before["result"]
        # A base run that did not reach the code (a call that did not fit, a failed import) shows nothing about
        # the old behavior, also when its result is the same text.
        # A caught class name of a missing name (`AttributeError`, as `repro_state` reads it) can come from a
        # function that the base does not have yet.
        missing = before["result"] in [q + n + q for n in MISSING for q in ("", "'", '"')]
        reached = not before.get("not_bound") and not before.get("not_imported") and not missing
        # A flag of the run on the new source that the base run does not have (a call that no longer fits) is a
        # change of behavior, also when the caught class name is the same text.
        new_flags = set(run_flags(row.get("run_result") or {})) - set(run_flags(before))
        if kind == "regression" and reached and not new_flags and row["result_base"] == row["result"]:
            return dict(row, grade=0, reason="the finding says regression, and the repro gives the same result on the source before the change")
    else:
        row["base_error"] = f"{before.get('error')}: {before.get('message')}"
    return row


def changed_definition(ctx: Context, base: Path, file: str, name: str,
                       renames: Optional[Dict[str, Optional[str]]] = None) -> Optional[int]:
    """The first line of the one definition with the name `name` in `file` that the change made or edited, else None.

    A finding of the change review names a function and no line. A property getter and its setter share one name,
    and the change review is about the definition that the change touched.

    `renames`: the old path of each changed file of `git diff -M` (None for an added file), as `cmd_change` gives
    it. A file that it does not list kept its path, and so did each file when there is no map."""
    old_file = (renames or {}).get(file, file)
    old = base / old_file if old_file else None
    fns, lines = [], []
    for path in (ctx.src / file, old):
        try:
            source = source_text(path) if path is not None else ""
        except OSError:
            source = ""
        fns.append(functions_of(source))
        lines.append(source.split("\n"))
    # Each new definition is compared with its own old version, paired by its lines as `cmd_targets` pairs them: a
    # text equal to another old definition does not make it unchanged. The hunks are those of a `-U0` diff.
    matcher = difflib.SequenceMatcher(None, lines[1], lines[0], autojunk=False)
    hunks = [(i1 if i1 == i2 else i1 + 1, i2 - i1, j2 - j1) for tag, i1, i2, j1, j2 in matcher.get_opcodes() if tag != "equal"]
    pairs = pair_definitions(fns[1], fns[0], hunks)

    def text(k: int, fn: Dict[str, Any]) -> str:
        return "\n".join(lines[k][fn["start"] - 1:fn["end"]])

    changed = [fn for j, fn in enumerate(fns[0]) if j not in pairs or text(0, fn) != text(1, pairs[j])]
    # As in `place_claim`: the exact name comes first, and a method with the name counts only when none has it.
    named = [fn for fn in changed if fn["function"] == name]
    if not any(fn["function"] == name for fn in fns[0]):
        named = [fn for fn in changed if fn["function"].endswith("." + name)]
    return named[0]["start"] if len(named) == 1 else None


def survey_done(r: Dict[str, Any]) -> bool:
    """True when a survey session of `change` wrote a valid promises.json: an empty list, or a list with a
    statement that `cmd_change` takes. A list of entries that it drops gave nothing to try."""
    items = read_json(Path(r["folder"]) / "promises.json") if r.get("folder") else None
    return isinstance(items, list) and (not items or any(
        isinstance(x, dict) and re.sub(r"\s+", " ", str(x.get("promise") or "")).strip() for x in items))


def cmd_change(ctx: Context, changed: str, model: Optional[str], repro_timeout: float, passes: int = 1,
               max_promises: int = briefs.PROMISES) -> Dict[str, Any]:
    """Review the change `A..B` as a whole. Each worker has the source before and after the change and the diff.

    The first session lists what the change says about the product (`promises.json`) and looks for a behavior
    that the change lost. Then one session for each statement tries to break it with a run. A finding with a
    repro that runs is a finding of grade 1, and `verify` judges it like a finding of `review`."""
    audit = ctx.audit()
    import_root = audit.get("import_root") or ""
    root = "project/" + (f"{import_root}/" if import_root else "")
    repo = Path(audit["repo"])
    a, b = range_refs(repo, changed)
    commits = [commit_of(repo, ref) or "" for ref in (a, b)]
    if commits[1] != audit["commit"]:
        raise UsageError(f"the audit is of {audit['commit'][:12]}, and {changed} ends at {commits[1][:12]}: "
                         "the change review needs a range that ends at the commit of the audit")
    python = ctx.python()
    adapter, template = ctx.check_adapter()
    mid = adapters.model_id(adapter, adapters.model_or_default(adapter, model, "sonnet", "--model"))
    payload = adapters.payload(adapter, shell=True, lean=ctx.lean, effort=ctx.effort, agent_cmd=template)
    key = adapter_key(adapter, template, ctx.effort)
    # The audited paths decide the diff, so an `init` with other paths must not get the sessions of the old ones.
    key.append(digest("paths", *audit["paths"]))
    ctx.keep_adapter()
    code, diff = git(repo, "diff", "--no-color", "--no-ext-diff", "-M", commits[0], commits[1], "--", *audit["paths"])
    if code != 0:
        raise StepError(f"git diff failed: {diff[-300:]}")
    stored = {"adapter": adapter, "model": mid, "changed": changed, "base": commits[0], "passes": passes,
              "max_promises": max_promises}
    if not diff.strip():
        # No worker for a range that changed nothing in the audited paths.
        write_json(ctx.out / "change.json", dict(stored, runs=[], promises=[], findings=[]))
        report = {"command": "change", "ok": True, "runs": 0, "worker_runs": 0, "reused": 0, "promises": 0, "findings": 0,
                  "grade_1": 0, "grade_0": [], "failed_runs": []}
        report.update(adapter_report(ctx, adapter))
        report.update(costs([]))
        return report
    base = commit_tree(ctx, repo, commits[0], audit["paths"], "base")
    # Only a package below the import root can be imported, and the extra paths at the root are not the product.
    tops = sorted({top_of(p, import_root) for p in audit["paths"] if (ctx.src / p / "__init__.py").is_file()
                   and (p.startswith(import_root + "/") if import_root else p not in EXTRA_PATHS)})
    # The brief gives the bound of a repro below the timeout of the script gate: the gate runs repros side by side.
    # The floor of 5 seconds is at most half of a short timeout, so the bound stays below the timeout.
    bound = max(min(5.0, repro_timeout / 2), float(repro_timeout // 2))
    texts = {"root": root, "top": tops[0] if tops else "the package",
             "seconds": int(bound) if bound.is_integer() else round(bound, 2)}

    def worker(rid: str, task: str, files: List[str], check: str, promise: Optional[Dict[str, Any]], extra: Dict[str, Any]) -> Tuple[Dict[str, Any], bool]:
        r = ctx.stored(rid)
        if r:
            return r, False
        folder = ctx.out / "runs" / rid
        prepare_folder(ctx, folder)
        copy_tree(base, folder / "base")
        # The diff from git keeps each byte that is not UTF-8 as a surrogate escape. Bytes, not text mode: on Windows
        # text mode writes each line feed of the diff as a carriage return and a line feed.
        (folder / "change.diff").write_bytes(diff.encode("utf-8", "surrogateescape"))
        if promise is not None:
            write_json(folder / "promise.json", promise)
        graph = agent_graph(f"hpf-{rid}", task, files, adapter, mid, payload, check=shell_python(check), python=python, timeout=3600)
        r = ctx.runner.run(graph, folder)
        r.update(kind="change", run=rid, folder=str(folder), target="change", adapter=adapter, model=mid, finished=now(), **extra)
        ctx.save(rid, r)
        return r, True

    def survey(p: int) -> Tuple[Dict[str, Any], bool]:
        task = briefs.CHANGE.format(limit=briefs.CHANGE_LIMIT, promises=briefs.PROMISES, **texts)
        return worker(digest("change", audit["commit"], commits[0], p, *key, mid), task,
                      ["promises.json", "findings.json", "finding_*.py"], briefs.CHANGE_CHECK, None, {"pass_n": p, "part": "survey"})

    results = pool_map(ctx, survey, list(range(1, passes + 1)))
    # The statements of the survey sessions, each text one time, in the order of the sessions.
    promises: List[Dict[str, Any]] = []
    for r, _ in results:
        items = read_json(Path(r["folder"]) / "promises.json")
        for x in items if isinstance(items, list) else []:
            # Cut the text before the compare: the stored text is the cut one.
            text = re.sub(r"\s+", " ", str(x.get("promise") or "")).strip()[:600] if isinstance(x, dict) else ""
            if text and text not in {q["promise"] for q in promises}:
                promises.append({"p": len(promises) + 1, "promise": text, "from": str(x.get("from") or "")[:200]})
    tried, left = promises[:max_promises], promises[max_promises:]

    def attempt(q: Dict[str, Any]) -> Tuple[Dict[str, Any], bool]:
        task = briefs.PROMISE.format(limit=briefs.PROMISE_LIMIT, promise=q["promise"], origin=q["from"] or "the change", **texts)
        return worker(digest("promise", audit["commit"], commits[0], *key, mid, q["promise"]), task,
                      ["findings.json", "finding_*.py"], briefs.PROMISE_CHECK, q, {"part": "promise", "promise": q["promise"]})

    results += pool_map(ctx, attempt, tried)
    records = [r for r, _ in results]
    by_text = {q["promise"]: q for q in promises}
    renames: List[Dict[str, Optional[str]]] = []
    renames_lock = threading.Lock()

    def old_paths() -> Dict[str, Optional[str]]:
        # The old path of each file of the diff, as git paired them with -M. Read one time, and only for a finding
        # that needs it.
        with renames_lock:
            if not renames:
                renames.append({f["new"]: f["old"] for f in changed_files(repo, commits[0], commits[1], audit["paths"])
                                if f["new"]})
            return renames[0]

    def gate(r: Dict[str, Any]) -> List[Dict[str, Any]]:
        folder = Path(r["folder"])
        items = read_json(folder / "findings.json")
        if not isinstance(items, list):
            r["note"] = "no valid findings.json"
            ctx.save(r["run"], r)
            return []
        if r.get("part") == "survey" and not survey_done(r):
            # With no statements, no session tried to break the change, so the run counts as failed.
            r["note"] = "no valid promises.json"
            ctx.save(r["run"], r)
        kind = "regression" if r.get("part") == "survey" else "promise"
        promise = by_text.get(r.get("promise")) or {}
        out = []
        used: set = set()
        for i, f in enumerate(items[:briefs.CHANGE_LIMIT if kind == "regression" else briefs.PROMISE_LIMIT]):
            if not isinstance(f, dict):
                continue
            n = f.get("n", i + 1)
            file = str(f.get("file") or "")
            # A worker can give the path as it sees it. A repository can have a real top folder `project/`.
            if file.startswith("project/") and not (ctx.src / file).is_file():
                file = file[len("project/"):]
            entry = {"file": file, "function": str(f.get("function") or ""), "line": None, "claim": str(f.get("claim")),
                     "source": CHANGE_SOURCE}
            claim, why = place_claim(ctx, audit, entry)
            line = None
            if claim is None and "functions have the name" in str(why) and not Path(file).is_absolute():
                # The map of git has plain paths, and a worker can give `./pkg/m.py`.
                line = changed_definition(ctx, base, posixpath.normpath(file.replace("\\", "/")), entry["function"],
                                          old_paths())
            if line is not None:
                # Several definitions have the name, and the change touched one of them.
                claim, why = place_claim(ctx, audit, dict(entry, line=line))
            row = {"id": finding_id(used, r["run"], n), "run": r["run"], "n": n, "model": r["model"], "source": CHANGE_SOURCE,
                   "kind": kind, "promise": promise.get("promise"), "promise_from": promise.get("from"),
                   "claim": str(f.get("claim"))[:600], "reached": str(f.get("reached") or "")[:400] or None,
                   "expected": str(f.get("expected"))[:300],
                   "confidence": f.get("confidence"), "repro": str(folder / f"finding_{n}.py")}
            if claim is None:
                # The ladder works on one function, so a finding that names none cannot go to a verifier.
                row.update(target=None, file=file, function=str(f.get("function")), grade=0,
                           reason=f"the finding names no function of the audit: {why}")
            else:
                t = claim["target"]
                row.update(target=t["id"], file=t["file"], function=t["function"])
                row.update(change_grade(ctx, base, folder / f"finding_{n}.py", kind, python, repro_timeout, import_root))
            out.append(row)
        return out

    findings: List[Dict[str, Any]] = []
    for rows in pool_map(ctx, gate, records):
        findings.extend(rows)
    for q in promises:
        q["tried"] = q in tried
        q["findings"] = sum(1 for f in findings if f["kind"] == "promise" and f["promise"] == q["promise"])
    write_json(ctx.out / "change.json", dict(stored, runs=[r["run"] for r in records], promises=promises, findings=findings))
    failed = [{"run": r["run"], "target": r["target"], "error": r.get("error") or r.get("note") or r.get("status")}
              for r in records if r.get("error") or r.get("note")]
    report = {"command": "change", "ok": not failed, "runs": len(records), "worker_runs": sum(1 for _, n in results if n),
              "reused": sum(1 for _, n in results if not n), "promises": len(promises),
              "promises_not_tried": [q["promise"] for q in left], "findings": len(findings),
              "grade_1": sum(1 for f in findings if f["grade"] == 1),
              "grade_0": [{"id": f["id"], "reason": f["reason"]} for f in findings if f["grade"] == 0],
              "failed_runs": failed}
    report.update(adapter_report(ctx, adapter))
    report.update(costs(records))
    return report


def all_findings(ctx: Context) -> Optional[List[Dict[str, Any]]]:
    """The findings of the audit folder: those of `review`, of `change` and of `import`. None when no such step ran."""
    files = [read_json(ctx.out / name) for name in ("review.json", "change.json", "imports.json")]
    if all(f is None for f in files):
        return None
    return [x for f in files for x in ((f or {}).get("findings") or [])]


# ---------------------------------------------------------------- verify

SINGLE_CLASS = {"real_unreachable": "real_unreachable", "intended": "by_design"}
# The source of a finding that the review step of hpflow made. A finding of `import` has the name of its tool.
REVIEW_SOURCE = "hpf review"


def verdict_class(verdicts: Dict[str, Optional[str]], need: int, staged: bool = False) -> str:
    vals = list(verdicts.values())
    if staged and vals and vals[0] not in (None, "real") and all(v is None for v in vals[1:]):
        # The first verifier did not say `real`, so the claim cannot be confirmed, and the others did not run.
        return SINGLE_CLASS.get(vals[0], "mixed")
    if len(vals) < need or any(v is None for v in vals):
        return "mixed"
    if all(v == "real" for v in vals):
        return "confirmed"
    if all(v in ("real", "real_unreachable") for v in vals):
        return "real_unreachable"
    if all(v == "intended" for v in vals):
        return "by_design"
    return "mixed"


def verifier_models(adapter: str, models: Optional[List[str]]) -> List[str]:
    """The model ids of the verifiers, or a usage error. `verify` and the check before an `audit` use this, so
    an audit with a bad `--models` stops before a reviewer runs."""
    mids = [adapters.model_id(adapter, m) for m in adapters.model_or_default(adapter, models, ["sonnet", "opus"], "--models")]
    if len(mids) < 2:
        raise UsageError("verify needs two models or more")
    if len(set(mids)) < len(mids):
        raise UsageError("give each verifier model once: the verdicts of one model are stored under its id")
    return mids


def claim_key(c: Dict[str, Any]) -> str:
    """A digest of what makes a claim: its texts and its repro file. Not its results: a repro can give another repr
    on each run (the order of a set, an address), and a stored verifier run must not run again for that."""
    try:
        repro = Path(c["repro"]).read_bytes()
    except OSError:
        repro = b""
    # A finding of grade 0 can have no `expected`, and `status` compares its key with the key of a verdict.
    return digest("claim", c["claim"], c.get("expected"), c.get("reached"), repro)


def repro_digest(path: Path) -> Optional[str]:
    """The sha256 of the bytes of a repro file, or None when it cannot be read."""
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError:
        return None


def repro_matches(findings: Optional[List[Dict[str, Any]]], b: Dict[str, Any], rp: Dict[str, Any]) -> bool:
    """True when the repro `rp` of the confirmed bug `b` is still the file that the verifiers read.

    `review --redo` can write another repro to the path of a finding, also with no finding listed for it. `verify`
    stores the digest of each repro. An entry of an older `verify` has none: its repro must still fit a claim key of
    the bug, as `claim_key` holds the repro. With no claim keys, or no finding with the id, the older rule holds and
    the repro counts."""
    if rp.get("repro_digest") is not None:
        return repro_digest(Path(rp["path"])) == rp["repro_digest"]
    keys = b.get("claim_keys")
    now_ = [f for f in findings or [] if f.get("id") == rp.get("finding")]
    if keys is None or not now_:
        return True
    return any(claim_key(f) in keys for f in now_)


def given_verdicts(r: Dict[str, Any]) -> Dict[int, Dict[str, Any]]:
    """The entry of each claim number in the verdicts of a record. The last entry for a number wins. An entry whose
    `k` is not a whole number names no claim. `true` is not a number, and `1.0` is claim 1 (VERIFY_CHECK takes it)."""
    def number(k: Any) -> Optional[int]:
        if isinstance(k, bool) or not isinstance(k, (int, float)):
            return None
        return int(k) if isinstance(k, int) or k.is_integer() else None
    return {number(v.get("k")): v for v in r.get("verdicts") or []
            if isinstance(v, dict) and number(v.get("k")) is not None}


def unjudged(r: Dict[str, Any], claims: List[Dict[str, Any]]) -> bool:
    """True when a verify record has no valid verdict for one claim or more of its group."""
    given = given_verdicts(r)
    return r.get("verdicts") is None or any((given.get(c["k"]) or {}).get("verdict") not in briefs.VERDICTS for c in claims)


def cmd_verify(ctx: Context, models: Optional[List[str]], group: str = "function", staged: bool = True) -> Dict[str, Any]:
    audit = ctx.audit()
    findings = all_findings(ctx)
    if findings is None:
        raise UsageError("no review.json, no change.json and no imports.json: run `review`, `change` or `import` first")
    python = ctx.python()
    adapter, template = ctx.check_adapter()
    mids = verifier_models(adapter, models)
    payload = adapters.payload(adapter, shell=True, lean=ctx.lean, effort=ctx.effort, agent_cmd=template)
    key = adapter_key(adapter, template, ctx.effort)
    ctx.keep_adapter()
    groups: Dict[str, Dict[str, Any]] = {}
    def order(f: Dict[str, Any]) -> Tuple[Any, ...]:
        # A reviewer can write `n` as a number in one finding and as a text in another, and Python does not
        # compare the two. The numbers keep their order and come first.
        n = f["n"]
        number = isinstance(n, (int, float)) and not isinstance(n, bool)
        return (f["file"], f["target"], f["run"], not number, n if number else str(n))

    for f in sorted((f for f in findings if f["grade"] >= 1), key=order):
        gkey = f["target"] if group == "function" else digest("file", f["file"])
        g = groups.setdefault(gkey, {"key": gkey, "target": f["target"], "file": f["file"], "function": f["function"], "claims": []})
        g["claims"].append(dict(f, k=len(g["claims"]) + 1))

    def one(job: Tuple[Dict[str, Any], str]) -> Tuple[Dict[str, Any], bool]:
        g, m = job
        # `review --redo` can give a new claim under an old finding id, so the content of each claim is in the id.
        ids = [x for c in g["claims"] for x in (c["id"], claim_key(c))]
        rid = (digest("verify", audit["commit"], g["target"], *key, m, *ids) if group == "function"
               else digest("verify", audit["commit"], "file", g["key"], *key, m, *ids))
        r = ctx.stored(rid)
        if r and not unjudged(r, g["claims"]):
            return r, False
        folder = ctx.out / "runs" / rid
        prepare_folder(ctx, folder)
        (folder / ".gitignore").write_text(".lake/\n__pycache__/\n*.pyc\n", encoding="utf-8")
        claims = []
        language = lang.of(g["file"]) or lang.named(None)
        for c in g["claims"]:
            shutil.copy(c["repro"], folder / f"claim_{c['k']}{Path(c['repro']).suffix or '.py'}")
            claim = {"k": c["k"], "function": c["function"], "claim": c["claim"], "expected_by_the_review": c["expected"],
                     "result_now": c["result"]}
            if c.get("source") == CHANGE_SOURCE:
                claim["from_the_change_review"] = True
                if "result_base" in c:
                    claim["result_before_the_change"] = c["result_base"]
                if c.get("reached"):
                    claim["reached_as_the_review_says"] = c["reached"]
            claims.append(claim)
        write_json(folder / "claims.json", claims)
        head = (briefs.VERIFY_ONE_HEAD.format(n=len(claims), function=g["function"], file=g["file"]) if group == "function"
                else briefs.VERIFY_FILE_HEAD.format(n=len(claims), file=g["file"]))
        if any(c.get("source") == CHANGE_SOURCE for c in g["claims"]):
            head += briefs.VERIFY_CHANGE_NOTE
        task = language.brief(briefs.VERIFY).format(repo=Path(audit["repo"]).name, head=head,
                                                                    imp=audit.get("import_root") or ".")
        graph = agent_graph(f"hpf-{rid}", task, ["verdicts.json"], adapter, m, payload, check=shell_python(briefs.VERIFY_CHECK),
                            timeout=3000, python=python)
        r = ctx.runner.run(graph, folder)
        v = read_json(folder / "verdicts.json")
        r.update(kind="verify", run=rid, folder=str(folder), target=g["target"], group=g["key"], adapter=adapter, model=m,
                 verdicts=v if isinstance(v, list) else None, finished=now())
        ctx.save(rid, r)
        return r, True

    if staged:
        # A claim is confirmed only when each verifier says `real`. So the later verifiers run only for a
        # group in which the first verifier said `real` for one claim or more.
        results = pool_map(ctx, one, [(g, mids[0]) for g in groups.values()])
        # The verdicts as the result reads them (`given_verdicts`), and only for the claims of the group: a stray
        # entry, a `k` of `true` or a claim of another group does not start the later verifiers.
        by_key = {g["key"]: g for g in groups.values()}
        first_real = {r["group"] for r, _ in results if r.get("group") in by_key
                      and any((given_verdicts(r).get(c["k"]) or {}).get("verdict") == "real"
                              for c in by_key[r["group"]]["claims"])}
        results += pool_map(ctx, one, [(g, m) for g in groups.values() if g["key"] in first_real for m in mids[1:]])
    else:
        results = pool_map(ctx, one, [(g, m) for g in groups.values() for m in mids])
    records = [r for r, _ in results]
    claims_out: List[Dict[str, Any]] = []
    bugs: List[Dict[str, Any]] = []
    for g in groups.values():
        mine = {r["model"]: given_verdicts(r) for r in records if (r.get("group") or r["target"]) == g["key"]}
        first = mine.get(mids[0], {})
        root: Dict[int, int] = {}
        for c in g["claims"]:
            d = (first.get(c["k"]) or {}).get("duplicate_of")
            # JSON `true` is no claim number, although Python reads it as 1.
            number = isinstance(d, int) and not isinstance(d, bool)
            root[c["k"]] = root.get(d, d) if number and d < c["k"] and d in root else c["k"]
        rows = []
        for c in g["claims"]:
            details = {m: mine.get(m, {}).get(c["k"]) for m in mids}
            # A verdict that is not a text (a list, an object) is no verdict: the claim is mixed and the run failed.
            verdicts = {m: (v or {}).get("verdict") if isinstance((v or {}).get("verdict"), str) else None
                        for m, v in details.items()}
            # The shortcut of a staged run is only for a group in which the later verifiers did not run. When they
            # ran and left a claim out, that claim is mixed: its verification is not complete.
            cls = verdict_class(verdicts, len(mids), staged and not any(m in mine for m in mids[1:]))
            row = {"id": c["id"], "k": c["k"], "target": c["target"], "file": c["file"], "function": c["function"],
                   "claim": c["claim"], "source": c.get("source") or REVIEW_SOURCE, "result_now": c["result"],
                   "result_flags": run_flags(c.get("run_result") or {}),
                   "repro": c["repro"], "claim_key": claim_key(c), "verdicts": verdicts,
                   "class": cls, "grade": 2 if cls == "confirmed" else 1, "duplicate_of": root[c["k"]] if root[c["k"]] != c["k"] else None,
                   "details": details}
            rows.append(row)
        claims_out.extend(rows)
        clusters: Dict[int, List[Dict[str, Any]]] = {}
        for row in rows:
            if row["grade"] == 2:
                clusters.setdefault(root[row["k"]], []).append(row)
        for key, members in clusters.items():
            lead = next((x for x in rows if x["k"] == key and x["grade"] == 2), members[0])
            info = lead["details"].get(mids[0]) or {}
            bugs.append({"id": digest("bug", lead["target"], *[x["id"] for x in members]), "target": lead["target"],
                         "file": lead["file"], "function": lead["function"], "claim": lead["claim"],
                         "sources": sorted({x["source"] for x in members}),
                         "claims": [x["k"] for x in members], "claim_keys": [x["claim_key"] for x in members],
                         "result_now": lead["result_now"],
                         "what_goes_wrong": info.get("what_goes_wrong"), "caller": info.get("caller"),
                         "severity": info.get("severity"), "fix_idea": info.get("fix_idea"),
                         "repros": [{"finding": x["id"], "k": x["k"], "path": x["repro"], "result_now": x["result_now"],
                                     "result_flags": x["result_flags"], "repro_digest": repro_digest(Path(x["repro"]))}
                                    for x in members]})
    write_json(ctx.out / "verify.json", {"adapter": adapter, "models": mids, "group": group, "staged": staged,
                                         "runs": [r["run"] for r in records],
                                         "claims": claims_out})
    write_json(ctx.out / "confirmed.json", bugs)
    # A file name from git can hold a surrogate escape of a byte that is not UTF-8.
    (ctx.out / "REPORT.md").write_text(report_md(audit, mids, claims_out, bugs, not_reviewed(ctx)), encoding="utf-8",
                                       errors="surrogateescape")
    failed = [{"run": r["run"], "model": r["model"], "error": r.get("error") or ("no verdicts.json" if r.get("verdicts") is None
                                                                                else "no valid verdict for each claim")}
              for r in records if r.get("error") or unjudged(r, groups[r.get("group") or r["target"]]["claims"])]
    by_class: Dict[str, int] = {}
    for c in claims_out:
        by_class[c["class"]] = by_class.get(c["class"], 0) + 1
    report = {"command": "verify", "ok": not failed, "group": group, "staged": staged, "groups": len(groups), "claims": len(claims_out),
              "worker_runs": sum(1 for _, n in results if n), "reused": sum(1 for _, n in results if not n),
              "classes": by_class, "confirmed_bugs": len(bugs), "failed_runs": failed,
              "report": str(ctx.out / "REPORT.md")}
    report.update(adapter_report(ctx, adapter))
    report.update(costs(records))
    return report


def cell(x: Any) -> str:
    """The text of one cell of a Markdown table, on one line.

    Each run of space characters (a line feed, a carriage return, a tab and the others) becomes one space. The
    cut to 300 characters comes before the escapes, so it cannot cut an escape in two. Outside a code span, a
    backslash is doubled before a bar gets its escape, so a backslash of the text cannot take the escape of the
    bar."""
    text = re.sub(r"\s+", " ", str("" if x is None else x))[:300]
    out: List[str] = []
    i = 0
    while i < len(text):
        # A code span of the text (a reviewer writes `'\n'`) keeps each backslash: Markdown does not process an
        # escape there. Its bars get the escape of the table. A run of backticks with no closing run of the same
        # length is plain text, as in Markdown.
        m = re.compile(r"`+").search(text, i)
        if m is None:
            out.append(text[i:].replace("\\", "\\\\").replace("|", "\\|"))
            break
        out.append(text[i:m.start()].replace("\\", "\\\\").replace("|", "\\|"))
        close = re.compile(f"(?<!`){m.group()}(?!`)").search(text, m.end())
        if close is None:
            out.append(m.group())
            i = m.end()
            continue
        out.append(m.group() + text[m.end():close.start()].replace("|", "\\|") + close.group())
        i = close.end()
    return "".join(out)


def code_cell(x: Any) -> str:
    """A code span with the text of `x`, for one cell of a Markdown table.

    Markdown does not process a backslash escape in a code span, so a backslash stays as it is. Only a bar gets
    its escape: the table reads `\\|` as a bar of the cell, also in a code span. The fence is one backtick longer
    than the longest run of backticks in the text. Markdown removes one space at each end of a code span when the
    two ends have one, so a space goes at each end when the text has a backtick or a space at its two ends.
    A table row is one line, so each other space character (a line feed, a tab) becomes one space. A run of
    spaces stays as it is."""
    text = re.sub(r"[^\S ]", " ", str("" if x is None else x))[:300]
    if not text.strip():
        return ""
    fence = "`" * (max((len(r) for r in re.findall(r"`+", text)), default=0) + 1)
    pad = " " if "`" in (text[0], text[-1]) or (text[0] == " " and text[-1] == " ") else ""
    return f"{fence}{pad}{text.replace('|', chr(92) + '|')}{pad}{fence}"


def report_md(audit: Dict[str, Any], models: List[str], claims: List[Dict[str, Any]], bugs: List[Dict[str, Any]],
              unreviewed: Optional[List[Dict[str, Any]]] = None) -> str:
    lines = [f"# hpflow audit of {Path(audit['repo']).name} at {audit['commit'][:12]}", "",
             f"Verifiers: {', '.join(models)}. A claim is confirmed (grade 2) when each verifier says `real`.",
             "When the first verifier does not say `real` for a claim of a group, the other verifiers can be absent for that group.",
             "Grade 2 is the agreement of the verifier agents, not a proof. The owner of the code decides what is a bug.", "",
             f"Confirmed bugs after duplicates fold: {len(bugs)}.", ""]
    titles = [("confirmed", "Confirmed"), ("real_unreachable", "Real but not reachable"), ("by_design", "By design"),
              ("mixed", "Mixed")]
    for cls, title in titles:
        rows = [c for c in claims if c["class"] == cls]
        lines += [f"## {title} ({len(rows)})", ""]
        if not rows:
            lines += ["None.", ""]
            continue
        lines += ["| Function | Found by | Claim | Same as | Verdicts | Result now | What goes wrong | Caller |",
                  "| --- | --- | --- | --- | --- | --- | --- | --- |"]
        for c in rows:
            info = c["details"].get(models[0]) or {}
            verdicts = ", ".join(f"{m}: {v}" for m, v in c["verdicts"].items())
            where = code_cell(f"{c['file']}:{c['function']}")
            lines.append(f"| {where} k={c['k']} | {cell(c.get('source') or REVIEW_SOURCE)} | {cell(c['claim'])} | "
                         f"{cell(c['duplicate_of'])} | {cell(verdicts)} | {code_cell(c['result_now'])} | "
                         f"{cell(info.get('what_goes_wrong'))} | {cell(info.get('caller'))} |")
        lines.append("")
    # The code that no reviewer read: a reader of "0 confirmed" must see it.
    unreviewed = unreviewed or []
    lines += [f"## Not reviewed ({len(unreviewed)})", ""]
    if unreviewed:
        lines += ["`hpf gate` fails while this list is not empty, unless the owner waives a row "
                  "(`hpf waive --skipped FILE[:NAME]`) or gives `--allow-partial`.", "",
                  "| File | Function | Reason |", "| --- | --- | --- |"]
        lines += [f"| {code_cell(x.get('file'))} | {code_cell(x['function']) if x.get('function') else '(the file)'} | {cell(x.get('reason'))} |"
                  for x in unreviewed]
    else:
        lines.append("None.")
    lines.append("")
    return "\n".join(lines)


# ---------------------------------------------------------------- fix

# The longest plain slug. The test file adds `test_hpfix_` and `_<n>.py`, the branch a part of a digest.
SLUG_MAX = 100


def slug_of(file: str, unique: bool = False) -> str:
    """The name of the worktree, branch and test file of a file. With `unique`, a part of the digest of the path
    keeps apart the files whose plain slugs are the same (pkg/a_b.py and pkg/a/b.py give pkg-a-b)."""
    stem = file[:-3] if file.endswith(".py") else file
    slug = re.sub(r"[^a-z0-9]+", "-", stem.lower()).strip("-")
    # A path that is not a module path (pkg/a-b.py) cannot be imported, and its slug would take the name of one.
    # A path with no letter and no digit (_.py) has no plain slug. A slug is a folder name, so it is never empty.
    # A slug is a part of a file name, which has a limit (255 bytes on most file systems): a long one is cut and
    # gets a part of the digest, as two long paths can begin with the same text.
    if unique or not slug or len(slug) > SLUG_MAX or not re.fullmatch(r"[A-Za-z0-9_]+(/[A-Za-z0-9_]+)*\.py", file):
        return f"{slug[:SLUG_MAX].rstrip('-') or 'file'}-{digest('slug', file)[-8:]}"
    return slug


def bug_text(bugs: List[Dict[str, Any]]) -> str:
    rows = []
    for b in bugs:
        # Each repro file `<id>_claim_<k>.py` has its own result now: the claims of one bug can give other results.
        results = "".join(f"  Result now of claim {rp['k']}: {rp['result_now']}\n" for rp in b.get("repros") or [])
        if not results:
            results = f"  Result now: {b['result_now']}\n"
        rows.append(f"- Bug `{b['id']}` in `{b['function']}` (claims {', '.join(str(k) for k in b['claims'])}).\n"
                    f"  What goes wrong: {b['what_goes_wrong']}\n  The review said: {b['claim']}\n"
                    f"{results}  A caller that reaches it: {b['caller']}\n"
                    f"  Fix idea of a reviewer (not binding): {b['fix_idea']}")
    return "\n".join(rows)


def check_script(info: Path, module: str = "hpflow.fixcheck", args: Optional[List[str]] = None) -> str:
    """The text of `check.py` in the info folder of a fix: it runs `hpflow.fixcheck` on that folder. With `module`
    and `args`, a script that runs that module with those arguments and the arguments of the command line
    (`cargo_test.py`, the Rust test command of a fix).

    A file, not a `PYTHONPATH=... python -m` line: the worker and the judge can then run the check with one plain
    command that their allow list has, and the same command works in cmd.exe."""
    argv = f"[{module!r}, {str(info)!r}]" if args is None else f"[{module!r}, *{args!r}, *sys.argv[1:]]"
    return ("import runpy\nimport sys\n\n"
            f"sys.path.insert(0, {str(TOOL_DIR)!r})\n"
            f"sys.argv = {argv}\n"
            f"runpy.run_module({module!r}, run_name='__main__')\n")


def fixcheck_command(info: Path) -> str:
    """The shell command of the script check of a fix. The Python of hpflow runs it, because the check is code of
    hpflow. The check then runs the repros and the tests with the Python of the project (`python` of spec.json)."""
    utf8 = " -X utf8" if WINDOWS else ""
    return f"{shell_quote(sys.executable)}{utf8} {shell_quote(str(info / 'check.py'))}"


def fix_key(adapter: str, model: str, judge_model: str, rules: str) -> List[str]:
    """The part of a fix id for the models and the rules. The defaults add nothing, so the ids of hpflow 0.4 stay
    valid: its fix workers ran on Opus with a Sonnet judge and the default rules."""
    default = (adapter == adapters.DEFAULT_ADAPTER and model == adapters.CLAUDE_MODELS["opus"]
               and judge_model == adapters.CLAUDE_MODELS["sonnet"] and rules == briefs.DEFAULT_RULES)
    return [] if default else [model, judge_model, digest("rules", rules)]


def fix_scope(ctx: Context, audit: Dict[str, Any], file: Optional[str] = None,
              tests: Sequence[str] = (), tests_dir: str = "tests", tree: Optional[Path] = None) -> List[str]:
    """The paths that a fix worker can change: the audit paths and the tests. With `file`, also the test folders
    (`tests`, `test`, `testing`) in each folder above it, as the fix check runs the tests there
    (`fixcheck.related_tests`) and the brief tells the worker to correct a test that asserts the wrong behavior.
    `tests`: the paths of the tests that the fix check runs for `file`, also one beside it (`pkg/test_mod.py`)."""
    files = [f"{p}/**" if (ctx.src / p).is_dir() else p for p in review_paths(audit)]
    extra = ["tests/**", f"{tests_dir}/**"]
    for d in Path(file).parents if file else ():
        # The spelling on disk of the worktree: on a file system that ignores case, `pkg/tests` finds `pkg/Tests`,
        # and git gives `pkg/Tests/...`.
        extra += [(disk_spelling(tree, Path(d) / name) if tree else Path(d) / name).as_posix() + "/**"
                  for name in ("tests", "test", "testing")]
    extra += list(tests)
    for entry in extra:
        if entry not in files:
            files.append(entry)
    return files


def fix_graph(ctx: Context, audit: Dict[str, Any], g: Dict[str, Any], base: str, info: Path, adapter: str,
              template: Optional[str], model: str, judge_model: str, rules: str) -> Dict[str, Any]:
    py = audit["python"]
    check = fixcheck_command(info)
    language = lang.of(g["file"]) or lang.named(None)
    # spec.json of the info folder holds the fields of the language (`Language.fix_spec`).
    fields = language.fix_brief_fields(read_json(info / "spec.json") or {}, audit, g["file"], g["test_file"])
    test_run = fields["test_run"]
    fmt = dict(repo=Path(audit["repo"]).name, base=base, n=len(g["bugs"]), file=g["file"], bugs=bug_text(g["bugs"]),
               info=info, test_file=g["test_file"], rules=rules, check=check, **fields)
    # The check command is in the list, so the worker and the judge can run it as the brief says.
    # The brief writes the Python quoted, and the test command as the user gave it (`test_run`, which can start
    # with an environment variable), so those forms are in the list too.
    commands = tuple(dict.fromkeys((*adapters.FIX_COMMANDS, py, shell_quote(py), test_run, check)))
    # The check runs the repros in the slot of the audit folder (see `slot.held`) with the home of the audit, so a
    # worker in a sandbox that runs it must write there. `cmd_fix` made the folders, and a sandbox lets a worker
    # write in them.
    payload = adapters.payload(adapter, shell=True, lean=ctx.lean, commands=commands, effort=ctx.effort, agent_cmd=template,
                               writable=(ctx.out / slot.SLOT, ctx.out / slot.STATE, ctx.home))
    judge_payload = adapters.payload(adapter, judge=True, shell=True, lean=ctx.lean, commands=commands, effort=ctx.effort,
                                     agent_cmd=template)
    files = fix_scope(ctx, audit, g["file"], g.get("tests") or (), g.get("tests_dir") or "tests", g.get("tree"))
    # The bugs are a part of the id: two runs for one file with other bugs (`--only`) must not share a graph file.
    fid = digest("fixflow", g["slug"], base, *adapter_key(adapter, template, ctx.effort),
                 *fix_key(adapter, model, judge_model, rules), *sorted(b["id"] for b in g["bugs"]))
    return {"id": f"hpf-{fid}", "entry": "build",
            "defaults": {"adapter": adapter, "model": model, "timeout_seconds": 5400, "finish": "criteria", "python": py},
            "nodes": [
                {"id": "build", "kind": "agent", "role": "code", "files": files,
                 "task": language.brief(briefs.BUILD).format(**fmt),
                 "payload": payload},
                {"id": "check", "kind": "shell", "command": check, "timeoutMs": 2700000},
                {"id": "review", "kind": "judge", "model": judge_model,
                 "task": language.brief(briefs.JUDGE).format(**fmt),
                 "payload": judge_payload},
                {"id": "done", "kind": "end", "status": "pass"},
                {"id": "failed", "kind": "end", "status": "fail"}],
            "edges": [{"from": "build", "to": "check", "when": "ok"},
                      {"from": "check", "to": "review", "when": "ok"},
                      {"from": "check", "to": "build", "when": "fail", "max": 2},
                      {"from": "review", "to": "done", "when": "PASS"},
                      {"from": "review", "to": "build", "when": "FAIL", "max": 2},
                      {"from": "review", "to": "build", "when": "PARTIAL", "max": 1},
                      {"from": "review", "to": "done", "when": "PARTIAL"},
                      {"from": "check", "to": "failed"}, {"from": "build", "to": "failed"},
                      {"from": "review", "to": "failed"}]}


def fix_owners(out: Path) -> Dict[str, Optional[str]]:
    """The run that last built each fix worktree, by the path of the worktree. None while a run rebuilds it: a run
    writes None before it removes the worktree and its id after it saves its record. So after an interrupted run
    no record owns the worktree, also an older record of the same run id. hpflow 0.7.0 wrote no such file."""
    owners = read_json(out / "fixtrees.json")
    owners = owners if isinstance(owners, dict) else {}
    # A worktree with no entry (an audit folder of 0.7.0): the fix record of it that finished last built it. fix.json
    # can list a run that did not build the worktree (a reused record, or a run refused for the commits of its
    # branch), so a listed run wins only a tie.
    listed = set((read_json(out / "fix.json") or {}).get("runs") or [])
    latest: Dict[str, Tuple[str, bool, Optional[str]]] = {}
    for path in sorted((out / "records").glob("*.json")):
        r = read_json(path)
        # Only a fix record has a list of bugs.
        if not isinstance(r, dict) or not isinstance(r.get("bugs"), list) or not r.get("tree"):
            continue
        tree = str(r["tree"])
        if tree in owners:
            continue
        rank = (str(r.get("finished") or ""), r.get("run") in listed, r.get("run"))
        if tree not in latest or rank[:2] >= latest[tree][:2]:
            latest[tree] = rank
    return dict({tree: rank[2] for tree, rank in latest.items()}, **owners)


def set_owner(ctx: Context, tree: Path, rid: Optional[str]) -> None:
    with ctx.lock:
        owners = fix_owners(ctx.out)
        owners[str(tree)] = rid
        write_json(ctx.out / "fixtrees.json", owners)


def owns_tree(r: Dict[str, Any], owners: Dict[str, str]) -> bool:
    """False when the worktree of a fix record is gone or a later run rebuilt it. A record with no worktree stays."""
    tree = r.get("tree")
    return not tree or (Path(tree).is_dir() and owners.get(str(tree), r.get("run")) == r.get("run"))


def kept_fix(r: Dict[str, Any], slugs: set) -> bool:
    """True when an earlier fix run stays in fix.json: this call did not rebuild its worktree, and the worktree exists."""
    return r.get("slug") not in slugs and (not r.get("tree") or Path(r["tree"]).is_dir())


def waiver_of(waivers: Dict[str, Any], b: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """The waiver of the owner for the bug `b` and its claims, or None. A waiver of a bug with other claims is not a
    decision about this one. A waiver of 0.7.0 has no keys, and counts for its id.

    The order of the keys is not a part of the claims. The id of a bug comes from finding numbers, and `review
    --redo` can give the same claims other numbers and so another id: a waiver of the same claims under another id
    counts too. Two bugs of an older review.json can share one id, and the waiver of that id holds the keys of each."""
    keys = sorted(b.get("claim_keys") or [])

    def covers(w: Any) -> bool:
        if not isinstance(w, dict):
            return False
        sets = w.get("claim_key_sets") or ([w["claim_keys"]] if w.get("claim_keys") is not None else [])
        return any(sorted(k) == keys for k in sets)
    waiver = waivers.get(b["id"])
    if isinstance(waiver, dict) and (waiver.get("claim_keys") is None or covers(waiver)):
        return waiver
    if keys:
        return next((w for w in waivers.values() if covers(w)), None)
    return None


def waived(waivers: Dict[str, Any], b: Dict[str, Any]) -> bool:
    return waiver_of(waivers, b) is not None


def numbered_test_file(name: str, n: int) -> str:
    """The test file `name` with the number `n`: before `.test.` of a name such as `a.ts.hpfix.test.tsx`
    (`a.ts.hpfix_2.test.tsx`, still a test file name) and of `_tests.blood`, else before the suffix (`test_m_hpfix_2.py`)."""
    p = PurePosixPath(name)
    if p.name.endswith("_tests.blood"):
        return str(p.with_name(f"{p.name[:-len('_tests.blood')]}_{n}_tests.blood"))
    if ".test." in p.name:
        i = p.name.rindex(".test.")
        return str(p.with_name(f"{p.name[:i]}_{n}{p.name[i:]}"))
    return str(p.with_name(f"{p.stem}_{n}{p.suffix}"))


def ledger_rows(audit: Dict[str, Any], r: Dict[str, Any], bugs: List[Dict[str, Any]], tree: Path) -> List[Dict[str, Any]]:
    """The ledger rows of an accepted fix: one for each fixed bug, with the hash of the fixed function, the test
    command, the red evidence and the counts of the mutation check. The time is the end of the fix run, so a second
    call with the same record gives the same rows."""
    report = (r.get("check") or {}).get("mutation") or {}
    red = report.get("red") or {}
    kills = {(k.get("function"), k.get("nth") or 1): k for k in report.get("functions") or []}
    command = (lang.of(r["file"]) or lang.named(None)).ledger_command(audit, r["file"], r["test_file"], tree)
    # As the ledger reads the file later (`ledger.tree_reader`), so that the hash of a new row holds.
    text = ledger.tree_reader(tree)(r["file"])
    if text is None:
        return []
    root = tree if lang.reads_tree(r["file"]) else Path(audit["repo"])
    rows = []
    for b in bugs:
        spec = f"{b['file']}:{b['function']}"
        nth = target_nth(b)
        k = kills.get((spec, nth)) or {}
        first = k.get("first_kill") or {}
        rows.append({
            "id": f"{audit['commit'][:12]}-{b['id']}", "bug": b["id"], "function": spec,
            "nth": nth, "source_hash": source_hash(lang.function_source(r["file"], text, b["function"], nth, root)),
            "test_file": r["test_file"], "test_command": command,
            "red": {"command": command, "exit_code": red.get("exit_code"), "output_digest": red.get("output_digest"),
                    "on": f"the code of {r['base'][:12]} before the fix"},
            "mutation": {key: k.get(key) for key in ("seed", "limit", "sites", "mutants", "killed", "survived", "invalid",
                                                     "timeouts", "score", "score_without_timeouts", "survivors")},
            "first_killed_mutant": {"mutant": first.get("mutant"), "command": command, "exit_code": first.get("exit_code"),
                                    "output_digest": first.get("output_digest")} if first else None,
            "status": "holds", "checked_at": r.get("finished"), "commit": r["base"],
            "note": "the fix is not committed by hpflow: `commit` is its base"})
    return rows


def mutation_numbers(check: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """The numbers of the red run and of the mutation check for the report of `fix`."""
    report = check.get("mutation")
    if not report:
        return None
    red = report.get("red") or {}
    return {"red_exit_code": red.get("exit_code"),
            "functions": [{key: k.get(key) for key in ("function", "seed", "mutants", "killed", "survived", "invalid",
                                                       "timeouts", "score", "score_without_timeouts", "survivors")}
                          for k in report.get("functions") or []]}


def cmd_fix(ctx: Context, base: Optional[str], only: Optional[List[str]], model: Optional[str], judge_model: Optional[str],
            rules: Optional[str], mutants: int = mutation.DEFAULT_LIMIT, seed: int = mutation.DEFAULT_SEED,
            mutant_timeout: float = mutation.DEFAULT_TIMEOUT) -> Dict[str, Any]:
    """Fix the confirmed bugs. `mutants`: the most mutants of each fixed function for the mutation check of the
    regression test (0: no red run and no mutation check)."""
    audit = ctx.audit()
    python = ctx.python()
    adapter, template = ctx.check_adapter()
    model = adapters.model_id(adapter, adapters.model_or_default(adapter, model, "opus", "--model"))
    judge_model = adapters.model_id(adapter, adapters.model_or_default(adapter, judge_model, "sonnet", "--judge-model"))
    rules_text = rules or briefs.DEFAULT_RULES
    repo = Path(audit["repo"])
    bugs = read_json(ctx.out / "confirmed.json")
    if bugs is None:
        raise UsageError("no confirmed.json: run `verify` first")
    # From each confirmed bug, not only those of --only: two files with one plain slug fixed in two calls must
    # not share a worktree.
    plain: Dict[str, set] = {}
    for b in bugs:
        plain.setdefault(slug_of(b["file"]), set()).add(b["file"])
    if only:
        unknown = [b for b in only if b not in {x["id"] for x in bugs}]
        if unknown:
            raise UsageError(f"no confirmed bug with the id {', '.join(unknown)}")
        bugs = [b for b in bugs if b["id"] in only]
    base_ref = base or audit["commit"]
    base_commit = commit_of(repo, base_ref)
    if base_commit is None:
        raise UsageError(f"the base {base_ref} is not a commit of {repo}")
    ctx.keep_adapter()
    # The slot, the folder of its lock and the home of the repros must be there before a worker runs the check: a
    # sandbox can let a worker write in a folder but not make it.
    slot.prepare(ctx.out)
    ctx.home.mkdir(parents=True, exist_ok=True)
    groups: Dict[str, Dict[str, Any]] = {}
    # The new test file goes into the tests folder of the audit paths (for example `tool/tests`), else `tests`.
    tests_dir = next((p for p in audit["paths"] if Path(p).name == "tests"), None)
    if tests_dir is None:
        # The spelling of the commit: a folder `Tests` on a file system that ignores case is that folder, and git and
        # the write scope give its paths as `Tests/...`.
        code, top = git(repo, "ls-tree", "--name-only", "-z", base_commit)
        names = [n for n in top.split("\0") if n.lower() == "tests"] if code == 0 else []
        tests_dir = "tests" if "tests" in names or len(names) != 1 else names[0]

    def test_file_of(file: str) -> str:
        return (lang.of(file) or lang.named(None)).test_file(file, tests_dir, slug_of(file, unique=len(plain[slug_of(file)]) > 1))

    for b in bugs:
        g = groups.setdefault(b["file"], {"slug": slug_of(b["file"], unique=len(plain[slug_of(b["file"])]) > 1),
                                          "file": b["file"], "test_file": test_file_of(b["file"]), "bugs": []})
        g["bugs"].append(b)
    # The plain name of each file with a confirmed bug, also of one that `--only` leaves out: a name with a number
    # can be the plain name of another file (pkg/mod.py with the number 2, and pkg/mod_2.py).
    taken = {test_file_of(f) for files in plain.values() for f in files}
    for g in groups.values():
        # A committed earlier fix of the file holds the plain name: the new tests must go into a new file.
        name, n = g["test_file"], 2
        while git(repo, "cat-file", "-e", f"{base_commit}:{name}")[0] == 0 or (name != g["test_file"] and name in taken):
            name, n = numbered_test_file(g["test_file"], n), n + 1
        taken.add(name)
        g["test_file"] = name
    findings = all_findings(ctx)

    waivers = read_json(ctx.out / "waivers.json", {}) or {}

    def run_id(g: Dict[str, Any]) -> str:
        # The models and the rules change the fix, so a run with others does not reuse the stored one.
        # The mutation check is a part of the result (red run, mutants, ledger rows), so its options are too.
        return digest("fix", audit["commit"], base_commit, g["slug"], *adapter_key(adapter, template, ctx.effort),
                      *sorted(b["id"] for b in g["bugs"]), *fix_key(adapter, model, judge_model, rules_text),
                      "mutation", str(mutants), str(seed), str(mutant_timeout))

    def one(g: Dict[str, Any]) -> Tuple[Dict[str, Any], Optional[bool]]:
        tree = ctx.out / "fix" / g["slug"]
        # A waived bug needs no fix (the fix brief sends a bug that is by design to `hpf waive`), so the other bugs
        # of the file get a run of their own. An accepted fix of the whole group stays. `--only` names a bug that
        # must be fixed, waiver or not.
        keep = [b for b in g["bugs"] if not waived(waivers, b) or (only and b["id"] in only)]
        if len(keep) < len(g["bugs"]):
            # The accepted fix that holds the worktree stays when it covers each bug that still needs a fix: a later
            # waiver of one of its other bugs does not undo it.
            with ctx.lock:
                owners = fix_owners(ctx.out)
            r = ctx.stored(owners[str(tree)]) if owners.get(str(tree)) else None
            # Its run id must be the one of a run of its own bugs now: the base, the models and the rules are a part.
            mine = dict(g, bugs=[b for b in g["bugs"] if b["id"] in set((r or {}).get("bugs") or [])])
            if (r and r.get("run") == run_id(mine) and tree.exists() and owns_tree(r, owners)
                    and {b["id"] for b in keep} <= set(r.get("bugs") or [])
                    and all(fix_matches(ctx.out, r, b) for b in keep)
                    and (r.get("check") or {}).get("verdict") == "accept" and r.get("judge") == "PASS"):
                return r, False
            g = dict(g, bugs=keep)
        rid = run_id(g)
        # The audit folder and the id of the run are a part of the branch name. A second audit of the same
        # repository then has branches of its own, and this run never deletes the branch of another audit.
        branch = f"hpfix/{g['slug']}-{digest('branch', str(ctx.out), rid)[:8]}"
        r = ctx.stored(rid)
        # The worktree holds the fix of the run that built it last, which can be a run with other bugs (--only).
        with ctx.lock:
            # Under the lock: another thread can replace fixtrees.json, and Windows does not replace an open file.
            owners = fix_owners(ctx.out)
        # The id of a bug comes from finding ids, and `review --redo` can put other claims under it: a stored fix
        # of other claims is not reused. The id of the run stays, so a fix of an older hpflow is still found.
        if r and tree.exists() and owns_tree(r, owners) and all(fix_matches(ctx.out, r, b) for b in g["bugs"]):
            return r, False
        result: Dict[str, Any] = {"kind": "fix", "run": rid, "adapter": adapter, "model": model, "judge_model": judge_model,
                                  "slug": g["slug"], "file": g["file"], "branch": branch,
                                  "tree": str(tree), "base": base_commit, "bugs": [b["id"] for b in g["bugs"]],
                                  "claim_keys": {b["id"]: b.get("claim_keys") for b in g["bugs"]},
                                  # Two bugs of an older review.json can share one id: the keys of each.
                                  "claim_key_sets": {i: [b.get("claim_keys") for b in g["bugs"] if b["id"] == i]
                                                     for i in {b["id"] for b in g["bugs"]}},
                                  "test_file": g["test_file"]}
        with ctx.lock:
            code, ahead = git(repo, "rev-list", "--count", f"{base_commit}..refs/heads/{branch}")
        if code == 0 and ahead.strip() != "0":
            # The user committed on the branch, as the report asks. Not saved: the stored record still tells
            # what the worktree holds.
            # The text is the error: the report of `fix` shows the error of each worktree.
            result.update(status="error", refused=True, error=f"the branch {branch} has commits that are not in "
                          f"the base {base_commit[:12]}, and hpflow does not delete them: delete or rename the branch, "
                          "or give a --base that holds its commits, then run `fix` again")
            # None: no worker ran, and no stored run was reused.
            return result, None
        moved = [f"{b['id']} claim {rp['k']}" for b in g["bugs"] for rp in b["repros"] if not repro_matches(findings, b, rp)]
        if moved:
            # As in `gate`: the worker must not fix the bug against the repro of another claim.
            result.update(status="error", refused=True, error="the repro files of " + ", ".join(moved) + " are not the "
                          "ones that the verifiers read: run `verify` again, then run `fix` again")
            return result, None
        info = ctx.out / "fixinfo" / g["slug"]
        # No run owns the worktree until this run saves its record: a run with the same id can stop half way.
        set_owner(ctx, tree, None)
        with ctx.lock:
            if tree.exists():
                git(repo, "worktree", "remove", "--force", str(tree))
                shutil.rmtree(tree, ignore_errors=True)
            git(repo, "worktree", "prune")
            git(repo, "branch", "-D", branch)
            tree.parent.mkdir(parents=True, exist_ok=True)
            code, out = git(repo, "worktree", "add", "-q", "-b", branch, str(tree), base_commit)
        if code != 0:
            result.update(status="error", error="worktree", detail=out[-300:])
            ctx.save(rid, result)
            set_owner(ctx, tree, rid)
            return result, None
        # The tests that the fix check runs for the file, by name or import, are in the write scope.
        tests = []
        # The tests of a Rust crate are in its files, which the scope has.
        language = lang.of(g["file"]) or lang.named(None)
        for t in language.related_test_files({"tests_dir": tests_dir, "import_root": audit.get("import_root") or ""}, tree,
                                             g["file"], tree / g["test_file"]):
            tests.append(t.relative_to(tree).as_posix())
            # A test that is a link, or that is in a folder that is a link: git gives an edit through it at the real
            # path, which must be in the scope too. With a linked folder, the whole real folder.
            real_tree = Path(os.path.realpath(tree))
            target = Path(os.path.realpath(t))
            if target != real_tree / t.relative_to(tree) and target.is_relative_to(real_tree):
                tests.append(target.relative_to(real_tree).as_posix())
                folder = Path(os.path.realpath(t.parent))
                if folder != real_tree / t.parent.relative_to(tree) and folder.is_relative_to(real_tree) and folder != real_tree:
                    tests.append(folder.relative_to(real_tree).as_posix() + "/**")
        g = dict(g, tree=tree, tests_dir=tests_dir, tests=list(dict.fromkeys(tests)))
        if info.exists():
            shutil.rmtree(info)
        info.mkdir(parents=True)
        spec_bugs = []
        for b in g["bugs"]:
            repros = []
            for rp in b["repros"]:
                name = f"{b['id']}_claim_{rp['k']}{lang.repro_suffix(g['file'])}"
                shutil.copy(rp["path"], info / name)
                # `path`: the file that review ran. A result can hold the path of the repro, so the check runs that
                # file while it is the same as the copy.
                repros.append({"k": rp["k"], "file": name, "path": rp["path"], "result_now": rp["result_now"],
                               "result_flags": rp.get("result_flags")})
            spec_bugs.append({"id": b["id"], "repros": repros, "function": b.get("function")})
        strength = {"mutation": {"limit": mutants, "seed": seed, "timeout": mutant_timeout}, "base": base_commit} if mutants else {}
        write_json(info / "spec.json", {**strength, "file": g["file"], "test_file": g["test_file"], "python": python,
                                        "test_cmd": audit["test_cmd"], "bugs": spec_bugs, "scope": fix_scope(ctx, audit, g["file"], g["tests"], tests_dir, tree),
                                        "import_root": audit.get("import_root") or "", "tests_dir": tests_dir,
                                        "src": str(ctx.src), "paths": audit["paths"], **language.fix_spec(ctx.out, info, audit)})
        (info / "check.py").write_text(check_script(info), encoding="utf-8")
        graph = fix_graph(ctx, audit, g, base_commit, info, adapter, template, model, judge_model, rules_text)
        r = ctx.runner.run(graph, tree)
        result.update(r)
        result["check"] = fix_check(info, tree)
        _, stat = git(tree, "diff", "--stat")
        result["diffstat"] = stat.strip()
        # The rule of fixcheck: a test run leaves bytecode and cache files, which are not a change of the worker.
        result["new_files"] = [e["path"] for e in git_status(tree) or [] if e["status"] == "??"
                               and not set(Path(str(e["path"])).parts) & set(CACHE_PARTS) and not str(e["path"]).endswith(".pyc")]
        reviews = [s for s in r.get("steps") or [] if s.get("node") == "review"]
        result["judge"] = reviews[-1].get("verdict") if reviews else None
        result["finished"] = now()
        if result["check"].get("verdict") == "accept" and result["judge"] == "PASS" and result["check"].get("mutation"):
            # The ledger goes into the worktree, so it is a part of the fix that the user commits.
            rows = ledger_rows(audit, result, g["bugs"], tree)
            ledger.upsert(tree / ledger.LEDGER, rows)
            result["ledger_rows"] = [x["id"] for x in rows]
        ctx.save(rid, result)
        set_owner(ctx, tree, rid)
        return result, True

    # A file whose bugs are all waived needs no worker.
    results = pool_map(ctx, one, [g for g in groups.values()
                                  if any(not waived(waivers, b) or (only and b["id"] in only) for b in g["bugs"])])
    records = [r for r, _ in results]
    # A run of an earlier call stays when this call did not rebuild its worktree and the worktree is still there:
    # `--only` fixes a part of the bugs, and a removed worktree holds no fix. A run refused for the commits of its
    # branch did not touch the worktree, so the runs listed for that worktree stay as they are.
    built = [r for r in records if not r.get("refused")]
    slugs = {r["slug"] for r in built}
    earlier = [i for i in (read_json(ctx.out / "fix.json") or {}).get("runs") or []
               if i not in {r["run"] for r in built} and kept_fix(read_json(ctx.record_path(i)) or {}, slugs)]
    write_json(ctx.out / "fix.json", {"adapter": adapter, "base": base_commit, "runs": earlier + [r["run"] for r in built]})
    rows = [{"slug": r["slug"], "worktree": r["tree"], "branch": r["branch"], "bugs": r["bugs"],
             "flow_status": r.get("status"), "diffstat": r.get("diffstat"), "new_files": r.get("new_files"),
             "check": (r.get("check") or {}).get("verdict"), "check_problems": (r.get("check") or {}).get("problems"),
             "judge": r.get("judge"), "error": r.get("error"),
             "test_strength": mutation_numbers(r.get("check") or {}), "ledger_rows": r.get("ledger_rows")} for r in records]
    # As `accepted_fixes`: a fix that the judge did not pass is not accepted.
    ok = all(not r.get("error") and (r.get("check") or {}).get("verdict") == "accept" and r.get("judge") == "PASS"
             for r in records)
    report = {"command": "fix", "ok": ok, "base": base_commit, "worktrees": rows,
              "worker_runs": sum(1 for _, n in results if n), "reused": sum(1 for _, n in results if n is False),
              "note": "hpflow does not commit, push or merge. Review each worktree and commit it yourself."}
    report.update(adapter_report(ctx, adapter))
    report.update(costs(records))
    return report


# ---------------------------------------------------------------- status

def fix_matches(out: Path, r: Dict[str, Any], b: Dict[str, Any]) -> bool:
    """True when the fix record `r` was made for the claims that the confirmed bug `b` has now.

    The id of a bug comes from finding ids, and `review --redo` and `verify` can put other claims under it. A record
    of this hpflow stores the claim keys of its bugs. An older record has none: it counts when the info folder of its
    run still lists the bug with the repro files that the bug has now, byte for byte."""
    made = r.get("claim_keys")
    sets = (r.get("claim_key_sets") or {}).get(b["id"]) if isinstance(r.get("claim_key_sets"), dict) else None
    # A `fix` on a confirmed.json of an older `verify` stored None for the bug: it counts as a record with no keys.
    if sets and all(k is not None for k in sets):
        return any(sorted(k) == sorted(b.get("claim_keys") or []) for k in sets)
    if isinstance(made, dict) and made.get(b["id"]) is not None:
        return sorted(made[b["id"]]) == sorted(b.get("claim_keys") or [])
    if b.get("claim_keys") is None:
        return True
    spec = read_json(out / "fixinfo" / str(r.get("slug")) / "spec.json")
    if not isinstance(spec, dict) or spec.get("file") != r.get("file"):
        return False
    # Each entry of an id: two bugs of an older review.json can share one.
    entries: Dict[Any, List[Dict[str, Any]]] = {}
    for x in spec.get("bugs") or []:
        if isinstance(x, dict):
            entries.setdefault(x.get("id"), []).append(x)
    # The folder of another run of this worktree (other bugs with --only) says nothing about this record.
    if set(entries) != set(r.get("bugs") or []) or b["id"] not in entries:
        return False
    # Only the repro files: a result can change between runs (set order, an address), as `claim_key` says, and the
    # claim number changes when another finding of the group sorts first.
    try:
        now_ = sorted(Path(rp["path"]).read_bytes() for rp in b.get("repros") or [])
        for entry in entries[b["id"]]:
            ran = sorted((out / "fixinfo" / str(r.get("slug")) / str(rp.get("file"))).read_bytes()
                         for rp in entry.get("repros") or [] if isinstance(rp, dict))
            if ran == now_:
                return True
    except (OSError, KeyError, TypeError):
        return False
    return False


def accepted_fixes(fix_recs: List[Dict[str, Any]], confirmed: List[Dict[str, Any]], out: Path) -> set:
    """The confirmed bugs that have a fix with an accepted script check and a PASS judge, made for their claims."""
    fixed: set = set()
    for r in fix_recs:
        if (r.get("check") or {}).get("verdict") == "accept" and r.get("judge") == "PASS":
            fixed.update(b["id"] for b in confirmed or [] if b["id"] in (r.get("bugs") or []) and fix_matches(out, r, b))
    return fixed


def fix_records(ctx: Context, fix: Optional[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """The fix records whose fix can still be in its worktree: the runs of fix.json, and each other fix record whose
    worktree no run of fix.json and no later run took. The `fix` of hpflow 0.7.0 kept only the runs of its last call."""
    owners = fix_owners(ctx.out)
    every = [r for r in (read_json(ctx.record_path(i)) for i in (fix or {}).get("runs") or []) if r]
    # A listed run whose worktree the user removed, or that a later run rebuilt, holds no fix either.
    listed = [r for r in every if owns_tree(r, owners)]
    # A listed run that a later run replaced does not take its worktree from that later run.
    taken = {r.get("tree") for r in listed if r.get("tree")}
    latest: Dict[str, Dict[str, Any]] = {}
    for path in sorted((ctx.out / "records").glob("*.json")):
        r = read_json(path)
        # Only a fix record has a list of bugs.
        if not isinstance(r, dict) or not isinstance(r.get("bugs"), list) or r.get("run") in {x.get("run") for x in every}:
            continue
        tree = r.get("tree")
        if tree in taken or not owns_tree(r, owners):
            # A later run rebuilt the worktree, or the user removed it: the fix is not there.
            continue
        group = str(tree) if tree else "run:" + str(r.get("run"))
        if group not in latest or str(r.get("finished") or "") >= str(latest[group].get("finished") or ""):
            latest[group] = r
    return listed + list(latest.values())


def cmd_status(ctx: Context) -> Dict[str, Any]:
    audit = ctx.audit()
    targets = (read_json(ctx.out / "targets.json") or {}).get("targets")
    review = read_json(ctx.out / "review.json")
    imports = read_json(ctx.out / "imports.json")
    change = read_json(ctx.out / "change.json")
    findings = all_findings(ctx) or []
    verify = read_json(ctx.out / "verify.json")
    confirmed = read_json(ctx.out / "confirmed.json")
    fix = read_json(ctx.out / "fix.json")

    def recs(ids: List[str]) -> List[Dict[str, Any]]:
        return [r for r in (read_json(ctx.record_path(i)) for i in ids) if r]

    steps: Dict[str, Any] = {}
    review_recs = recs((review or {}).get("runs") or [])
    change_recs = recs((change or {}).get("runs") or [])
    import_recs = recs((imports or {}).get("runs") or [])
    verify_recs = recs((verify or {}).get("runs") or [])
    fix_recs = recs((fix or {}).get("runs") or [])
    named = [("review", review_recs), ("import", import_recs), ("verify", verify_recs), ("fix", fix_recs)]
    if change is not None:
        # The change review is an option, so a status of an audit with none has the keys that it had before.
        named.insert(1, ("change", change_recs))
    for name, rs in named:
        # A record of hpflow 0.4 has no `adapter` key: those workers ran on Claude Code.
        steps[name] = dict(runs=len(rs), adapters=sorted({r.get("adapter") or adapters.DEFAULT_ADAPTER for r in rs}), **costs(rs))
    # A finding is its id and its claim: a review of an older hpflow gave two findings one id when a reviewer
    # repeated `n`.
    grade: Dict[Tuple[str, Any], int] = {(f["id"], f.get("claim")): f["grade"] for f in findings}
    by_id: Dict[str, List[Dict[str, Any]]] = {}
    for f in findings:
        by_id.setdefault(f["id"], []).append(f)

    def read(c: Dict[str, Any]) -> bool:
        # `review --redo` can give a new claim under an old finding id, and no verifier read that claim.
        fs = by_id.get(c["id"])
        return not fs or any(f.get("claim") == c.get("claim") and (not c.get("claim_key") or claim_key(f) == c["claim_key"])
                             for f in fs)

    judged_claims = [c for c in (verify or {}).get("claims") or [] if read(c)]
    for c in judged_claims:
        key = (c["id"], c.get("claim"))
        grade[key] = max(grade.get(key, 0), c["grade"])
    fixed = accepted_fixes(fix_records(ctx, fix), confirmed or [], ctx.out)
    for b in confirmed or []:
        if b["id"] in fixed:
            for rp in b["repros"]:
                # A finding that now holds a claim that no verifier read is not the fixed one.
                for c in judged_claims:
                    if c["id"] == rp["finding"] and (None in (rp.get("k"), c.get("k")) or rp["k"] == c["k"]):
                        grade[(c["id"], c.get("claim"))] = 3
    counts = {str(n): sum(1 for v in grade.values() if v == n) for n in range(4)}
    open_items: List[str] = []
    # An audit needs one source of findings: a review of targets, a change review, or an import. Only the
    # first needs targets.
    if targets is None and imports is None and change is None:
        open_items.append("targets: not run")
    if review is None:
        if targets is not None or (imports is None and change is None):
            open_items.append("review: not run")
    else:
        # A run with an error (the worker did not start) or a note (it wrote no valid report) reviewed nothing.
        done = {i for r in review_recs if not (r.get("error") or r.get("note")) for i in (r.get("targets") or [r["target"]])}
        missing = [t for t in targets or [] if t["id"] not in done]
        if missing:
            open_items.append(f"review: {len(missing)} targets have no reviewer result")
        bad = [r["run"] for r in review_recs if r.get("error") or r.get("note")]
        if bad:
            open_items.append(f"review: {len(bad)} runs failed")
    if change is not None:
        # A survey with no valid promises.json gave no statement to try. A record of 0.7.0 has no note for it.
        bad = [r["run"] for r in change_recs
               if r.get("error") or r.get("note") or (r.get("part") == "survey" and not survey_done(r))]
        if bad:
            open_items.append(f"change: {len(bad)} runs failed")
    if imports is not None:
        # A run with an error or a note left a claim with no answer. That claim is not shown to be false.
        bad = [r["run"] for r in import_recs if r.get("error") or r.get("note")]
        if bad:
            open_items.append(f"import: {len(bad)} runs failed")
    need = [(f["id"], f.get("claim")) for f in findings if f["grade"] >= 1]
    if need and verify is None:
        open_items.append("verify: not run")
    if verify is not None:
        bad = [r["run"] for r in verify_recs if r.get("error") or r.get("verdicts") is None]
        if bad:
            open_items.append(f"verify: {len(bad)} runs have no verdicts")
        # A review or an import after the last verify can add a finding that no verifier read.
        judged = {(c["id"], c.get("claim")) for c in judged_claims}
        late = [i for i in need if i not in judged]
        if late:
            open_items.append(f"verify: {len(late)} findings have no verdict (run `verify` again)")
        # A verifier that ran can leave a claim out of verdicts.json. The first verifier runs for each group, and with
        # staged runs the others run for a group in which the first said `real` for a claim.
        claims = verify.get("claims") or []
        models = verify.get("models") or []

        def gkey(c: Dict[str, Any]) -> str:
            return c["target"] if (verify.get("group") or "function") == "function" else digest("file", c["file"])

        def first(c: Dict[str, Any]) -> Optional[str]:
            vs = c.get("verdicts") or {}
            return vs.get(models[0] if models else next(iter(vs), None))

        all_ran = {gkey(c) for c in claims if first(c) == "real" or verify.get("staged") is False}
        unanswered = [c["id"] for c in claims if first(c) not in briefs.VERDICTS
                      or (gkey(c) in all_ran and any(v not in briefs.VERDICTS for v in (c.get("verdicts") or {}).values()))]
        if unanswered:
            open_items.append(f"verify: {len(unanswered)} findings have no verdict from a verifier that ran (run `verify` again)")
    if confirmed:
        # A waived bug needs no fix: `fix` skips it and `gate` shows it as waived.
        waivers = read_json(ctx.out / "waivers.json", {})
        unfixed = [b["id"] for b in confirmed if b["id"] not in fixed and not waived(waivers, b)]
        if unfixed:
            open_items.append(f"fix: {len(unfixed)} confirmed bugs have no accepted fix with a PASS judge")
    report = {"command": "status", "ok": True, "repo": audit["repo"], "commit": audit["commit"],
              "adapter": audit.get("adapter") or adapters.DEFAULT_ADAPTER,
              "targets": len(targets or []), "grades": counts, "confirmed_bugs": len(confirmed or []), "steps": steps,
              "not_done": open_items, "cost_note": COST_NOTE}
    if imports is not None:
        # The ladder did not judge a skipped claim. A reader of a pass must see how many there are.
        report["outside_claims"] = {"taken": len(imports.get("claims") or []), "skipped": len(imports.get("skipped") or [])}
    return report


# ---------------------------------------------------------------- gate

def cmd_waive(ctx: Context, bug: str, reason: str, by: Optional[str]) -> Dict[str, Any]:
    """Record the decision of the owner that one confirmed bug stays as it is."""
    confirmed = read_json(ctx.out / "confirmed.json")
    if confirmed is None:
        raise UsageError("no confirmed.json: run `verify` first")
    if bug not in {b["id"] for b in confirmed}:
        raise UsageError(f"no confirmed bug with the id {bug}")
    if not reason.strip():
        raise UsageError("a waiver needs a reason")
    waivers = read_json(ctx.out / "waivers.json", {})
    # The id of a bug comes from finding ids, not from the claims: `review --redo` can put another bug under it.
    sets = [b.get("claim_keys") for b in confirmed if b["id"] == bug]
    earlier = waivers.get(bug)
    now_sets = [sorted(k) for k in sets if k is not None]
    earlier_sets = (earlier.get("claim_key_sets") or ([earlier["claim_keys"]] if earlier.get("claim_keys") is not None
                                                      else [])) if isinstance(earlier, dict) else []
    if any(sorted(k) not in now_sets for k in earlier_sets):
        # A waiver of other claims under this id (`review --redo` gave the id to other claims) keeps its own entry:
        # `waiver_of` finds it by its keys.
        n = 2
        while f"{bug}~{n}" in waivers:
            n += 1
        waivers[f"{bug}~{n}"] = earlier
    waivers[bug] = {"reason": reason.strip(), "by": by, "time": now(), "claim_keys": sets[0]}
    # Two bugs of a review.json of an older hpflow can share one id: the waiver of the id holds the keys of each.
    if len(sets) > 1 and all(k is not None for k in sets):
        waivers[bug]["claim_key_sets"] = sets
    write_json(ctx.out / "waivers.json", waivers)
    return {"command": "waive", "ok": True, "bug": bug, "waivers": len(waivers)}


# A skipped function with one of these reasons has no code to review in the audit: a test file, or a function that
# the range removed. Each other reason (over `--max`, too long, a file that does not parse) leaves code unreviewed.
NOT_CODE_TO_REVIEW = ("test file", "test code", "removed")
# The reason of a changed file in a programming language that hpflow does not read. Its code has no review.
UNREAD_REASON = "hpflow does not read this language"
# The reason of a changed file in which no repro can run (no package or crate holds it). Its code has no review.
NO_REPRO_REASON = "no repro can run for this file"


# The key of a waiver of a not-reviewed row in waivers.json. No bug id has this form (a bug id is a digest).
SKIPPED_WAIVER = "skipped:"


def skipped_key(file: str, function: Optional[str]) -> str:
    return f"{SKIPPED_WAIVER}{file}:{function}" if function else f"{SKIPPED_WAIVER}{file}"


def all_not_reviewed(ctx: Context) -> List[Dict[str, Any]]:
    """The functions and files that `targets` skipped although they hold code under audit, waived or not."""
    data = read_json(ctx.out / "targets.json")
    if not isinstance(data, dict):
        return []
    # In `--changed` mode a test file is never a target. hpflow 0.7.0 wrote "does not parse" for a broken test file.
    changed = data.get("mode") == "changed"
    return [x for x in data.get("skipped") or [] if isinstance(x, dict) and x.get("reason") not in NOT_CODE_TO_REVIEW
            and not (changed and is_test_file(str(x.get("file") or "")))]


def skipped_waiver(waivers: Dict[str, Any], x: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    """The waiver of the owner for one not-reviewed row: of its function, or of its whole file."""
    for key in (skipped_key(str(x.get("file")), x.get("function")), skipped_key(str(x.get("file")), None)):
        w = waivers.get(key)
        if isinstance(w, dict):
            return w
    return None


def not_reviewed(ctx: Context) -> List[Dict[str, Any]]:
    """The not-reviewed rows that the owner did not waive (see `waive --skipped`)."""
    waivers = read_json(ctx.out / "waivers.json", {}) or {}
    return [x for x in all_not_reviewed(ctx) if skipped_waiver(waivers, x) is None]


def cmd_waive_skipped(ctx: Context, spec: str, reason: str, by: Optional[str]) -> Dict[str, Any]:
    """Record the decision of the owner that one not-reviewed row (a file, or FILE:NAME) needs no review. The gate
    then does not count it, and reports it under `waived_not_reviewed`. A new `init` of another commit sets the
    waiver aside with the other step files."""
    ctx.audit()
    if not reason.strip():
        raise UsageError("a waiver needs a reason")
    rows = all_not_reviewed(ctx)
    files = {str(x.get("file")) for x in rows}
    file, name = spec, None
    if spec not in files:
        parts = split_spec(spec)
        if parts is None:
            raise UsageError(f"no not-reviewed row for {spec}: `hpf status` and the gate list them")
        file, name = parts
    hit = [x for x in rows if x.get("file") == file and (name is None or x.get("function") == name)]
    if not hit:
        raise UsageError(f"no not-reviewed row for {spec}: `hpf status` and the gate list them")
    waivers = read_json(ctx.out / "waivers.json", {}) or {}
    waivers[skipped_key(file, name)] = {"reason": reason.strip(), "by": by, "time": now(),
                                        "rows": [{k: x.get(k) for k in ("file", "function", "reason")} for x in hit]}
    write_json(ctx.out / "waivers.json", waivers)
    return {"command": "waive", "ok": True, "skipped": spec, "rows": len(hit),
            "not_reviewed_left": len(not_reviewed(ctx))}


def cmd_gate(ctx: Context, ref: Optional[str], repro_timeout: float, allow_partial: bool = False) -> Dict[str, Any]:
    """Pass only when the audit is complete and each confirmed bug is closed. No model call.

    The audit is not complete when `targets` left code unreviewed (over `--max`, too long, a file that does not
    parse). The gate then fails, unless `allow_partial`: a pass must not hide code that no reviewer read.

    With `--ref`, a bug is closed when each of its repros gives a new result on that commit.
    With no `--ref`, a bug is closed when it has a fix with an accepted check and a PASS judge.
    A waiver closes a bug in the two cases.
    """
    audit = ctx.audit()
    status = cmd_status(ctx)
    incomplete = [x for x in status["not_done"] if not x.startswith("fix:")]
    confirmed = read_json(ctx.out / "confirmed.json") or []
    waivers = read_json(ctx.out / "waivers.json", {})
    fix = read_json(ctx.out / "fix.json")
    fixed = accepted_fixes(fix_records(ctx, fix), confirmed, ctx.out)
    findings = all_findings(ctx)
    tree: Optional[Path] = None
    commit: Optional[str] = None
    python = ""
    # An empty ref (an unset shell variable) is a bad ref, not the absence of one.
    if ref is not None:
        python = ctx.python()
        repo = Path(audit["repo"])
        commit = commit_of(repo, ref)
        if commit is None:
            raise UsageError(f"the ref {ref} is not a commit of {repo}")
        tree = commit_tree(ctx, repo, commit, audit["paths"], "gate")
    # Read before a hold of the slot: the first read of `ctx.src` in an older audit folder, or in one that lost its
    # snapshot, takes the lock of the slot and writes the snapshot.
    has_snapshot = ctx.src.is_dir()
    rows: List[Dict[str, Any]] = []
    for b in confirmed:
        row = {"id": b["id"], "file": b["file"], "function": b["function"], "what_goes_wrong": b.get("what_goes_wrong"),
               "severity": b.get("severity")}
        if waived(waivers, b):
            row.update(state="waived", reason=(waiver_of(waivers, b) or {}).get("reason"))
        elif tree is not None:
            same, unknown = [], []
            for rp in b["repros"]:
                if not Path(rp["path"]).is_file():
                    # No repro ran, so it does not show a new result.
                    unknown.append(f"claim {rp['k']}: no repro file {rp['path']}")
                    continue
                if not repro_matches(findings, b, rp):
                    # The repro of another claim says nothing about this bug.
                    unknown.append(f"claim {rp['k']}: the repro file is not the one that the verifiers read (run `verify` again)")
                    continue
                import_root = audit.get("import_root") or ""
                reason = None
                # The tree runs in the slot, the path where each stored result was recorded, so a result is compared
                # as plain text.
                # A module that only the audited source has (the commit removed or renamed it) is a failed import:
                # the repro did not reach the code.
                with slot.held(ctx.out, tree) as here:
                    got = run_repro(here, Path(rp["path"]), ctx.home, python, timeout=repro_timeout,
                                    import_root=import_root,
                                    also=[ctx.out / slot.SNAPSHOT / import_root] if has_snapshot else (), file=b["file"],
                                    repo=ctx.repo())
                state = repro_state(got, rp["result_now"], rp.get("result_flags"))
                if state == "new" and got.get("ok") and not has_snapshot:
                    # An audit folder with no snapshot has only the new commit, so there the second run is the
                    # check. A failed run has no result to compare a second run with.
                    reason = unsteady(ctx, tree, Path(rp["path"]), python, repro_timeout, import_root, got, b["file"])
                # A result that changes from run to run is new on each run, also on the audited commit. So the repro
                # must still give the stored result on the snapshot of the audited commit. A second run on the new
                # commit does not tell: a fix can put a value of the run, such as a commit id, in the result. A raised
                # error is checked too: an error of the environment also comes on the unchanged snapshot.
                if state == "new" and has_snapshot:
                    reason = unsteady(ctx, None, Path(rp["path"]), python, repro_timeout, import_root,
                                      {"result": rp["result_now"]}, b["file"])
                if reason:
                    unknown.append(f"claim {rp['k']}: {reason}")
                    continue
                if state == "same":
                    same.append(rp["k"])
                elif state == "unknown":
                    # An ok run has no error: it returned a missing name or ran after a call that did not fit.
                    unknown.append(f"claim {rp['k']}: " + (got.get("error") or f"run() returned {got.get('result')!r}"))
            if same:
                row.update(state="open", reason=f"the repro of claim {', '.join(str(k) for k in same)} gives the old result on {commit[:12]}")
            elif unknown:
                row.update(state="open", reason="the repro does not run on this commit (" + "; ".join(unknown) + "): fix the repro or record a waiver")
            else:
                row.update(state="closed", reason=f"each repro gives a new result on {commit[:12]}")
        elif b["id"] in fixed:
            row.update(state="closed", reason="a fix with an accepted check and a PASS judge is in its worktree; it is not merged by hpflow")
        else:
            row.update(state="open", reason="no accepted fix and no waiver")
        rows.append(row)
    open_rows = [r for r in rows if r["state"] == "open"]
    unreviewed = not_reviewed(ctx)
    waived_rows = [dict(x, waiver=(skipped_waiver(waivers, x) or {}).get("reason")) for x in all_not_reviewed(ctx)
                   if skipped_waiver(waivers, x) is not None]
    # The regression ledger of the repository: at the checked commit, else in the work tree of the repository. A row
    # whose function changed after the last run of its test (stale), or whose test failed (broken), fails the gate.
    repo_path = Path(audit["repo"])
    led = ledger.gate_check(ledger.commit_reader(repo_path, commit) if commit else ledger.tree_reader(repo_path))
    ok = not incomplete and not open_rows and (allow_partial or not unreviewed) and not led["failing"]
    report = {"command": "gate", "ok": ok, "verdict": "pass" if ok else "fail", "audited_commit": audit["commit"],
              "checked_commit": commit, "targets": status["targets"],
              "coverage": {"not_reviewed": len(unreviewed), "allow_partial": allow_partial},
              "not_reviewed": unreviewed, "waived_not_reviewed": waived_rows, "confirmed_bugs": len(confirmed),
              "closed": sum(1 for r in rows if r["state"] == "closed"), "waived": sum(1 for r in rows if r["state"] == "waived"),
              "open": open_rows, "incomplete": incomplete, "bugs": rows,
              "ledger": {"counts": led["counts"], "failing": led["failing"],
                         "fix": "run `hpf ledger run --stale` in the repository, then commit the ledger" if led["failing"] else None},
              "note": "A pass says that each bug that two verifier agents confirmed is closed or waived. It is not a proof that the code has no bug."}
    if "outside_claims" in status:
        report["outside_claims"] = status["outside_claims"]
    return report

