"""Shared parts of hpflow: files, hashes, shell calls, the repro runner and the cost rule."""
from __future__ import annotations

import hashlib
import io
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import tokenize
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union

DEFAULT_CONCURRENCY = 5
COST_NOTE = ("Cost is API-equivalent, as the provider tool reports it. "
             "Plan billing can apply, so the real charge can be lower. "
             "A cost of null is unknown: hpflow reads `total_cost_usd`, and only the Claude Code CLI reports it.")
TOOL_DIR = Path(__file__).resolve().parent.parent


WINDOWS = os.name == "nt"


def shell_quote(text: str) -> str:
    """One argument of a shell command line: for `sh` on POSIX, for cmd.exe on Windows (cmd.exe does not read
    single quotes)."""
    if not WINDOWS:
        return shlex.quote(text)
    quoted = subprocess.list2cmdline([text])
    # list2cmdline quotes only for spaces, but cmd.exe splits a bare argument at & | < > ^.
    if not quoted.startswith('"') and any(c in quoted for c in "&|<>^"):
        # A closing quote after a backslash would be read as an escaped quote, so each trailing backslash doubles.
        tail = len(quoted) - len(quoted.rstrip("\\"))
        quoted = '"' + quoted + "\\" * tail + '"'
    return quoted


def shell_python(command: str) -> str:
    """A check command of a brief for this system. The briefs start a check with `python3`. A Windows machine
    often has no `python3`, so there the check starts with the Python of hpflow, in UTF-8 mode: the default text
    encoding of Windows cannot read every file that an agent writes. On POSIX the command stays as it is."""
    if WINDOWS and command.startswith("python3 "):
        return shell_quote(sys.executable) + " -X utf8" + command[len("python3"):]
    return command


def snippet_env(home: Path) -> Dict[str, str]:
    """The small environment of a repro. A Python child on Windows needs SYSTEMROOT, and finds the home in
    USERPROFILE. A fixed hash seed gives the repr of a set of strings one text on each run, so a result of
    unchanged code compares equal.

    PATH is the PATH of hpflow after the system folders. Code under audit can start a tool such as `rg`, and a repro
    that finds no tool shows a fallback, not the claim. The old and the new commit run with the same PATH, and with
    the same HPFLOW_TYPESCRIPT."""
    env = {"HOME": str(home), "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0"}
    if WINDOWS:
        root = os.environ.get("SYSTEMROOT", r"C:\Windows")
        env.update(SYSTEMROOT=root, USERPROFILE=str(home), PYTHONUTF8="1")
        system = [os.path.join(root, "System32"), root]
    else:
        system = ["/usr/bin", "/bin"]
    folders = system + [d for d in os.environ.get("PATH", "").split(os.pathsep) if d and d not in system]
    env["PATH"] = os.pathsep.join(folders)
    # The `typescript` package that hpflow uses, for the same reason: code that parses TypeScript finds it.
    if os.environ.get("HPFLOW_TYPESCRIPT"):
        env["HPFLOW_TYPESCRIPT"] = os.environ["HPFLOW_TYPESCRIPT"]
    return env


class UsageError(Exception):
    """A bad argument or a missing input. Exit code 2."""


def venv_python(root: Path) -> Optional[Path]:
    """The Python of the venv `.venv` in `root`, or None. A venv on Windows keeps it in `Scripts`."""
    path = root / ".venv" / ("Scripts/python.exe" if WINDOWS else "bin/python")
    return path if path.is_file() else None


def project_python(python: Optional[str]) -> str:
    """The Python of the project under audit (the key `python` of audit.json). It runs each repro, so a repro can
    import the dependencies of the project.

    There is no fallback to the Python of hpflow: that Python often cannot import a dependency of the project, and
    a repro that cannot import its code counts as no answer. So a bad value is a usage error that names the repair."""
    repair = "run `hpf init` again with the same --repo and --ref, and give --python"
    if not python:
        raise UsageError(f"audit.json has no `python` (the Python that runs the repros): {repair}")
    if not os.path.isfile(python) or not os.access(python, os.X_OK):
        raise UsageError(f"the Python of the project {python} does not exist or cannot run: {repair}")
    return python


def shim_texts(python: str, windows: bool) -> Dict[str, str]:
    """The files of the shim folder: `python3` and `python` start `python` with the same arguments. A script, not a
    symbolic link: Python finds its venv from `pyvenv.cfg` beside the path that started it, so a link from another
    folder does not load the venv. On Windows the files are `.cmd` files."""
    if windows:
        line = '@"' + python.replace("%", "%%") + '" %*\r\n'
        return {"python3.cmd": line, "python.cmd": line}
    text = "#!/bin/sh\nexec " + shlex.quote(python) + ' "$@"\n'
    return {"python3": text, "python": text}


def write_python_shims(folder: Path, python: str) -> Path:
    """Write the shim folder of `python` (see `shim_texts`) and return it. Parallel workers can call it: a file
    that has the right text stays, and a new file comes into place in one rename."""
    folder.mkdir(parents=True, exist_ok=True)

    def right(path: Path, data: bytes) -> bool:
        # Bytes, not text: a text read turns the CRLF of a .cmd file into LF, and the file would never match.
        try:
            return path.read_bytes() == data and (WINDOWS or os.access(path, os.X_OK))
        except OSError:
            return False

    for name, text in shim_texts(python, WINDOWS).items():
        path, data = folder / name, text.encode("utf-8")
        if right(path, data):
            continue
        tmp = folder / f".{name}.{os.getpid()}.{threading.get_ident()}"
        tmp.write_bytes(data)
        tmp.chmod(0o755)
        try:
            os.replace(tmp, path)
        except OSError:
            # Windows refuses to replace a file that another worker runs. Another call wrote the same text, so it
            # is not an error.
            tmp.unlink(missing_ok=True)
            if not right(path, data):
                raise
    return folder


def find_python(python: Optional[str], root: Path) -> str:
    """The Python that `init` stores: `--python` (a bare name is found on PATH), else the venv of the repository,
    else the Python of hpflow. The value is an absolute path, because a repro runs with a small PATH. A symbolic
    link stays as it is: the link of a venv is what makes it a venv."""
    if python is None:
        venv = venv_python(root)
        link = root / ".venv" / ("Scripts/python.exe" if WINDOWS else "bin/python")
        if venv is None and any(p.is_symlink() and not p.exists() for p in (root / ".venv", link.parent, link)):
            # A link whose target is gone (its base Python was removed): the Python of hpflow often cannot import the
            # dependencies of the project, so it is no silent stand-in.
            raise UsageError(f"the Python of the venv of the repository, {link}, does not run: give --python")
        path = str(venv) if venv else sys.executable
    else:
        found = shutil.which(python)
        if not found:
            raise UsageError(f"--python {python}: no such program")
        # Not abspath: it removes `..` by the text, and `link/..` is the parent of the target of the link.
        path = found if os.path.isabs(found) else os.path.join(os.getcwd(), found)
    try:
        # Bytes: the output of a program that is not Python need not decode.
        # The answer has a mark: a Python can print at its start (a .pth file), and only the marked line counts. The
        # empty line before it ends a text of the start that has no line end.
        p = subprocess.run([path, "-I", "-c", "import sys; print(); print('hpflow-major', sys.version_info[0])"],
                           capture_output=True, timeout=60)
        marked = [ln for ln in p.stdout.splitlines() if ln.startswith(b"hpflow-major ")] if p.returncode == 0 else []
        major = marked[-1][len(b"hpflow-major "):].strip().decode("ascii", "replace") if marked else ""
    except (OSError, subprocess.SubprocessError):
        major = ""
    if major != "3":
        raise UsageError(f"the Python {path} does not run or is not Python 3: give --python")
    return path


class StepError(Exception):
    """A step that failed. Exit code 1."""


def target_nth(bug: Dict[str, Any], most: int = 1000) -> int:
    """The number of the definition of the function of `bug` among those with its name: the `nth` whose target id
    (`make_target`) is the target of the bug. 1 when no number gives that id."""
    for nth in range(1, most + 1):
        identity = (bug["file"], bug["function"]) if nth == 1 else (bug["file"], bug["function"], nth)
        if digest("target", *identity) == bug.get("target"):
            return nth
    return 1


def digest(*parts: Any) -> str:
    """A name made of digits only. A digit name cannot hold a word or the name of a function."""
    # A file name from git can hold a surrogate escape of a byte that is not UTF-8.
    text = "|".join(str(p) for p in parts)
    try:
        data = text.encode("utf-8", "surrogateescape")
    except UnicodeEncodeError:
        # A text from JSON can hold any lone surrogate, and surrogateescape encodes only U+DC80-U+DCFF.
        data = text.encode("utf-8", "surrogatepass")
    h = hashlib.sha256(data).hexdigest()
    return str(int(h[:16], 16)).zfill(20)


# A lone surrogate that is not a surrogate escape (U+DC80-U+DCFF) cannot be written as UTF-8.
LONE_SURROGATE = re.compile("[\ud800-\udc7f\udd00-\udfff]")


def clean_text(value: Any) -> Any:
    """`value` with each lone surrogate that JSON can give replaced by U+FFFD. A surrogate escape of a file name stays."""
    if isinstance(value, str):
        return LONE_SURROGATE.sub("�", value)
    if isinstance(value, list):
        return [clean_text(v) for v in value]
    if isinstance(value, dict):
        return {clean_text(k): clean_text(v) for k, v in value.items()}
    return value


def read_json(path: Path, default: Any = None) -> Any:
    try:
        # A model or another tool can write a lone surrogate such as "\ud83d", and a later UTF-8 write of it fails.
        return clean_text(json.loads(path.read_text(encoding="utf-8")))
    except (OSError, ValueError):
        return default


def write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")
    tmp.replace(path)


def kill_group(p: subprocess.Popen) -> None:
    """End the whole process group of `p`. A child that a command starts must not live on after a timeout."""
    if WINDOWS:
        # Windows has no process group signal. `taskkill /T` ends the process and each child that it started.
        # It cannot find the children of a leader that is gone, so a child that outlives its leader stays.
        try:
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(p.pid)], capture_output=True, timeout=30)
        except (OSError, subprocess.TimeoutExpired):
            pass
        if p.poll() is None:
            p.kill()
        return
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def run_group(cmd: Union[str, List[str]], cwd: Optional[Path] = None, timeout: float = 600, shell: bool = False,
              env: Optional[Dict[str, str]] = None, stdin: Optional[str] = None,
              exact: bool = False, pass_fds: Sequence[int] = ()) -> Tuple[Optional[int], str, str]:
    """Run a command in its own process group. At the timeout the whole group ends.

    `stdin` is the text on the standard input; with None the input is empty. `pass_fds`: file descriptors that the
    command gets (POSIX).
    `exact`: the output keeps each carriage return. Without it the output has the newlines of text mode.
    Returns (exit code, stdout, stderr). The exit code is None after a timeout.
    """
    try:
        group: Dict[str, Any] = ({"creationflags": subprocess.CREATE_NEW_PROCESS_GROUP} if WINDOWS  # type: ignore[attr-defined]
                                 else {"start_new_session": True})
        # Bytes, not text mode: Windows text mode writes `\n` as `\r\n`, so a tool would read on its standard input
        # another text than the prompt file. The output is UTF-8 on each system, with the newlines of text mode.
        p = subprocess.Popen(cmd, cwd=str(cwd) if cwd else None, shell=shell, env=env,
                             stdin=subprocess.DEVNULL if stdin is None else subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, pass_fds=tuple(pass_fds), **group)
    except OSError as e:
        return 127, "", str(e)
    # Threads read the pipes, so the wait ends when the leader exits, not when the last holder of a pipe closes it:
    # a child left in the background can hold the pipes open until the timeout.
    chunks: Tuple[List[bytes], List[bytes]] = ([], [])
    threads = [threading.Thread(target=_drain, args=(s, c), daemon=True) for s, c in zip((p.stdout, p.stderr), chunks)]
    if stdin is not None:
        threads.append(threading.Thread(target=_feed, args=(p.stdin, stdin.encode("utf-8", "surrogateescape")), daemon=True))
    for t in threads:
        t.start()
    try:
        code: Optional[int] = p.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        code = None
    except BaseException:
        kill_group(p)
        p.wait()
        raise
    # The leader can exit while a child of its group still runs. That child must end too.
    kill_group(p)
    p.wait()
    for t in threads:
        t.join(DRAIN_TIMEOUT)
    return code, decode(b"".join(chunks[0]), exact), decode(b"".join(chunks[1]), exact)


# Seconds to read the rest of the output after the group ends. A child outside the group can hold a pipe open.
DRAIN_TIMEOUT = 5


def _drain(stream: Any, chunks: List[bytes]) -> None:
    try:
        while True:
            data = stream.read1(65536)
            if not data:
                return
            chunks.append(data)
    except (OSError, ValueError):
        pass


def _feed(stream: Any, data: bytes) -> None:
    # The command may exit without reading its input.
    try:
        stream.write(data)
        stream.close()
    except (OSError, ValueError):
        pass


def decode(data: Optional[bytes], exact: bool = False) -> str:
    """Output as UTF-8 with replacement. As text mode reads it, each `\r\n` or `\r` becomes `\n`. With `exact`
    each byte stays: a file name or a file from git can have a carriage return or a byte that is not UTF-8.
    Such a byte becomes a surrogate escape, so a name that goes back to git or to the file system is the real name."""
    if exact:
        return (data or b"").decode("utf-8", "surrogateescape")
    text = (data or b"").decode("utf-8", "replace")
    return text.replace("\r\n", "\n").replace("\r", "\n")


def sh(cmd: List[str], cwd: Optional[Path] = None, timeout: float = 600) -> Tuple[int, str]:
    code, out, err = run_group(cmd, cwd, timeout)
    if code is None:
        return 124, "timeout"
    return code, out + err


def lines_of(text: str) -> List[str]:
    """The lines of a text from a tool or a file. Only "\n" ends a line.

    `str.splitlines` also ends a line at a form feed, at U+001C to U+001E, at U+0085 and at U+2028 and U+2029.
    Such a character in a file name, a string value or a changed line is content, so each reader of outside
    text uses this function."""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines


def git(repo: Path, *args: str, timeout: float = 600, env: Optional[Dict[str, str]] = None,
        stdin: Optional[str] = None) -> Tuple[int, str]:
    """Run git in `repo`. Each path that a command gets after "--" is a literal name, not a pattern: a file can
    have "*", "?" or "[" in its name. The output is exact: git ends its own lines with a line feed on each system,
    and a carriage return in a name or in a file is content. `env` adds variables to the environment."""
    code, out, err = run_group(["git", "-C", str(repo), *args], timeout=timeout, stdin=stdin,
                               env=dict(os.environ, GIT_LITERAL_PATHSPECS="1", **(env or {})), exact=True)
    if code is None:
        return 124, "timeout"
    return code, out if code == 0 else out + err


def git_status(tree: Path) -> Optional[List[Dict[str, Optional[str]]]]:
    """Each entry of `git status` in a work tree: the two status letters, the path and, for a rename or a copy,
    the source path. None when git fails.

    The list comes from `--porcelain=v1 -z`, which has NUL between the fields and does not quote a name. So a
    name with a space, a quote, a line break or a non-ASCII character is the real name."""
    code, out = git(tree, "status", "--porcelain=v1", "-z", "--untracked-files=all", timeout=120)
    if code != 0:
        return None
    fields = out.split("\0")
    entries: List[Dict[str, Optional[str]]] = []
    i = 0
    while i < len(fields):
        field = fields[i]
        i += 1
        if len(field) < 4:
            continue
        source = None
        if "R" in field[:2] or "C" in field[:2]:
            # A rename or a copy, in the index or in the work tree, has its source path in the next field.
            source = fields[i] if i < len(fields) and fields[i] else None
            i += 1
        entries.append({"status": field[:2], "path": field[3:], "source": source})
    return entries


def write_commit(repo: Path, commit: str, paths: List[str], dest: Path, index: Path) -> Tuple[int, str]:
    """Write the files below `paths` of `commit` into the folder `dest`, as a checkout writes them. A path that the
    commit does not have gives no file, so a commit with none of the paths gives an empty folder.

    Not `git archive`: it leaves out each file that `.gitattributes` marks `export-ignore`, and it changes a file
    with `export-subst`. A temporary index `index` holds the commit, and `git checkout-index` writes the files."""
    env = {"GIT_INDEX_FILE": str(index.resolve())}
    # A git that was stopped while it wrote the index leaves `<index>.lock`, and git then refuses the index. The
    # index belongs to this call, so a lock of an earlier call is stale.
    Path(f"{index}.lock").unlink(missing_ok=True)
    try:
        code, out = git(repo, "read-tree", commit, env=env)
        if code != 0:
            return code, out
        code, names = git(repo, "ls-files", "-z", "--", *paths, env=env)
        if code != 0 or not names:
            return code, names
        prefix = f"--prefix={dest.resolve().as_posix()}/"
        # checkout-index reads .gitattributes from the index, else from the work tree. `--attr-source` takes them
        # from the commit alone, so the rules of the current checkout stay off a commit that has no such file, and a
        # filter command still runs in the real work tree (`./filter.sh`, as a checkout runs it).
        code, out = git(repo, f"--attr-source={commit}", "checkout-index", "-f", "-z", prefix, "--stdin",
                        env=env, stdin=names)
        if not (code == 129 and "attr-source" in out):
            return code, out
        # A git older than 2.40 has no `--attr-source`. There an empty work tree keeps the rules of the current
        # checkout off, and a filter command that is relative to the work tree is not found.
        with tempfile.TemporaryDirectory(prefix="hpflow-attr-") as empty:
            return git(repo, "checkout-index", "-f", "-z", prefix, "--stdin",
                       env=dict(env, GIT_WORK_TREE=empty), stdin=names)
    finally:
        index.unlink(missing_ok=True)


class CommitTree:
    """The top-level folders of a commit that hold a file with the suffix `suffix`, in a temporary folder. `path()`
    writes it at its first call. For a language whose parse of one file reads the package (`Language.reads_tree`)."""

    def __init__(self, repo: Path, commit: str, suffix: str = ".blood") -> None:
        self.repo, self.commit, self.suffix = repo, commit, suffix
        self.tmp: Optional[tempfile.TemporaryDirectory] = None

    def path(self) -> Path:
        if self.tmp is None:
            code, out = git(self.repo, "ls-tree", "-r", "-z", "--name-only", self.commit)
            if code != 0:
                raise StepError(f"git ls-tree failed for {self.commit}")
            names = out.split("\0")
            tops = sorted({n.split("/", 1)[0] for n in names if n.lower().endswith(self.suffix)})
            tmp = tempfile.TemporaryDirectory(prefix="hpflow-commit-")
            try:
                if tops:
                    tops += [n for n in names if n == "package.lock"]
                    code, detail = write_commit(self.repo, self.commit, tops, Path(tmp.name) / "tree", Path(tmp.name) / "index")
                    if code != 0:
                        raise StepError(f"git checkout-index failed: {detail[-300:]}")
                (Path(tmp.name) / "tree").mkdir(exist_ok=True)
            except BaseException:
                tmp.cleanup()
                raise
            self.tmp = tmp
        return Path(self.tmp.name).resolve() / "tree"

    def close(self) -> None:
        if self.tmp is not None:
            self.tmp.cleanup()
            self.tmp = None


def copy_tree(src: Path, dest: Path, pass_fds: Sequence[int] = ()) -> None:
    """Copy a folder. On macOS `cp -Rc` makes a clone, which is fast and uses no space.

    `pass_fds`: the file descriptors of the locks that the caller holds. The `cp` child gets them, so a lock stays
    held while a `cp` that a stopped caller left still writes.

    A symbolic link is copied as a link, as `cp -R` and a git checkout write it, also when its target is missing.
    `dest` can be an empty folder: then the entries of `src` go into it."""
    empty = dest.is_dir() and not dest.is_symlink() and not any(dest.iterdir())
    if sys.platform == "darwin" and (empty or not os.path.lexists(dest)):
        code, out, err = run_group(["cp", "-Rc", f"{src}/." if empty else str(src), str(dest)], pass_fds=pass_fds)
        if code == 0:
            return
        if empty:
            for child in list(dest.iterdir()):
                if child.is_dir() and not child.is_symlink():
                    shutil.rmtree(child)
                else:
                    child.unlink()
        else:
            shutil.rmtree(dest, ignore_errors=True)
    shutil.copytree(src, dest, symlinks=True, dirs_exist_ok=True)


# The watch of a repro (POSIX). This process starts the repro as its child, in a process group that the repro leads
# (as before the watch: a group signal of the repro reaches only its own group, and os.setsid() in the repro fails).
# It writes the id of that group to a file, so the runner of hpflow can end the group after a time limit that ended
# this process. A thread reads a pipe whose other end only the runner of hpflow holds. The read ends when that runner
# stopped, and then the thread ends the group of the repro. The watch runs no code of the repro, so the repro cannot
# block it (the lock of the interpreter) or close its pipe. The watch ends the group at the time limit and writes
# `<group file>.limit`. argv: the pipe, the group file, the time limit, LC_CTYPE as JSON (null: not set), the
# command of the repro.
WATCHER = r'''
import json, os, signal, subprocess, sys, threading
fd, group_file, limit, ctype = int(sys.argv[1]), sys.argv[2], float(sys.argv[3]), json.loads(sys.argv[4])
# The locale coercion of this Python (a C locale) sets LC_CTYPE. The repro gets the value that hpflow gave, so it
# starts as it does with no watch (a C locale gives it the UTF-8 mode).
env = dict(os.environ)
if ctype is None:
    env.pop("LC_CTYPE", None)
else:
    env["LC_CTYPE"] = ctype
try:
    child = subprocess.Popen(sys.argv[5:], env=env, preexec_fn=os.setpgrp)
except OSError as e:
    sys.stderr.write(str(e))
    os._exit(127)
def end():
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except OSError:
        pass
# hpflow can remove the folder of the group file on a Ctrl-C while the repro starts. Then no one can end the group
# with that file, and the watch of the pipe does not run yet, so the watch ends the group itself.
try:
    with open(group_file + ".part", "w") as f:
        f.write(str(child.pid))
    os.replace(group_file + ".part", group_file)
except BaseException:
    end()
    raise
def watch():
    try:
        while os.read(fd, 1):
            pass
    except OSError:
        pass
    end()
    os._exit(137)
threading.Thread(target=watch, daemon=True).start()
try:
    code = child.wait(timeout=limit)
except subprocess.TimeoutExpired:
    # The group ends here, so no process of the repro holds the output pipes open after the time limit.
    end()
    child.wait()
    open(group_file + ".limit", "w").close()
    code = 0
# A child of the repro can still run in its group: it ends too, as run_group ends a group after its leader.
end()
os.unlink(group_file)
os._exit(code if code >= 0 else 128 - code)
'''


RUNNER = r'''
import sys
# The child runs without -I, as -I ignores PYTHONHASHSEED. So the current folder (the tree) that -c puts first is
# removed before any other import, as a module of the tree must not replace a module of the runner.
if sys.path and sys.path[0] == "":
    del sys.path[0]
# The modules of the interpreter start. The runner then imports more (json loads `token`, for example).
started = set(sys.modules)
import dis, inspect, os, re, json, threading, traceback
root, path, result_file, tree = sys.argv[1:5]
# Other import roots (the new source, for a run on the source before a change): a module that only they have is a
# module of the code too.
also = sys.argv[5:]
# The snippet and the code under test see the command line of `python <snippet>`, not the arguments of the runner:
# code that reads its command line (argparse) must not get them.
sys.argv = [path]
# From Python 3.10, code can read the command line of the interpreter in sys.orig_argv (to start itself again, for
# example), so it gets the same `python <snippet>`.
if hasattr(sys, "orig_argv"):
    sys.orig_argv = [sys.orig_argv[0], path]
sys.path.insert(0, root)
# The run folder of a worker has a copy of the audited source beside the repro: `project`, and `base` in a change
# review (see `prepare_folder`). A repro can put such a copy first on sys.path, in any form. The run checks `tree`, so
# an entry at or below a copy is read as the same entry below `tree`. Else the repro reads the old source on each tree,
# and the gate shows a fixed bug as open. A copy inside the tree is a folder of the project, so it stays.
tree = os.path.realpath(tree)
copies = [c for c in (os.path.join(os.path.realpath(os.path.dirname(path)), n) for n in ("project", "base"))
          if not (c + os.sep).startswith(os.path.join(tree, ""))]
def copy_hook(entry):
    full = os.path.realpath(entry) if isinstance(entry, str) else None
    for copy in copies if full else ():
        if full == copy or full.startswith(copy + os.sep):
            mapped = tree + full[len(copy):]
            for hook in sys.path_hooks:
                if hook is not copy_hook:
                    try:
                        return hook(mapped)
                    except ImportError:
                        pass
    raise ImportError("not a copy of the source beside the repro")
sys.path_hooks.insert(0, copy_hook)
sys.path_importer_cache.clear()
# A module that only the runner imported, and that the tree also has at its import root, must come from the tree
# for the snippet, as in `python <snippet>`. The runner keeps its own references.
for name in [n for n in sys.modules if n.split(".")[0] not in started]:
    top = name.split(".")[0]
    if os.path.isdir(os.path.join(root, top)) or os.path.isfile(os.path.join(root, top + ".py")):
        del sys.modules[name]
sys.dont_write_bytecode = True
# `python <snippet>` gives the file its path in `__file__`. `__name__` stays the one of exec: a `__main__` guard of
# the repro does not run, as before.
ns = {"__file__": path}
# A call whose arguments do not fit the function, for example a keyword that the code renamed, fails before the
# function runs, so the repro did not reach the code. The repro can catch that TypeError, so each one that reaches a
# frame of the snippet is kept, also through a decorator of the tree. Only the frames of the snippet are traced.
BINDING = re.compile(r"got an unexpected keyword argument|got multiple values for (keyword )?argument"
                     r"|missing \d+ required (positional|keyword-only) arguments?|missing required argument"
                     r"|takes (from \d+ to )?\d+ positional arguments? but \d+|takes no (keyword )?arguments"
                     r"|takes (exactly|at most|at least) \w+ (positional )?arguments?"
                     r"|positional-only arguments passed as keyword|is an invalid keyword argument for")
not_bound = []
not_imported = []
# Empty while the top level of the snippet runs: an error then came before run() was called.
called = []
# The __str__ of an exception of the code under test can fail, and the exception must still be the result.
def text_of(e):
    try:
        return str(e)
    except BaseException:
        return "<str() of the exception failed>"
# A module of the tree that does not compile, or that fails while its top level runs, stopped the import, so the
# repro did not reach the code. A syntax error of a text that the code parses has a name such as "<unknown>",
# not the absolute path of a module, and an error of a call of a function has no `<module>` frame of the tree.
def in_tree(name):
    return (isinstance(name, str) and os.path.isabs(name)
            and os.path.realpath(name).startswith(os.path.join(os.path.realpath(root), "")))
# A module that runs as `__main__` (`runpy`, as `python -m` runs it) is not imported: its error is an error of the
# code, as a `SystemExit` of a command is its result.
def failed_import(e, tb):
    names = [getattr(e, "filename", None)] if isinstance(e, SyntaxError) else []
    while tb is not None:
        if tb.tb_frame.f_code.co_name == "<module>" and tb.tb_frame.f_globals.get("__name__") != "__main__":
            names.append(tb.tb_frame.f_code.co_filename)
        tb = tb.tb_next
    for name in names:
        if in_tree(name):
            return name
    return None
# The import of a module or a name that the tree does not have fails with no frame of the tree. A module whose top
# package is in the tree belongs to the tree: a missing optional module of another project is not flagged.
def missing_module(e, tb):
    if not isinstance(e, ImportError):
        return None
    while tb is not None:
        if in_tree(tb.tb_frame.f_code.co_filename):
            return None
        tb = tb.tb_next
    top = (getattr(e, "name", None) or "").split(".")[0]
    for where in [root] + also:
        if top and (os.path.isdir(os.path.join(where, top)) or os.path.isfile(os.path.join(where, top + ".py"))):
            return os.path.join(root, top)
    return None
# The last entry of the traceback of a binding error is the frame that made the call, as the function did not
# start. When that frame is the snippet, the call of the snippet does not fit. When it is code of the tree that
# passes its own arguments on (`fn(*args, **kwargs)`, as a decorator does), the call of the snippet does not fit
# either. An explicit call in the code of the tree is an error of the code. Each other case counts as not bound.
def call_does_not_fit(tb):
    # A frame of the tree that takes `*args` or `**kwargs`, between the snippet and the failed call (a decorator).
    forwards = False
    while tb.tb_next is not None:
        tb = tb.tb_next
        if in_tree(tb.tb_frame.f_code.co_filename) and tb.tb_frame.f_code.co_flags & (inspect.CO_VARARGS | inspect.CO_VARKEYWORDS):
            forwards = True
    code = tb.tb_frame.f_code
    if code.co_filename == path or not in_tree(code.co_filename) or not 0 <= tb.tb_lasti < len(code.co_code):
        return True
    name = dis.opname[code.co_code[tb.tb_lasti]]
    if name == "CALL_FUNCTION_EX":
        # A star call passes on the arguments of the snippet (`fn(*args, **kwargs)`, as a decorator does, also through
        # a helper) only when a frame of the tree on the way takes such arguments. Else it is a call of the code with
        # its own values.
        return forwards
    return not (name.startswith(("CALL", "PRECALL")) and not name.startswith("CALL_INTRINSIC"))
def in_snippet(frame, event, arg):
    if event == "exception":
        if (not not_bound and isinstance(arg[1], TypeError) and BINDING.search(text_of(arg[1]))
                and call_does_not_fit(arg[2])):
            not_bound.append(text_of(arg[1])[:300])
        # The snippet can catch the error of an import, so it is kept when it reaches a frame of the snippet.
        # The frame of the snippet itself is not a module of the tree.
        if not not_imported:
            name = (failed_import(arg[1], arg[2].tb_next) or missing_module(arg[1], arg[2].tb_next)
                    or missing_attribute(arg[1], arg[2]))
            if name:
                not_imported.append(name)
    return in_snippet
# A name that the snippet reads from a module of the tree, and that the module does not have (`mod.helper` on a
# source before the change that added it). Only an error of the snippet frame itself: an AttributeError that the code
# raises in its own frame is an error of the code.
MISSING_ATTRIBUTE = re.compile(r"^module '([^']+)' has no attribute '")
def missing_attribute(e, tb):
    if not isinstance(e, AttributeError) or tb.tb_next is not None:
        return None
    # From Python 3.10 the error holds the object: a module, a class or an instance of a class of the tree (a method
    # that a commit renamed). Python 3.9 gives only the text, which names a module.
    obj = getattr(e, "obj", None)
    if obj is not None and not isinstance(obj, type(sys)):
        cls = obj if isinstance(obj, type) else type(obj)
        module = sys.modules.get(getattr(cls, "__module__", None) or "")
    else:
        m = MISSING_ATTRIBUTE.match(text_of(e))
        module = obj if obj is not None else (sys.modules.get(m.group(1)) if m else None)
    where = getattr(module, "__file__", None)
    return where if in_tree(where) else None
def trace(frame, event, arg):
    if frame.f_code.co_filename != path:
        return None
    # A repro can call run() at its own top level: run() ran then too.
    if event == "call" and frame.f_code.co_name == "run" and frame.f_back is not None and frame.f_back.f_code.co_filename == path:
        called.append(True)
    return in_snippet
try:
    # Python runs a file with a byte order mark, so the runner reads it the same way.
    code = compile(open(path, encoding="utf-8-sig").read(), path, "exec")
    # The top level of the snippet is traced too, as it can catch a failed import. A thread that the snippet starts
    # is traced too, as it can make and catch a call that does not fit.
    threading.settrace(trace)
    sys.settrace(trace)
    try:
        exec(code, ns)
        has_run = "run" in ns
        called.append(True)
        out = ns["run"]() if has_run else None
    finally:
        sys.settrace(None)
        threading.settrace(None)
    # A marker of the runner has a space, so no class name of an exception is equal to it.
    result = ({"ok": True, "result": out if isinstance(out, str) else repr(out)} if has_run
              else {"ok": False, "error": "no run", "message": "the repro file defines no run() function"})
except BaseException as e:
    result = {"ok": False, "error": type(e).__name__, "message": text_of(e)[:300],
              "where": traceback.format_exc().split("\n")[-4:-1]}
    if not called:
        result["before_run"] = True
    # A failed import below a function of the tree (a lazy import in the code under test) is not a failed import of
    # the repro: the repro reached the code.
    # Only a frame of the tree before the first module frame of the tree: a function that the top level of the failing
    # module calls (`X = _load()`) is a part of its import.
    tb = e.__traceback__
    while tb is not None:
        if in_tree(tb.tb_frame.f_code.co_filename):
            if tb.tb_frame.f_code.co_name != "<module>":
                result["in_code"] = True
            break
        tb = tb.tb_next
    name = failed_import(e, e.__traceback__)
    if name:
        result["not_imported"] = name
    elif isinstance(e, ImportError):
        # An import error with no frame of the tree is one of the snippet's own import, as of a missing name. One
        # that a function of the tree raised came after the import, so it is not flagged.
        tb = e.__traceback__
        while tb is not None and (tb.tb_frame.f_code.co_filename == path or not in_tree(tb.tb_frame.f_code.co_filename)):
            tb = tb.tb_next
        if tb is None:
            result["not_imported"] = path
# A failed import that the repro caught is kept also when the run ended with another error: the repro did not reach
# the code.
if not_imported and not result.get("not_imported"):
    result["not_imported"] = not_imported[0]
if not_bound:
    result["not_bound"] = not_bound[0]
with open(result_file, "w", encoding="utf-8") as handle:
    json.dump(result, handle)
'''

# The folder in the folder of a worker where it runs its repros (`hpflow.blood repro`). A build can take 100 MB.
WORKER_TRY = ".hpflow-try"
MISSING = ("ImportError", "AttributeError", "ModuleNotFoundError", "NameError")
# A repro with one of these results did not run to an answer, so it says nothing about the code.
NO_ANSWER = ("time limit", "no output", "no run") + MISSING


# Seconds that run_group waits after the time limit of a repro for its watch to end.
WATCH_MARGIN = 30


def end_group(group_file: Path) -> None:
    """End the process group that the file `group_file` of WATCHER names, if the file is there."""
    try:
        os.killpg(int(group_file.read_text(encoding="utf-8")), signal.SIGKILL)
    except (OSError, ValueError):
        pass


def run_snippet(tree: Path, snippet: Path, home: Path, python: str, timeout: float = 60,
                import_root: str = "", also: Sequence[Path] = ()) -> Dict[str, Any]:
    """Run `run()` of a snippet file with `tree` first on the import path. A separate process, no bytecode.

    `python`: the Python of the project (see `project_python`). RUNNER must run on each Python 3 that a project can
    have, so it uses no new syntax.

    `import_root`: the folder inside `tree` that holds the top-level package, for example `src`.
    `also`: other import roots. A failed import of a module that only one of them has counts as a failed import of
    the code (the base run of a change review, for a module that the change added).
    The child writes its result to a file of its own. So text that the snippet or the code under test prints
    is not read as the result.

    A limit: the watch ends the process group of the repro, not a process that the repro started in a session or
    group of its own. Such a process can stay after the run and write in the tree."""
    home.mkdir(parents=True, exist_ok=True)
    # The watch of the child (POSIX, see WATCHER): when this process stops (a kill at the time limit of a fix check),
    # the pipe ends and the watch ends the process group of the repro: nothing then runs in the slot after its lock is
    # free. Windows has no `pass_fds`.
    watch = None if WINDOWS else os.pipe()
    try:
        with tempfile.TemporaryDirectory(prefix="hpflow-repro-") as tmp:
            result_file = Path(tmp) / "result.json"
            # The child runs in `tree`, so each path that it gets is absolute.
            # -s instead of -I: the environment is the small one of snippet_env, and its hash seed must take effect.
            cmd = [python, "-s", "-c", RUNNER, str((tree / import_root).resolve()), str(snippet.resolve()),
                   str(result_file), str(tree.resolve()), *(str(Path(a).resolve()) for a in also)]
            group_file = Path(tmp) / "group"
            env = snippet_env(home)
            if watch:
                cmd = [python, "-I", "-c", WATCHER, str(watch[0]), str(group_file), str(timeout),
                       json.dumps(env.get("LC_CTYPE")), *cmd]
            try:
                # The watch keeps the time limit. The limit of run_group is a second one, for a watch that hangs.
                code, _, err = run_group(cmd, tree, timeout + WATCH_MARGIN if watch else timeout,
                                         env=env, pass_fds=watch[:1] if watch else ())
            finally:
                # The file stays only when the watch did not end the group itself: the second limit ended the watch.
                if watch:
                    end_group(group_file)
            if watch and Path(str(group_file) + ".limit").exists():
                code = None
            try:
                result = clean_text(json.loads(result_file.read_text(encoding="utf-8")))
            except (OSError, ValueError):
                result = None
    finally:
        for fd in watch or ():
            os.close(fd)
    # A thread that is not a daemon can keep the interpreter alive after run() returned and its result was written.
    if code is None and not (isinstance(result, dict) and isinstance(result.get("ok"), bool)):
        # The markers of the runner have a space, so no class name of an exception (socket.timeout) is equal to one.
        return {"ok": False, "error": "time limit", "message": f"run() did not return in {timeout} seconds"}
    if not isinstance(result, dict) or not isinstance(result.get("ok"), bool):
        # The process ended before it wrote a result: the snippet or the code under test stopped the interpreter.
        return {"ok": False, "error": "no output", "message": err[-300:]}
    return result


def run_repro(tree: Path, snippet: Path, home: Path, python: str, timeout: float = 60, import_root: str = "",
              also: Sequence[Path] = (), file: Optional[str] = None, repo: Optional[Path] = None) -> Dict[str, Any]:
    """Run a repro with one result form for each language: the language whose repro suffix the snippet has (a `.rs`
    repro runs as a test of the crate of `file`), else Python (`run_snippet`)."""
    from . import lang
    language = next((x for x in lang.LANGUAGES.values() if x.repro_suffix == snippet.suffix), lang.named(None))
    return language.run_repro(tree, snippet, file, home, python, timeout, import_root, also, repo)


# The flags of a run that did not reach the code (see RUNNER).
RUN_FLAGS = ("not_bound", "not_imported")


def decode_source(data: bytes) -> str:
    """The text of Python source bytes, decoded as Python decodes a file: with the encoding of a PEP 263 line or of
    a byte order mark, else UTF-8. The line ends stay as they are, so the line numbers are those of git."""
    try:
        # Lines as Python splits them: tokenize splits only at LF, so a file with CR line ends would be one line, and
        # an encoding text far below the first two lines would count.
        lines = iter(data.splitlines(True))
        encoding, _ = tokenize.detect_encoding(lambda: next(lines, b""))
        return data.decode(encoding, errors="replace")
    except (SyntaxError, LookupError, ValueError):
        # No encoding line, or one that names no codec or a codec that does not decode (`undefined`).
        return data.decode("utf-8", errors="replace")


def disk_spelling(root: Path, rel: Union[str, Path]) -> Path:
    """`rel` below `root` in the spelling of the entries on disk. On a file system that ignores case, `tests` finds a
    folder `Tests`, and git and the write scope use the spelling on disk. A part that does not exist stays."""
    out = Path()
    for part in Path(rel).parts:
        try:
            names = os.listdir(root / out) if (root / out / part).exists() else []
        except OSError:
            names = []
        same = [n for n in names if n == part] or [n for n in names if n.lower() == part.lower()]
        out /= same[0] if len(same) == 1 or (same and same[0] == part) else part
    return out


def run_flags(got: Dict[str, Any]) -> List[str]:
    """The names of RUN_FLAGS that the run `got` has. They are kept with the result of the run, as `repro_state`
    needs them."""
    return [k for k in RUN_FLAGS if got.get(k)]


def repro_state(got: Dict[str, Any], result_before: str, flags_before: Optional[Sequence[str]] = ()) -> str:
    """What a repro says about the code after a change. `got` is the result of `run_snippet` on the new code, and
    `result_before` is what `run()` gave on the code under audit.

    "same": the old result, so the bug is there. "new": another result, or an exception of the code under test.
    "unknown": the repro did not run to an answer (a timeout, a name that the new code does not have, or no
    result, a module of the code that does not import, a call whose arguments do not fit the new code, or an error
    of the top level of the repro before run()), so it does not show that the bug is closed.

    `flags_before`: the `run_flags` of the run on the code under audit. The old result can be a caught exception
    class, so the same result after a call that no longer fits, or an import that now fails, did not reach the code.
    A caller that leaves it out states that the audit run had no flags. A record of an older hpflow has no flags,
    so its None keeps the older rule: the same result is "same"."""
    if got.get("ok"):
        result = got.get("result")
        if result == result_before:
            return "unknown" if flags_before is not None and set(run_flags(got)) - set(flags_before) else "same"
        # A repro that catches an exception and returns its class name can return the import error of a removed name.
        missing = result in [q + n + q for n in MISSING for q in ("", "'", '"')]
        return "unknown" if missing or got.get("not_bound") or got.get("not_imported") else "new"
    # An error of the top level of the repro file came before run() was called, so it says nothing about the code.
    if got.get("not_imported") or got.get("not_bound") or got.get("before_run"):
        return "unknown"
    # An AttributeError, a NameError or an import error that a function of the tree raised is an answer of the code
    # under test (`in_code`). The same error from the repro itself says nothing about the code.
    if got.get("error") in MISSING and got.get("in_code"):
        return "new"
    return "unknown" if got.get("error") in NO_ANSWER else "new"


def apply_cost_rule(steps: List[Dict[str, Any]]) -> Optional[Dict[str, float]]:
    """Set `cost_usd` of each visit and return the cost of each node, or None when a cost is unknown.

    The provider tool reports the cost of a resumed session as the total of the session so far.
    So the cost of a node is the largest value of its visits, and the cost of one visit is the
    difference from the visit before it. A visit that ran a job and has no reported cost makes the
    total unknown: 0 would be a false number.
    """
    node_cost: Dict[str, float] = {}
    unknown = False
    for s in steps:
        if "reported_usd" not in s:
            continue
        reported = s["reported_usd"]
        if reported is None:
            s["cost_usd"] = None
            unknown = True
            continue
        before = node_cost.get(s["node"], 0.0)
        s["cost_usd"] = round(max(0.0, reported - before), 6)
        node_cost[s["node"]] = max(before, reported)
    return None if unknown else {k: round(v, 6) for k, v in node_cost.items()}


def is_test_file(path: str) -> bool:
    """True for a file that holds only tests (see `lang.is_test_path`)."""
    from .lang import is_test_path
    return is_test_path(Path(path).as_posix())
