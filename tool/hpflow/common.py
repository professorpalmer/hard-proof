"""Shared parts of hpflow: files, hashes, shell calls, the repro runner and the cost rule."""
from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Sequence, Tuple, Union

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
    unchanged code compares equal."""
    env = {"HOME": str(home), "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0"}
    if WINDOWS:
        root = os.environ.get("SYSTEMROOT", r"C:\Windows")
        env.update(SYSTEMROOT=root, PATH=os.pathsep.join([os.path.join(root, "System32"), root]),
                   USERPROFILE=str(home), PYTHONUTF8="1")
    else:
        env["PATH"] = "/usr/bin:/bin"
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
        path = str(venv) if venv else sys.executable
    else:
        found = shutil.which(python)
        if not found:
            raise UsageError(f"--python {python}: no such program")
        path = os.path.abspath(found)
    try:
        p = subprocess.run([path, "-I", "-c", "import sys; print(sys.version_info[0])"], capture_output=True,
                           text=True, timeout=60)
        major = p.stdout.strip() if p.returncode == 0 else ""
    except (OSError, subprocess.SubprocessError):
        major = ""
    if major != "3":
        raise UsageError(f"the Python {path} does not run or is not Python 3: give --python")
    return path


class StepError(Exception):
    """A step that failed. Exit code 1."""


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
              exact: bool = False) -> Tuple[Optional[int], str, str]:
    """Run a command in its own process group. At the timeout the whole group ends.

    `stdin` is the text on the standard input; with None the input is empty.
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
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, **group)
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


def copy_tree(src: Path, dest: Path) -> None:
    """Copy a folder. On macOS `cp -Rc` makes a clone, which is fast and uses no space."""
    if sys.platform == "darwin" and not dest.exists():
        code, _ = sh(["cp", "-Rc", str(src), str(dest)])
        if code == 0:
            return
        shutil.rmtree(dest, ignore_errors=True)
    shutil.copytree(src, dest, dirs_exist_ok=True)


RUNNER = r'''
import sys
# The child runs without -I, as -I ignores PYTHONHASHSEED. So the current folder (the tree) that -c puts first is
# removed before any other import, as a module of the tree must not replace a module of the runner.
if sys.path and sys.path[0] == "":
    del sys.path[0]
import dis, os, re, json, traceback
root, path, result_file = sys.argv[1:4]
sys.path.insert(0, root)
sys.dont_write_bytecode = True
ns = {}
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
def failed_import(e, tb):
    names = [getattr(e, "filename", None)] if isinstance(e, SyntaxError) else []
    while tb is not None:
        if tb.tb_frame.f_code.co_name == "<module>":
            names.append(tb.tb_frame.f_code.co_filename)
        tb = tb.tb_next
    for name in names:
        if in_tree(name):
            return name
    return None
# The last entry of the traceback of a binding error is the frame that made the call, as the function did not
# start. When that frame is the snippet, the call of the snippet does not fit. When it is code of the tree that
# passes its own arguments on (`fn(*args, **kwargs)`, as a decorator does), the call of the snippet does not fit
# either. An explicit call in the code of the tree is an error of the code. Each other case counts as not bound.
def call_does_not_fit(tb):
    while tb.tb_next is not None:
        tb = tb.tb_next
    code = tb.tb_frame.f_code
    if code.co_filename == path or not in_tree(code.co_filename) or not 0 <= tb.tb_lasti < len(code.co_code):
        return True
    name = dis.opname[code.co_code[tb.tb_lasti]]
    return not (name.startswith(("CALL", "PRECALL")) and name != "CALL_FUNCTION_EX"
                and not name.startswith("CALL_INTRINSIC"))
def in_snippet(frame, event, arg):
    if event == "exception":
        if (not not_bound and isinstance(arg[1], TypeError) and BINDING.search(text_of(arg[1]))
                and call_does_not_fit(arg[2])):
            not_bound.append(text_of(arg[1])[:300])
        # The snippet can catch the error of an import, so it is kept when it reaches a frame of the snippet.
        # The frame of the snippet itself is not a module of the tree.
        if not not_imported:
            name = failed_import(arg[1], arg[2].tb_next)
            if name:
                not_imported.append(name)
    return in_snippet
def trace(frame, event, arg):
    return in_snippet if frame.f_code.co_filename == path else None
try:
    # Python runs a file with a byte order mark, so the runner reads it the same way.
    code = compile(open(path, encoding="utf-8-sig").read(), path, "exec")
    # The top level of the snippet is traced too, as it can catch a failed import.
    sys.settrace(trace)
    try:
        exec(code, ns)
        has_run = "run" in ns
        out = ns["run"]() if has_run else None
    finally:
        sys.settrace(None)
    # A marker of the runner has a space, so no class name of an exception is equal to it.
    result = ({"ok": True, "result": out if isinstance(out, str) else repr(out)} if has_run
              else {"ok": False, "error": "no run", "message": "the repro file defines no run() function"})
except BaseException as e:
    result = {"ok": False, "error": type(e).__name__, "message": text_of(e)[:300],
              "where": traceback.format_exc().split("\n")[-4:-1]}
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
if result["ok"] and not_imported:
    result["not_imported"] = not_imported[0]
if not_bound:
    result["not_bound"] = not_bound[0]
with open(result_file, "w", encoding="utf-8") as handle:
    json.dump(result, handle)
'''

MISSING = ("ImportError", "AttributeError", "ModuleNotFoundError", "NameError")
# A repro with one of these results did not run to an answer, so it says nothing about the code.
NO_ANSWER = ("time limit", "no output", "no run") + MISSING


def run_snippet(tree: Path, snippet: Path, home: Path, python: str, timeout: float = 60,
                import_root: str = "") -> Dict[str, Any]:
    """Run `run()` of a snippet file with `tree` first on the import path. A separate process, no bytecode.

    `python`: the Python of the project (see `project_python`). RUNNER must run on each Python 3 that a project can
    have, so it uses no new syntax.

    `import_root`: the folder inside `tree` that holds the top-level package, for example `src`.
    The child writes its result to a file of its own. So text that the snippet or the code under test prints
    is not read as the result."""
    home.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="hpflow-repro-") as tmp:
        result_file = Path(tmp) / "result.json"
        # The child runs in `tree`, so each path that it gets is absolute.
        # -s instead of -I: the environment is the small one of snippet_env, and its hash seed must take effect.
        code, _, err = run_group([python, "-s", "-c", RUNNER, str((tree / import_root).resolve()),
                                  str(snippet.resolve()), str(result_file)], tree, timeout, env=snippet_env(home))
        try:
            result = clean_text(json.loads(result_file.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            result = None
    # A thread that is not a daemon can keep the interpreter alive after run() returned and its result was written.
    if code is None and not (isinstance(result, dict) and isinstance(result.get("ok"), bool)):
        # The markers of the runner have a space, so no class name of an exception (socket.timeout) is equal to one.
        return {"ok": False, "error": "time limit", "message": f"run() did not return in {timeout} seconds"}
    if not isinstance(result, dict) or not isinstance(result.get("ok"), bool):
        # The process ended before it wrote a result: the snippet or the code under test stopped the interpreter.
        return {"ok": False, "error": "no output", "message": err[-300:]}
    return result


def snapshot_result(result: str, tree: Path, src: Path, expected: Optional[str] = None) -> str:
    """`result` with each path of `tree` written as the same path of the audit snapshot `src`.

    `result_now` was recorded in the snapshot, so a path of another tree in a result is that path, not a new
    result. The path is mapped in each form of `path_forms`.

    When `tree` has no character that repr() escapes and `src` has one, several forms of `tree` are one text, and
    the text does not tell a path that a repr() quoted from one that a message quoted by hand. So the quotes around
    each place of the path also give a mapping, and it is taken only when it gives `expected`, the stored result.

    The limit: a text can have quotes that no rule reads (two stray apostrophes around a path). When no reading
    gives `expected`, the result is the plain mapping. The gate and the fix check then read a new result, find that
    the snapshot does not give the stored result, and do not close the bug. A text that is not read never closes one."""
    forms, targets = path_forms(tree), path_forms(src)
    plain = result
    for x, y in zip(forms, targets):
        plain = plain.replace(x, y)
    if expected is None or plain == expected:
        return plain

    def mapped(text: str, pick: Iterator[str], options: List[List[str]]) -> str:
        for i, x in enumerate(forms):
            same = [j for j, f in enumerate(forms) if f == x]
            if len({targets[j] for j in same}) == 1 or not x:
                text = text.replace(x, targets[i])
                continue
            spans = [m.span() for m in re.finditer(re.escape(x), text)]
            parts, last = [], 0
            for (start, end), kind in zip(spans, quoted_kinds(text, spans)):
                # Each text of `path_forms` gives 5 forms: as text, in repr with `"`, with `'`, in bytes with `"`, `'`.
                guess = next((targets[j] for j in same if j >= 2 and (j - 2) % 5 == kind), targets[i])
                parts += [text[last:start], next(pick, guess)]
                options.append(sorted({targets[j] for j in same}))
                last = end
            text = "".join(parts) + text[last:]
        return text

    def requoted(text: str, pick: Iterator[str], options: List[List[str]]) -> str:
        # Each literal is mapped alone, as the path of `src` can hold its quote, and then gets the quote that repr()
        # gives its text. The literals are found by the rule of `quoted_kinds`.
        parts, last = [], 0
        for m in re.finditer(r"(?<![^\W_])[bB]?" + LITERAL.pattern, text, flags=re.S):
            parts.append(mapped(text[last:m.start()], pick, options))
            head = m.group()[:m.start("q") - m.start() + 1]
            body = mapped(m.group(), pick, options)[len(head):-1]
            if body != m.group("body"):
                body = re.sub(r"\\(.)", lambda e: e.group(1) if e.group(1) in "'\"" else e.group(), body, flags=re.S)
                q = '"' if "'" in body and '"' not in body else "'"
                head, body = head[:-1] + q, body.replace("'", "\\'") if q == "'" else body
            parts.append(head + body + head[-1])
            last = m.end()
        return "".join(parts) + mapped(text[last:], pick, options)

    # A text with a stray apostrophe is ambiguous, so when the reading of `quoted_kinds` does not give `expected`,
    # each combination of the targets of the places is tried, if there are at most 4096.
    ways = []
    for way in (mapped, requoted):
        options: List[List[str]] = []
        if way(result, iter(()), options) == expected:
            return expected
        ways.append((way, options))
    for way, options in ways:
        if math.prod(len(o) for o in options) <= 4096:
            for pick in itertools.product(*options):
                if way(result, iter(pick), []) == expected:
                    return expected
    return plain


# A literal from its opening quote to its closing quote. As a quote after a letter or a digit opens no literal, a
# quote before one closes none ("isn't"). A quote after a space, an opening bracket or one of `=:,` could open a
# literal too (`path='...'`), so it closes one only before a delimiter, and not when it opens a literal of one
# character (' ' or '.'). So a stray apostrophe ("the '90s") opens no literal.
LITERAL = re.compile(r"""(?P<q>['"])(?P<body>(?:(?!(?P=q))[^\\]|\\.)*)(?:(?<![\s(\[{=:,])(?P=q)(?![^\W_])"""
                     r"""|(?P=q)(?![^\s,.;:!?)\]}>'"])(?![^\\,](?P=q)(?![^\W_])))""", re.S)


def quoted_kinds(text: str, spans: List[Tuple[int, int]]) -> List[int]:
    """The kind of the literal that holds each span of `text`, in one pass: 0 for none, 1 and 2 for a text in `"`
    and in `'`, 3 and 4 for bytes in `"` and in `'`. A quote after a letter or a digit (an apostrophe in a word)
    opens no literal, and repr() puts a text in `"` only when it holds an apostrophe."""
    kinds: List[int] = []
    quote, i, opened = "", 0, 0
    # Whether the literal in `"` that opened at a place holds an apostrophe, so a literal is read once.
    has_apostrophe: Dict[int, bool] = {}
    for start, end in spans:
        while i < start:
            c = text[i]
            if quote and c == "\\":
                i += 1
            elif quote and c == quote:
                quote = ""
            elif not quote and c in "'\"" and (i == 0 or not text[i - 1].isalnum() or (
                    text[i - 1] in "bB" and (i == 1 or not text[i - 2].isalnum()))) and LITERAL.match(text, i):
                quote, opened = c, i
            i += 1
        data = opened > 0 and text[opened - 1] in "bB"
        if not quote:
            kinds.append(0)
        elif quote == '"':
            if opened not in has_apostrophe:
                close = text.find('"', end)
                has_apostrophe[opened] = "'" in text[opened:close if close >= 0 else len(text)]
            kinds.append((3 if data else 1) if has_apostrophe[opened] else 0)
        else:
            kinds.append(4 if data else 2)
    return kinds


def path_forms(path: Path) -> List[str]:
    """The forms in which a result can hold `path`: as text, in repr form and with slashes. repr() doubles a
    backslash and escapes a character such as a no-break space, and the repr of a list or a tuple holds the repr of
    each text in it. The repr of a text with both quote characters escapes an apostrophe, and the repr of bytes
    (the runner keeps it for a bytes result) escapes each byte that is not ASCII. Each repr form is made for the
    text with slashes too, as on Windows that is another text."""
    here = path.resolve()
    forms = [str(here), str(here).replace("\\", "\\\\")]
    for text in (str(here), here.as_posix()):
        data = os.fsencode(text)
        forms += [text, repr(text)[1:-1], repr(text + '"')[1:-2], repr(data)[2:-1], repr(data + b'"')[2:-2]]
    return forms


# The flags of a run that did not reach the code (see RUNNER).
RUN_FLAGS = ("not_bound", "not_imported")


def run_flags(got: Dict[str, Any]) -> List[str]:
    """The names of RUN_FLAGS that the run `got` has. They are kept with the result of the run, as `repro_state`
    needs them."""
    return [k for k in RUN_FLAGS if got.get(k)]


def repro_state(got: Dict[str, Any], result_before: str, flags_before: Optional[Sequence[str]] = ()) -> str:
    """What a repro says about the code after a change. `got` is the result of `run_snippet` on the new code, and
    `result_before` is what `run()` gave on the code under audit.

    "same": the old result, so the bug is there. "new": another result, or an exception of the code under test.
    "unknown": the repro did not run to an answer (a timeout, a name that the new code does not have, or no
    result, a module of the code that does not import, or a call whose arguments do not fit the new code), so it does
    not show that the bug is closed.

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
    return "unknown" if got.get("error") in NO_ANSWER or got.get("not_imported") or got.get("not_bound") else "new"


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
    parts = Path(path).parts
    name = parts[-1] if parts else path
    return (any(p in ("tests", "test", "testing") for p in parts[:-1]) or name.startswith("test_")
            or name.endswith("_test.py") or name == "conftest.py")
