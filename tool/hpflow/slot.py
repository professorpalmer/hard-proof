"""The one fixed path of each repro run: `<out>/src`, the slot.

A repro result can hold the path of the code that it ran. Each stored result was recorded with the code at
`<out>/src`, so each later run puts the tree under test at that path too: a snapshot of the audited commit, the
`--ref` tree of the gate, a fix worktree or the tree before a change. Then two results are compared as plain text.

The layout of an audit folder:

- `<out>/snapshot`: the snapshot of the audited commit. Nothing moves it after `init`, so a reader needs no lock.
- `<out>/src`: the slot. It holds the snapshot, or for the time of a run another tree. Its entries are replaced,
  and the folder itself stays: the sandbox of a Codex fix worker lets the worker write in the folder, not remove it.
- `<out>/slot/holds.json`: what the slot holds (`holds`: `"snapshot"`, the path of another tree, or null while it
  changes), whether the audit folder had a snapshot (`snapshot`), and a stamp of the entries of the slot when it got
  the snapshot (`stamp`).
- `<out>/slot/lock`: the lock of the slot. Each run holds it alone, so a run that writes in the slot cannot change
  the tree of another run. The system releases it when its holder stops, so a holder that finds a slot that does not
  hold the snapshot knows that the last holder stopped before it put the snapshot back. `settle` puts it back, and a
  second call changes nothing.

A repro, or the code that it calls, can write in the slot. Then the stamp of the slot is not the stored one, and the
next hold fills the slot again from the snapshot.

A folder that a process holds open cannot be removed on Windows, so a removal there is tried again for some seconds.

An audit folder of hpflow 0.7 or older has the snapshot only in `<out>/src`, where its repros could change it. The
first call writes `<out>/snapshot` from the audited commit, under the lock, and copies the slot only when git cannot
write that commit. A lost snapshot is written again from the audited commit. An audit folder that never had a
snapshot does not get one: there a run on another tree leaves the slot empty.
"""
from __future__ import annotations

import contextlib
import hashlib
import os
import shutil
import stat
import sys
import tempfile
import threading
import time
from pathlib import Path, PurePosixPath
from typing import Any, Callable, Dict, Iterator, List, Optional, Tuple

from .common import WINDOWS, UsageError, copy_tree, read_json, write_commit, write_json

SLOT = "src"
SNAPSHOT = "snapshot"
# The marker of an `init` that writes a new snapshot. It stays until the new audit.json is written: while it is there,
# the snapshot and audit.json can name two commits.
INIT_MARK = SNAPSHOT + ".incomplete"
# The folder of the marker and the lock. A fix worker that runs the check needs write access to it and to the slot.
STATE = "slot"
MARK = STATE + "/holds.json"
LOCK = STATE + "/lock"
# The lock of `init`: from the read of the old audit.json to the write of the new one, so two `init` runs of one audit
# folder do not share the marker of an incomplete `init`.
INIT_LOCK = STATE + "/init.lock"
# The HOME of each repro run. A hold empties it, so a run cannot read what an earlier run wrote there (the runs on
# the new source before the run on the base, in a change review).
HOME = "home"
# The value of the marker when the slot holds the snapshot.
HOLDS_SNAPSHOT = "snapshot"
# On Windows a process that just ended can hold a folder open for a short time.
REMOVE_TRIES = 40 if WINDOWS else 1
REMOVE_WAIT = 0.25
OPEN = stat.S_IRWXU


# The descriptors of the locks that this thread holds (see `held_fds`).
_held = threading.local()


def held_fds() -> Tuple[int, ...]:
    """The file descriptors of the locks that this thread holds now. A child that copies into the slot gets them, so
    the lock stays held while the child lives, also when this process stopped."""
    return tuple(getattr(_held, "fds", ()))


@contextlib.contextmanager
def file_lock(path: Path, wait: bool = True) -> Iterator[bool]:
    """Hold the lock file `path` alone until the block ends, across threads and processes. The block gets True.

    `wait` False: when another holder has the lock, the block gets False at once and holds nothing.

    Each hold opens the file again. A lock of `flock` and of `msvcrt.locking` belongs to one open file, so two
    threads of one process wait for each other as two processes do."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(path), os.O_RDWR | os.O_CREAT, 0o666)
    got = False
    try:
        if WINDOWS:
            import msvcrt
            while True:
                os.lseek(fd, 0, os.SEEK_SET)
                try:
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)  # type: ignore[attr-defined]
                    got = True
                    break
                except OSError:
                    if not wait:
                        break
                    time.sleep(0.05)
        else:
            import fcntl
            try:
                fcntl.flock(fd, fcntl.LOCK_EX if wait else fcntl.LOCK_EX | fcntl.LOCK_NB)
                got = True
            except BlockingIOError:
                pass
        if got:
            _held.fds = held_fds() + (fd,)
        yield got
    finally:
        if got:
            _held.fds = tuple(f for f in held_fds() if f != fd)
        if WINDOWS and got:
            import msvcrt
            os.lseek(fd, 0, os.SEEK_SET)
            try:
                msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)  # type: ignore[attr-defined]
            except OSError:
                pass
        # Closing the file releases a lock of `flock`.
        os.close(fd)


def _record(out: Path) -> Dict[str, Any]:
    record = read_json(out / MARK)
    return record if isinstance(record, dict) else {}


def holds(out: Path) -> Optional[str]:
    """What the slot holds, as the marker says. None while it changes, and with no marker (hpflow 0.7 or older)."""
    value = _record(out).get("holds")
    return value if isinstance(value, str) else None


def mark(out: Path, value: Optional[str], stamp: Optional[str] = None) -> None:
    """Write the marker. It keeps the record that the audit folder had a snapshot. A folder of hpflow 0.7 or older
    (no marker yet) has its snapshot in the slot, or lost it in a killed `init` that left `src.incomplete`."""
    legacy = not (out / MARK).exists()
    had = ((out / SNAPSHOT).is_dir() or _record(out).get("snapshot") is True
           or (legacy and ((out / SLOT).is_dir() or (out / "src.incomplete").exists())))
    write_json(out / MARK, {"holds": value, "snapshot": had, "stamp": stamp})


def _ctime(st: os.stat_result) -> int:
    """The inode change time on POSIX. A write that puts the modification time back still changes it. On Windows
    st_ctime is the creation time, so it adds nothing there."""
    return 0 if WINDOWS else st.st_ctime_ns


def stamp(path: Path) -> str:
    """A digest of the names, kinds, sizes and change times of the entries below the folder `path`. On POSIX the
    inode change time is in it too. A write in the folder changes it. A link is not followed."""
    h = hashlib.sha256()
    for top, dirs, files in os.walk(path):
        dirs.sort()
        for name in sorted(dirs + files):
            full = os.path.join(top, name)
            st = os.lstat(full)
            h.update(f"{os.path.relpath(full, path)}\0{st.st_mode}\0{st.st_size}\0{st.st_mtime_ns}\0{_ctime(st)}\n"
                     .encode("utf-8", "surrogateescape"))
    st = os.stat(path)
    h.update(f".\0{st.st_mode}\0{st.st_mtime_ns}\0{_ctime(st)}\n".encode("utf-8"))
    return h.hexdigest()


def clean(out: Path) -> bool:
    """True when the slot holds the snapshot as it got it: no run wrote in it after."""
    record = _record(out)
    slot = out / SLOT
    if record.get("holds") != HOLDS_SNAPSHOT or not slot.is_dir() or slot.is_symlink():
        return False
    try:
        return record.get("stamp") == stamp(slot)
    except OSError:
        # A run can take the permissions of a folder in the slot. The fill gives them back.
        return False


# The mode of a new folder: 0o777 less the umask. The umask is read once, at import, as a read changes it for a moment.
_UMASK = os.umask(0)
os.umask(_UMASK)
FOLDER_MODE = 0o777 & ~_UMASK


def _open_up(path: Path, files: bool = False) -> None:
    """Give the owner the permissions to list and change each folder below `path`, and `path` itself. A repro can
    take them, and then the entries cannot be removed. A link is not followed. A permission that cannot be given
    makes the removal fail later, with its own error. `files`: also give the owner the read permission of each
    file, for a copy."""
    def own(entry: str) -> None:
        try:
            if not os.path.islink(entry) and not os.access(entry, os.R_OK | os.W_OK | os.X_OK):
                os.chmod(entry, os.stat(entry).st_mode | OPEN)
        except OSError:
            # A path longer than PATH_MAX, or a mode that cannot change: the removal decides if the tree can go.
            pass
    own(str(path))
    for top, dirs, names in os.walk(path):
        for name in dirs:
            own(os.path.join(top, name))
        for name in names if files else ():
            entry = os.path.join(top, name)
            try:
                if not os.path.islink(entry) and not os.access(entry, os.R_OK):
                    os.chmod(entry, os.stat(entry).st_mode | stat.S_IRUSR)
            except OSError:
                pass


def _read_only(func: Callable[..., Any], path: str, exc: Any) -> None:
    # A read-only file on Windows cannot be removed: one more try after it gets the write permission. Each other
    # error stops the removal, so `remove` can try again.
    if func in (os.unlink, os.remove, os.rmdir) and os.path.lexists(path) and not os.path.islink(path):
        os.chmod(path, stat.S_IWRITE | stat.S_IREAD | (OPEN if func is os.rmdir else 0))
        func(path)
        return
    raise exc[1] if isinstance(exc, tuple) else exc


def remove(path: Path) -> None:
    """Remove `path` (a folder, a file or a link), also with entries that have no permissions. On Windows it is
    tried again for some seconds."""
    for attempt in range(REMOVE_TRIES):
        if not os.path.lexists(path):
            return
        try:
            if path.is_symlink() or not path.is_dir():
                try:
                    path.unlink()
                except PermissionError:
                    if not WINDOWS:
                        raise
                    os.chmod(path, stat.S_IWRITE | stat.S_IREAD)
                    path.unlink()
            else:
                _open_up(path)
                if sys.version_info >= (3, 12):
                    shutil.rmtree(path, onexc=_read_only)
                else:
                    shutil.rmtree(path, onerror=_read_only)
            return
        except OSError:
            if attempt == REMOVE_TRIES - 1:
                raise
            time.sleep(REMOVE_WAIT)


def _empty(path: Path) -> None:
    """Make `path` an empty folder with the mode of a new folder. A folder that is there stays, and only its entries
    are removed: a repro can change its mode, and the next run must not read that mode."""
    if os.path.lexists(path) and (path.is_symlink() or not path.is_dir()):
        remove(path)
    path.mkdir(parents=True, exist_ok=True)
    _open_up(path)
    for child in list(path.iterdir()):
        remove(child)
    os.chmod(path, FOLDER_MODE)


def _copy(tree: Path, dest: Path, paths: Optional[List[str]]) -> None:
    """Copy `tree` to `dest`, a new or an empty folder. With `paths`, only those paths of `tree` (a path it does not
    have is left out)."""
    # A path below another listed path is in the copy of that path already. A second copy into an existing folder
    # cannot use the clone of macOS, so each tree is copied once. The path `.` is the whole tree.
    parts = sorted({PurePosixPath(p).parts for p in paths}) if paths is not None else [()]
    if () in parts:
        copy_tree(tree, dest, held_fds())
        return
    dest.mkdir(parents=True, exist_ok=True)
    kept = [p for i, p in enumerate(parts) if not any(p[:len(q)] == q for q in parts[:i])]
    for p in kept:
        source, target = tree.joinpath(*p), dest.joinpath(*p)
        if not os.path.lexists(source):
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir() and not source.is_symlink():
            copy_tree(source, target, held_fds())
        else:
            # A symbolic link is copied as a link, as the copy of a whole tree and a git checkout write it.
            shutil.copy2(source, target, follow_symlinks=False)


def _fill(out: Path, tree: Path, paths: Optional[List[str]], value: str) -> None:
    """Put a copy of `tree` in the slot. The marker is null until the copy is complete."""
    mark(out, None)
    _empty(out / SLOT)
    _copy(tree, out / SLOT, paths)
    mark(out, value, stamp(out / SLOT) if value == HOLDS_SNAPSHOT else None)


def new_part(out: Path, stem: str) -> Tuple[Path, Path]:
    """A new folder `<out>/<stem>-<unique>` and the path of its own git index. A git that a stopped earlier run left
    can still write in the folder of that run, so each run writes in a folder that no other run had. The folders of
    earlier runs go first."""
    for old in out.glob(f"{stem}-*"):
        remove(old)
    part = Path(tempfile.mkdtemp(prefix=f"{stem}-", dir=out))
    # mkdtemp gives the mode 0o700: the folder gets the mode of a new folder, as before.
    os.chmod(part, FOLDER_MODE)
    return part, out / f"{part.name}.index"


def _write_snapshot(out: Path) -> None:
    """Make `<out>/snapshot` when it is not there. Hold the lock.

    With no marker, the folder is an audit folder of hpflow 0.7 or older. Its repros ran in the slot and could
    change it, so the snapshot is written from the commit of audit.json, not copied from the slot. When git cannot
    write that commit (audit.json names none, or the repository moved), the slot is the only copy of the source, so
    it is copied. A slot that a killed 0.7 `init` left with `src.incomplete` is partial and is never copied.
    A marker that says that the slot holds the snapshot as it got it gives a copy too. Else a marker that records
    a snapshot shows that it is lost, and it is written again from the commit. Else the folder never had one."""
    snap = out / SNAPSHOT
    if snap.is_dir():
        return
    remove(out / (SNAPSHOT + ".part"))
    part, index = new_part(out, SNAPSHOT + ".part")
    legacy = not (out / MARK).exists()
    audit = read_json(out / "audit.json")
    known = (isinstance(audit, dict) and bool(audit.get("repo")) and bool(audit.get("commit"))
             and isinstance(audit.get("paths"), list))
    # A killed `init` of hpflow 0.7 leaves `src.incomplete` beside a partial slot: that slot is no snapshot.
    copyable = (out / SLOT).is_dir() and (not (out / "src.incomplete").exists() if legacy else clean(out))
    if legacy:
        # A 0.7 folder with no slot and no `src.incomplete` never had a snapshot.
        had = (out / SLOT).is_dir() or (out / "src.incomplete").exists()
    else:
        had = _record(out).get("snapshot") is True
    detail = "audit.json names no commit"
    try:
        if known and had and (legacy or not copyable):
            code, detail = write_commit(Path(audit["repo"]), audit["commit"], audit["paths"], part, index)
            if code == 0:
                part.rename(snap)
                return
            # git can stop after it wrote a part of the commit: the copy of the slot goes into an empty folder.
            remove(part)
            part.mkdir()
            os.chmod(part, FOLDER_MODE)
        if copyable:
            # A repro can take the permissions of a folder in the slot, and a copy cannot read it then.
            _open_up(out / SLOT, files=True)
            try:
                _copy(out / SLOT, part, None)
            except (OSError, shutil.Error) as e:
                raise UsageError(f"the copy of the slot {out / SLOT} into a snapshot failed: {str(e)[-300:]}") from e
            part.rename(snap)
            return
    finally:
        index.unlink(missing_ok=True)
        if part.exists():
            remove(part)
    if not copyable:
        if known and had:
            what = "is an audit folder of hpflow 0.7 or older with a partial slot" if legacy else "has lost its snapshot"
            raise UsageError(f"{out} {what}, and git cannot write the audited commit: {detail[-300:]}")
        return


def settle(out: Path) -> None:
    """Make the slot hold the snapshot as it got it: the step after each run, and the recovery after a holder that
    stopped. Hold the lock. A second call changes nothing.

    With no snapshot (an audit folder that never had one), the slot is an empty folder."""
    _write_snapshot(out)
    if clean(out):
        return
    if (out / SNAPSHOT).is_dir():
        _fill(out, out / SNAPSHOT, None, HOLDS_SNAPSHOT)
    else:
        mark(out, None)
        _empty(out / SLOT)


def stopped_init(out: Path) -> None:
    """A usage error when an `init` of `out` stopped before it wrote audit.json: the snapshot can then be of another
    commit than the one that audit.json names."""
    if (out / INIT_MARK).exists():
        raise UsageError(f"an `init` of {out} stopped before it was complete: run `init` again")


def snapshot(out: Path) -> Path:
    """The path of the snapshot of the audit folder `out`: `<out>/snapshot`. The folder can be missing.

    The first call on an audit folder of hpflow 0.7 or older writes its snapshot from the audited commit, and a call
    on a folder whose marker records a lost snapshot writes it again. When the marker says that the slot holds another
    tree, the call does not wait for the lock: a holder of another tree made the snapshot before it filled the slot,
    and that holder can be a caller of this function in the same thread. When no process holds the lock, the holder
    stopped, and the call writes the snapshot."""
    stopped_init(out)
    snap = out / SNAPSHOT
    if snap.is_dir():
        return snap
    # A killed `init` of hpflow 0.7 can also leave `src.incomplete` with no slot at all.
    old = ((out / SLOT).is_dir() or (out / "src.incomplete").exists()) and not (out / MARK).exists()
    if old or _record(out).get("snapshot") is True:
        other = holds(out) not in (None, HOLDS_SNAPSHOT)
        with file_lock(out / LOCK, wait=not other) as got:
            if got:
                settle(out)
    return snap


def prepare(out: Path) -> None:
    """Make the slot hold the snapshot now, with its folders. A sandbox that lets a worker write in the slot and in
    `<out>/slot` does not let it make them."""
    with file_lock(out / LOCK):
        settle(out)


@contextlib.contextmanager
def held(out: Path, tree: Optional[Path] = None, paths: Optional[List[str]] = None) -> Iterator[Path]:
    """Give the slot `<out>/src` with `tree` in it, and hold its lock until the block ends. A run in the slot then
    gives the path that each stored result has.

    `tree` None: the snapshot. Another tree: a copy of it (with `paths`, only those paths). After the block the slot
    holds the snapshot again, also when the run wrote in it. The home of the runs, `<out>/home`, is empty at the
    start of the block.

    A thread must not hold the slot twice at one time: the second hold waits for the first."""
    out = out.resolve()
    with file_lock(out / LOCK):
        # The snapshot must have its own folder before the slot holds another tree.
        settle(out)
        try:
            if tree is None:
                stopped_init(out)
                if not (out / SNAPSHOT).is_dir():
                    raise UsageError(f"no snapshot in {out}: run `init` again")
            else:
                _fill(out, tree, paths, str(tree))
            _empty(out / HOME)
            yield out / SLOT
        finally:
            settle(out)
