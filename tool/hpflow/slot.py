"""The one fixed path of each repro run: `<out>/src`, the slot.

A repro result can hold the path of the code that it ran. Each stored result was recorded with the code at
`<out>/src`, so each later run puts the tree under test at that path too: a snapshot of the audited commit, the
`--ref` tree of the gate, a fix worktree or the tree before a change. Then two results are compared as plain text.

The layout of an audit folder:

- `<out>/snapshot`: the snapshot of the audited commit. Nothing moves it after `init`, so a reader needs no lock.
- `<out>/src`: the slot. It holds the snapshot, or for the time of a run another tree.
- `<out>/src.json`: what the slot holds (`holds`: `"snapshot"`, the path of another tree, or null while it
  changes), and whether the audit folder had a snapshot (`snapshot`).
- `<out>/src.lock`: the lock of the slot. Runs on the snapshot hold it shared, and a run on another tree holds it
  alone. The system releases it when its holder stops, so a holder that finds a slot that does not hold the snapshot
  knows that the last holder stopped before it put the snapshot back. `settle` puts it back, and a second call
  changes nothing.

On Windows `msvcrt.locking` has no shared lock, so there each hold is exclusive. A folder that a process holds open
cannot be removed there, so a removal of the slot is tried again for some seconds.

An audit folder of hpflow 0.7 or older has the snapshot only in `<out>/src`. The first call copies it to
`<out>/snapshot`, under the lock. A lost snapshot is written again from the audited commit. An audit folder that
never had a snapshot does not get one: there a run on another tree leaves the slot empty.
"""
from __future__ import annotations

import contextlib
import os
import shutil
import stat
import sys
import time
from pathlib import Path
from typing import Any, Callable, Iterator, List, Optional

from .common import WINDOWS, UsageError, copy_tree, read_json, write_commit, write_json

SLOT = "src"
SNAPSHOT = "snapshot"
MARK = "src.json"
LOCK = "src.lock"
# The value of the marker when the slot holds the snapshot.
HOLDS_SNAPSHOT = "snapshot"
# On Windows a process that just ended can hold a folder open for a short time.
REMOVE_TRIES = 40 if WINDOWS else 1
REMOVE_WAIT = 0.25


@contextlib.contextmanager
def file_lock(path: Path, shared: bool) -> Iterator[None]:
    """Hold the lock file `path` until the block ends: shared or alone, across threads and processes.

    Each hold opens the file again. A lock of `flock` and of `msvcrt.locking` belongs to one open file, so two
    threads of one process wait for each other as two processes do."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(path), os.O_RDWR | os.O_CREAT, 0o666)
    try:
        if WINDOWS:
            import msvcrt
            while True:
                os.lseek(fd, 0, os.SEEK_SET)
                try:
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)  # type: ignore[attr-defined]
                    break
                except OSError:
                    time.sleep(0.05)
        else:
            import fcntl
            fcntl.flock(fd, fcntl.LOCK_SH if shared else fcntl.LOCK_EX)
        yield
    finally:
        if WINDOWS:
            import msvcrt
            os.lseek(fd, 0, os.SEEK_SET)
            try:
                msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)  # type: ignore[attr-defined]
            except OSError:
                pass
        # Closing the file releases a lock of `flock`.
        os.close(fd)


def holds(out: Path) -> Optional[str]:
    """What the slot holds, as the marker says. None while it changes, and with no marker (hpflow 0.7 or older)."""
    record = read_json(out / MARK)
    value = record.get("holds") if isinstance(record, dict) else None
    return value if isinstance(value, str) else None


def mark(out: Path, value: Optional[str]) -> None:
    """Write the marker. It keeps the record that the audit folder had a snapshot."""
    record = read_json(out / MARK)
    had = (out / SNAPSHOT).is_dir() or (isinstance(record, dict) and record.get("snapshot") is True)
    write_json(out / MARK, {"holds": value, "snapshot": had})


def _writable(func: Callable[..., Any], path: str, _: Any) -> None:
    # A repro can leave a folder with no write permission, and its entries cannot be removed then.
    os.chmod(os.path.dirname(path) or ".", stat.S_IRWXU)
    if os.path.isdir(path) and not os.path.islink(path):
        os.chmod(path, stat.S_IRWXU)
    func(path)


def remove(path: Path) -> None:
    """Remove the folder `path`, also with entries that have no write permission. On Windows it is tried again."""
    for attempt in range(REMOVE_TRIES):
        if not os.path.lexists(path):
            return
        try:
            if path.is_symlink() or not path.is_dir():
                path.unlink()
            elif sys.version_info >= (3, 12):
                shutil.rmtree(path, onexc=_writable)
            else:
                shutil.rmtree(path, onerror=_writable)
            return
        except OSError:
            if attempt == REMOVE_TRIES - 1:
                raise
            time.sleep(REMOVE_WAIT)


def _copy(tree: Path, dest: Path, paths: Optional[List[str]]) -> None:
    """Copy `tree` to the new folder `dest`. With `paths`, only those paths of `tree` (a path it does not have is
    left out)."""
    if paths is None:
        copy_tree(tree, dest)
        return
    dest.mkdir(parents=True)
    for p in paths:
        source = tree / p
        if not source.exists():
            continue
        (dest / p).parent.mkdir(parents=True, exist_ok=True)
        if source.is_dir():
            copy_tree(source, dest / p)
        else:
            shutil.copy2(source, dest / p)


def _fill(out: Path, tree: Path, paths: Optional[List[str]], value: str) -> None:
    """Put a copy of `tree` in the slot. The marker is null until the copy is complete."""
    mark(out, None)
    remove(out / SLOT)
    _copy(tree, out / SLOT, paths)
    mark(out, value)


def _write_snapshot(out: Path) -> None:
    """Make `<out>/snapshot` when it is not there. Hold the lock alone.

    With no marker, the slot is the snapshot of an audit folder of hpflow 0.7 or older, so it is copied. A marker
    that says that the slot holds the snapshot gives the same copy. Else a marker that records a snapshot shows
    that it is lost, and it is written again from the commit of audit.json. Else the folder never had one."""
    snap = out / SNAPSHOT
    if snap.is_dir():
        return
    part = out / (SNAPSHOT + ".part")
    remove(part)
    record = read_json(out / MARK)
    if (out / SLOT).is_dir() and (record is None or holds(out) == HOLDS_SNAPSHOT):
        _copy(out / SLOT, part, None)
    else:
        audit = read_json(out / "audit.json")
        if not (isinstance(record, dict) and record.get("snapshot") is True and isinstance(audit, dict)
                and audit.get("repo") and audit.get("commit") and isinstance(audit.get("paths"), list)):
            return
        part.mkdir(parents=True)
        code, detail = write_commit(Path(audit["repo"]), audit["commit"], audit["paths"], part, out / "snapshot.index")
        if code != 0:
            remove(part)
            raise UsageError(f"the snapshot of {out} is lost, and git cannot write it again: {detail[-300:]}")
    part.rename(snap)


def settle(out: Path) -> None:
    """Make the slot hold the snapshot: the step after each run on another tree, and the recovery after a holder
    that stopped. Hold the lock alone. A second call changes nothing.

    With no snapshot (an audit folder that never had one), the slot is emptied."""
    _write_snapshot(out)
    if holds(out) == HOLDS_SNAPSHOT and (out / SLOT).is_dir():
        return
    if (out / SNAPSHOT).is_dir():
        _fill(out, out / SNAPSHOT, None, HOLDS_SNAPSHOT)
    else:
        mark(out, None)
        remove(out / SLOT)


def snapshot(out: Path) -> Path:
    """The path of the snapshot of the audit folder `out`: `<out>/snapshot`. The folder can be missing.

    The first call on an audit folder of hpflow 0.7 or older copies its snapshot from the slot. Only a slot that
    holds the snapshot is copied, so a call while a thread of this process holds the slot with another tree does
    not wait for that thread."""
    snap = out / SNAPSHOT
    if not snap.is_dir() and (out / SLOT).is_dir() and (not (out / MARK).exists() or holds(out) == HOLDS_SNAPSHOT):
        with file_lock(out / LOCK, shared=False):
            settle(out)
    return snap


@contextlib.contextmanager
def held(out: Path, tree: Optional[Path] = None, paths: Optional[List[str]] = None) -> Iterator[Path]:
    """Give the slot `<out>/src` with `tree` in it, and hold its lock until the block ends. A run in the slot then
    gives the path that each stored result has.

    `tree` None: the snapshot, with a shared lock. Another tree: a copy of it (with `paths`, only those paths), with
    the lock alone. After the block the slot holds the snapshot again.

    A thread must not hold the slot twice at one time: the second hold waits for the first."""
    out = out.resolve()
    slot = out / SLOT
    if tree is None:
        while True:
            with file_lock(out / LOCK, shared=True):
                if holds(out) == HOLDS_SNAPSHOT and (out / SNAPSHOT).is_dir() and slot.is_dir():
                    yield slot
                    return
            with file_lock(out / LOCK, shared=False):
                settle(out)
                if not (out / SNAPSHOT).is_dir():
                    raise UsageError(f"no snapshot in {out}: run `init` again")
    else:
        with file_lock(out / LOCK, shared=False):
            # The snapshot must have its own folder before the slot holds another tree.
            settle(out)
            try:
                _fill(out, tree, paths, str(tree))
                yield slot
            finally:
                settle(out)
