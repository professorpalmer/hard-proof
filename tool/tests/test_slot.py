"""The fixed path of the repro runs (hpflow/slot.py): the slot `<out>/src`, its lock and its recovery."""
from __future__ import annotations

import json
import os
import shlex
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

TOOL = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOL))

from hpflow import adapters, commands, common, direct, fixcheck, slot  # noqa: E402
from hpflow.common import UsageError, WINDOWS, run_snippet  # noqa: E402


def tree_with(folder: Path, text: str) -> Path:
    (folder / "pkg").mkdir(parents=True)
    (folder / "pkg" / "__init__.py").write_text(text, encoding="utf-8")
    return folder


def child(code: str, *args: str) -> subprocess.Popen:
    """A Python process that runs `code` with hpflow on its import path."""
    env = dict(os.environ, PYTHONPATH=str(TOOL))
    return subprocess.Popen([sys.executable, "-c", textwrap.dedent(code), *args], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


class Folder(unittest.TestCase):
    """An audit folder of hpflow 0.7 or older: the snapshot only in `<out>/src`."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-slot-")
        self.base = Path(self._tmp.name).resolve()
        self.out = self.base / "audit"
        tree_with(self.out / "src", "X = 'snapshot'\n")
        self.other = tree_with(self.base / "other", "X = 'other'\n")

    def tearDown(self):
        self._tmp.cleanup()

    def text(self, folder: Path) -> str:
        return (folder / "pkg" / "__init__.py").read_text(encoding="utf-8")


class SwapTest(Folder):
    def test_an_old_audit_folder_gets_its_snapshot_copied(self):
        snap = slot.snapshot(self.out)
        self.assertEqual(snap, self.out / "snapshot")
        self.assertEqual(self.text(snap), "X = 'snapshot'\n")
        # The slot keeps the snapshot, so an older hpflow still finds it there.
        self.assertEqual(self.text(self.out / "src"), "X = 'snapshot'\n")
        self.assertEqual(slot.holds(self.out), slot.HOLDS_SNAPSHOT)

    def test_another_tree_runs_at_the_slot_and_the_snapshot_comes_back(self):
        with slot.held(self.out, self.other) as here:
            self.assertEqual(here, self.out / "src")
            self.assertEqual(self.text(here), "X = 'other'\n")
            self.assertEqual(slot.holds(self.out), str(self.other))
            # The snapshot stays in its place for each reader.
            self.assertEqual(self.text(self.out / "snapshot"), "X = 'snapshot'\n")
        self.assertEqual(self.text(self.out / "src"), "X = 'snapshot'\n")
        self.assertEqual(slot.holds(self.out), slot.HOLDS_SNAPSHOT)
        # The tree under test is copied, not moved.
        self.assertEqual(self.text(self.other), "X = 'other'\n")

    def test_paths_limit_the_copy(self):
        (self.other / "extra.py").write_text("", encoding="utf-8")
        with slot.held(self.out, self.other, ["pkg", "missing"]) as here:
            self.assertEqual(sorted(p.name for p in here.iterdir()), ["pkg"])

    def test_an_error_in_the_block_still_puts_the_snapshot_back(self):
        with self.assertRaises(KeyError):
            with slot.held(self.out, self.other):
                raise KeyError("x")
        self.assertEqual(self.text(self.out / "src"), "X = 'snapshot'\n")

    def test_a_repro_runs_in_the_slot(self):
        repro = self.base / "r.py"
        repro.write_text("def run():\n    import pkg\n    return pkg.__file__\n", encoding="utf-8")
        with slot.held(self.out, self.other) as here:
            got = run_snippet(here, repro, self.out / "home", sys.executable)
        self.assertEqual(got["result"], str(self.out / "src" / "pkg" / "__init__.py"))


class RecoveryTest(Folder):
    def test_a_crash_in_the_middle_of_a_swap_is_repaired(self):
        # A process that stops while it holds the slot with another tree in it.
        p = child("""
            import os, sys
            from pathlib import Path
            from hpflow import slot
            with slot.held(Path(sys.argv[1]), Path(sys.argv[2])):
                os._exit(3)
        """, str(self.out), str(self.other))
        _, err = p.communicate(timeout=60)
        self.assertEqual(p.returncode, 3, err)
        self.assertEqual(self.text(self.out / "src"), "X = 'other'\n")
        self.assertEqual(slot.holds(self.out), str(self.other))
        self.assertEqual(self.text(self.out / "snapshot"), "X = 'snapshot'\n")
        # The system released the lock, and the next hold puts the snapshot back.
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'snapshot'\n")
        self.assertEqual(slot.holds(self.out), slot.HOLDS_SNAPSHOT)

    def test_a_crash_in_the_middle_of_a_copy_is_repaired(self):
        slot.snapshot(self.out)
        # The marker is null while the slot changes, and the slot can be partial.
        slot.mark(self.out, None)
        (self.out / "src" / "pkg" / "__init__.py").unlink()
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'snapshot'\n")

    def test_a_crash_before_the_snapshot_copy_is_complete_is_repaired(self):
        # An interrupted first copy of an older audit folder leaves a partial folder of another name.
        (self.out / "snapshot.part").mkdir()
        snap = slot.snapshot(self.out)
        self.assertEqual(self.text(snap), "X = 'snapshot'\n")
        self.assertFalse((self.out / "snapshot.part").exists())

    def test_a_second_settle_changes_nothing(self):
        with slot.file_lock(self.out / slot.LOCK):
            slot.settle(self.out)
            before = os.stat(self.out / "src" / "pkg" / "__init__.py")
            mark = (self.out / slot.MARK).read_bytes()
            slot.settle(self.out)
        after = os.stat(self.out / "src" / "pkg" / "__init__.py")
        self.assertEqual((before.st_ino, before.st_mtime_ns), (after.st_ino, after.st_mtime_ns))
        self.assertEqual((self.out / slot.MARK).read_bytes(), mark)

    def test_a_lost_snapshot_is_written_again_from_the_commit(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                   GIT_COMMITTER_EMAIL="t@t")
        for cmd in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "c"]):
            subprocess.run(["git", *cmd], cwd=repo, env=env, check=True)
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, capture_output=True, text=True).stdout.strip()
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": commit, "paths": ["pkg"]}))
        slot.snapshot(self.out)
        slot.remove(self.out / "snapshot")
        slot.remove(self.out / "src")
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'commit'\n")
        self.assertEqual(self.text(self.out / "snapshot"), "X = 'commit'\n")

    def test_a_folder_that_never_had_a_snapshot_gets_none(self):
        slot.remove(self.out / "src")
        with slot.held(self.out, self.other) as here:
            self.assertEqual(self.text(here), "X = 'other'\n")
        self.assertEqual(list((self.out / "src").iterdir()), [])
        self.assertFalse((self.out / "snapshot").exists())
        with self.assertRaises(UsageError):
            with slot.held(self.out):
                pass

    def test_a_folder_with_no_write_permission_in_the_slot_is_removed(self):
        if WINDOWS:
            self.skipTest("POSIX permissions")
        with slot.held(self.out, self.other) as here:
            locked = here / "locked"
            (locked / "deep").mkdir(parents=True)
            (locked / "deep" / "f").write_text("", encoding="utf-8")
            os.chmod(locked, 0o500)
        self.assertEqual(sorted(p.name for p in (self.out / "src").iterdir()), ["pkg"])


class LockTest(Folder):
    def test_a_run_on_another_tree_waits_for_a_run_on_the_snapshot(self):
        slot.snapshot(self.out)
        order, holding = [], threading.Event()

        def reader():
            with slot.held(self.out) as here:
                holding.set()
                time.sleep(0.5)
                order.append(("read", self.text(here)))

        t = threading.Thread(target=reader)
        t.start()
        holding.wait(10)
        with slot.held(self.out, self.other) as here:
            order.append(("write", self.text(here)))
        t.join(10)
        self.assertEqual(order, [("read", "X = 'snapshot'\n"), ("write", "X = 'other'\n")])

    def test_runs_on_the_snapshot_wait_in_turn(self):
        # A run can write in the slot, so two runs never share it.
        slot.snapshot(self.out)
        inside, overlap = [], []

        def reader():
            with slot.held(self.out):
                inside.append(1)
                overlap.append(len(inside))
                time.sleep(0.2)
                inside.pop()

        threads = [threading.Thread(target=reader) for _ in range(3)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(20)
        self.assertEqual(overlap, [1, 1, 1])

    def test_processes_on_other_trees_wait_in_turn(self):
        log = self.base / "log"
        code = """
            import sys, time
            from pathlib import Path
            from hpflow import slot
            out, tree, log, name = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4]
            with slot.held(out, tree) as here:
                text = (here / "pkg" / "__init__.py").read_text()
                with open(log, "a") as f:
                    f.write(f"start {name} {time.time()!r} {text.strip()}\\n")
                time.sleep(0.4)
                with open(log, "a") as f:
                    f.write(f"end {name} {time.time()!r}\\n")
        """
        trees = [tree_with(self.base / f"t{i}", f"X = {i}\n") for i in range(3)]
        procs = [child(code, str(self.out), str(t), str(log), str(i)) for i, t in enumerate(trees)]
        for p in procs:
            _, err = p.communicate(timeout=60)
            self.assertEqual(p.returncode, 0, err)
        lines = [line.split() for line in log.read_text().splitlines()]
        # Each start is followed by the end of the same process: no two holds overlap.
        for start, end in zip(lines[0::2], lines[1::2]):
            self.assertEqual((start[0], end[0], start[1]), ("start", "end", end[1]))
            # Each process saw its own tree in the slot.
            self.assertEqual(start[3:], ["X", "=", start[1]])
        self.assertEqual(len(lines), 6)
        self.assertEqual(self.text(self.out / "src"), "X = 'snapshot'\n")


def git_repo(folder: Path) -> str:
    """Commit the folder `folder` as a new repository. The commit id."""
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
    for cmd in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "c"]):
        subprocess.run(["git", *cmd], cwd=folder, env=env, check=True)
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=folder, capture_output=True, text=True).stdout.strip()


ROOT = not WINDOWS and os.geteuid() == 0


class LinkTest(Folder):
    """A symbolic link is copied as a link, as a git checkout writes it, also when its target is missing."""

    def setUp(self):
        super().setUp()
        if WINDOWS:
            self.skipTest("symbolic links need a privilege on Windows")
        for tree in (self.out / "src", self.other):
            (tree / "pkg" / "sub").mkdir()
            os.symlink("../../outside", tree / "pkg" / "sub" / "dangling")
            os.symlink("__init__.py", tree / "pkg" / "alias.py")

    def links(self, folder: Path) -> list:
        return [os.readlink(folder / "pkg" / "sub" / "dangling"), os.readlink(folder / "pkg" / "alias.py")]

    def test_an_old_slot_with_a_dangling_link_gets_its_snapshot(self):
        for platform in ("linux", sys.platform):
            with self.subTest(platform=platform), mock.patch.object(common.sys, "platform", platform):
                slot.remove(self.out / "snapshot")
                slot.remove(self.out / slot.STATE)
                snap = slot.snapshot(self.out)
                self.assertEqual(self.links(snap), ["../../outside", "__init__.py"])

    def test_nested_and_linked_paths_keep_their_links(self):
        for platform in ("linux", sys.platform):
            with self.subTest(platform=platform), mock.patch.object(common.sys, "platform", platform):
                with slot.held(self.out, self.other, ["pkg/sub", "pkg/alias.py", "pkg", "pkg/sub"]) as here:
                    self.assertEqual(self.links(here), ["../../outside", "__init__.py"])
                    self.assertEqual(self.text(here), "X = 'other'\n")
                self.assertEqual(self.links(self.out / "src"), ["../../outside", "__init__.py"])

    def test_the_path_dot_is_the_whole_tree(self):
        with slot.held(self.out, self.other, ["."]) as here:
            self.assertEqual(self.links(here), ["../../outside", "__init__.py"])


class InPlaceTest(Folder):
    """The slot folder itself stays: a sandbox can let a worker write in a folder but not remove it."""

    def test_a_run_on_another_tree_keeps_the_slot_folder(self):
        slot.prepare(self.out)
        before = os.stat(self.out / "src").st_ino
        with slot.held(self.out, self.other) as here:
            self.assertEqual(os.stat(here).st_ino, before)
        self.assertEqual(os.stat(self.out / "src").st_ino, before)
        self.assertEqual(self.text(self.out / "src"), "X = 'snapshot'\n")

    def test_prepare_makes_the_folders_that_a_worker_writes(self):
        slot.remove(self.out / "src")
        slot.prepare(self.out)
        self.assertTrue((self.out / "src").is_dir())
        self.assertTrue((self.out / slot.STATE).is_dir())

    def test_a_folder_with_no_permissions_in_the_slot_is_removed(self):
        if WINDOWS or ROOT:
            self.skipTest("POSIX permissions of a user that is not root")
        with slot.held(self.out, self.other) as here:
            for mode in (0o000, 0o300, 0o100):
                locked = here / f"locked{mode:o}"
                (locked / "deep").mkdir(parents=True)
                (locked / "deep" / "f").write_text("", encoding="utf-8")
                os.chmod(locked / "deep", mode)
                os.chmod(locked, mode)
        self.assertEqual(sorted(p.name for p in (self.out / "src").iterdir()), ["pkg"])

    def test_a_slot_with_no_permissions_is_filled_again(self):
        if WINDOWS or ROOT:
            self.skipTest("POSIX permissions of a user that is not root")
        with slot.held(self.out, self.other) as here:
            os.chmod(here, 0o000)
        self.assertEqual(self.text(self.out / "src"), "X = 'snapshot'\n")


class LostSnapshotTest(Folder):
    def test_the_first_read_writes_a_lost_snapshot_again(self):
        # `gate` reads `ctx.src` before a hold of the slot, to know if the audit folder has a snapshot.
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": commit, "paths": ["pkg"]}))
        slot.prepare(self.out)
        slot.remove(self.out / "snapshot")
        slot.remove(self.out / "src")
        self.assertTrue(slot.snapshot(self.out).is_dir())
        self.assertEqual(self.text(self.out / "snapshot"), "X = 'commit'\n")

    def test_a_lock_of_an_interrupted_git_does_not_stop_the_next_write(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        index = self.base / "x.index"
        Path(f"{index}.lock").write_text("", encoding="utf-8")
        dest = self.base / "dest"
        dest.mkdir()
        code, detail = common.write_commit(repo, commit, ["pkg"], dest, index)
        self.assertEqual(code, 0, detail)
        self.assertEqual(self.text(dest), "X = 'commit'\n")


class SandboxTest(unittest.TestCase):
    def test_a_codex_fix_worker_can_write_the_slot(self):
        roots = [Path("/a/out/src"), Path("/a/out/slot")]
        worker = adapters.payload("codex", writable=roots)
        self.assertEqual(worker["add_dirs"], [str(r) for r in roots])
        self.assertNotIn("add_dirs", adapters.payload("codex", judge=True, writable=roots))
        # `--add-dir` is an option of `exec`: it comes before `resume`, and in a new session too.
        for session in (None, "s1"):
            cmd = direct.codex_command("codex", None, worker, False, Path("/w"), session, False)
            first = cmd.index("--add-dir")
            self.assertEqual(cmd[first:first + 4], ["--add-dir", str(roots[0]), "--add-dir", str(roots[1])])
            if session:
                self.assertLess(first, cmd.index("resume"))

    def test_the_fix_graph_gives_the_slot_folders_and_the_home(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            ctx = SimpleNamespace(lean=True, effort=adapters.DEFAULT_EFFORT, src=out / "snapshot", out=out,
                                  home=out / "home")
            audit = {"python": "/my python/bin/python", "test_cmd": "{python} -m pytest {tests}", "repo": str(out),
                     "paths": ["src"]}
            g = {"bugs": [], "slug": "s", "file": "src/a.py", "test_file": "tests/test_a.py"}
            graph = commands.fix_graph(ctx, audit, g, "base", out / "info", "codex", None, "m", "j", "r")
            self.assertEqual(graph["nodes"][0]["payload"]["add_dirs"],
                             [str(out / "src"), str(out / "slot"), str(out / "home")])
            # The brief writes the Python quoted, so a Claude Code worker can run it in that form.
            graph = commands.fix_graph(ctx, audit, g, "base", out / "info", adapters.DEFAULT_ADAPTER, None, "m", "j", "r")
            allowed = graph["nodes"][0]["payload"]["allowed_tools"]
            self.assertIn("Bash(%s:*)" % commands.shell_quote(audit["python"]), allowed)

    def test_a_check_that_cannot_write_the_audit_folder_gives_a_verdict(self):
        if WINDOWS or ROOT:
            self.skipTest("POSIX permissions of a user that is not root")
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            base = Path(tmp).resolve()
            out = base / "audit"
            tree_with(out / "src", "def f():\n    return 1\n")
            tree = tree_with(base / "wt", "def f():\n    return 2\n")
            (tree / "tests").mkdir()
            (tree / "tests" / "test_new.py").write_text("")
            info = base / "info"
            info.mkdir()
            (info / "r.py").write_text("def run():\n    import pkg\n    return repr(pkg.f())\n")
            (info / "spec.json").write_text(json.dumps({
                "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
                "test_cmd": "{python} -m unittest {tests}", "src": str(out / "src"),
                "bugs": [{"id": "b1", "repros": [{"file": "r.py", "result_now": "1", "result_flags": []}]}]}))
            os.chmod(out, 0o500)
            try:
                got = fixcheck.check(info, tree)
            finally:
                os.chmod(out, 0o700)
            self.assertEqual(got["verdict"], "reject")
            self.assertTrue(any(p.startswith("bug b1") and "cannot run in the slot" in p for p in got["problems"]),
                            got["problems"])


class RelativeImportTest(unittest.TestCase):
    def test_a_relative_import_of_the_package_is_related(self):
        self.assertTrue(fixcheck.imports_module("from .. import add\n", "pkg", ("pkg", "tests")))
        self.assertTrue(fixcheck.imports_module("from ..pkg import add\n", "pkg", ("tests",)))
        self.assertTrue(fixcheck.imports_module("from . import mod\n", "mod", ("pkg",)))
        self.assertFalse(fixcheck.imports_module("from .. import add\n", "other", ("pkg", "tests")))
        # More dots than folders: Python cannot run it, so it is not related.
        self.assertFalse(fixcheck.imports_module("from ... import add\n", "pkg", ("pkg",)))


class BaseRunTest(Folder):
    def test_a_base_run_that_did_not_reach_the_code_is_no_proof(self):
        slot.prepare(self.out)
        ctx = SimpleNamespace(out=self.out, home=self.base / "home")
        row = {"grade": 2, "result": "'TypeError'"}
        base_run = {"ok": True, "result": "'TypeError'", "not_bound": ["f() got an unexpected keyword argument 'x'"]}
        with mock.patch.object(commands, "repro_grade", return_value=dict(row)), \
                mock.patch.object(commands, "run_snippet", return_value=base_run):
            got = commands.change_grade(ctx, self.other, self.base / "r.py", "regression", sys.executable, 10, "")
        self.assertEqual(got["grade"], 2)
        with mock.patch.object(commands, "repro_grade", return_value=dict(row)), \
                mock.patch.object(commands, "run_snippet", return_value=dict(base_run, not_bound=[])):
            got = commands.change_grade(ctx, self.other, self.base / "r.py", "regression", sys.executable, 10, "")
        self.assertEqual(got["grade"], 0)


class WriteInTheSlotTest(Folder):
    """A run can write in the slot. The next hold fills it again from the snapshot."""

    def test_a_write_of_a_run_on_the_snapshot_is_undone(self):
        with slot.held(self.out) as here:
            (here / "pkg" / "__init__.py").write_text("X = 'changed'\n", encoding="utf-8")
            (here / "left.txt").write_text("", encoding="utf-8")
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'snapshot'\n")
            self.assertFalse((here / "left.txt").exists())

    def test_a_write_outside_a_hold_is_undone(self):
        slot.prepare(self.out)
        (self.out / "src" / "pkg" / "new.py").write_text("", encoding="utf-8")
        with slot.held(self.out) as here:
            self.assertEqual(sorted(p.name for p in (here / "pkg").iterdir()), ["__init__.py"])

    def test_a_folder_that_cannot_be_removed_gives_its_error(self):
        # As a folder that a process holds open on Windows: the removal gives an OSError, and `remove` can try again.
        slot.prepare(self.out)
        with mock.patch.object(slot.os, "rmdir", side_effect=PermissionError(13, "held open")), \
                mock.patch.object(slot, "REMOVE_TRIES", 2), mock.patch.object(slot, "REMOVE_WAIT", 0):
            with self.assertRaises(PermissionError):
                slot.remove(self.out / "src" / "pkg")

    def test_a_read_only_file_is_removed(self):
        slot.prepare(self.out)
        f = self.out / "src" / "pkg" / "ro.txt"
        f.write_text("", encoding="utf-8")
        os.chmod(f, 0o444)
        slot.remove(self.out / "src" / "pkg")
        self.assertFalse((self.out / "src" / "pkg").exists())


class StoppedHolderTest(Folder):
    def test_a_lost_snapshot_after_a_stopped_holder_of_another_tree_is_written_again(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": commit, "paths": ["pkg"]}))
        slot.prepare(self.out)
        p = child("""
            import os, sys
            from pathlib import Path
            from hpflow import slot
            with slot.held(Path(sys.argv[1]), Path(sys.argv[2])):
                os._exit(3)
        """, str(self.out), str(self.other))
        p.communicate(timeout=60)
        slot.remove(self.out / "snapshot")
        self.assertEqual(slot.holds(self.out), str(self.other))
        self.assertTrue(slot.snapshot(self.out).is_dir())
        self.assertEqual(self.text(self.out / "src"), "X = 'commit'\n")

    def test_a_holder_of_another_tree_in_this_thread_does_not_wait(self):
        slot.prepare(self.out)
        with slot.held(self.out, self.other):
            slot.remove(self.out / "snapshot")
            self.assertFalse(slot.snapshot(self.out).is_dir())


class InitTest(unittest.TestCase):
    def test_a_failed_redo_keeps_the_old_snapshot(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            repo = tree_with(Path(tmp).resolve() / "repo", "X = 1\n")
            git_repo(repo)
            ctx = commands.Context(Path(tmp).resolve() / "out", None)
            commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
            ctx.redo = True
            with mock.patch.object(commands, "write_commit", return_value=(1, "stopped")):
                with self.assertRaises(commands.StepError):
                    commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
            self.assertEqual((ctx.out / "snapshot" / "pkg" / "__init__.py").read_text(), "X = 1\n")
            self.assertFalse((ctx.out / "snapshot.new").exists())


class RunnerFlagTest(unittest.TestCase):
    def run_repro(self, files: dict, snippet: str) -> dict:
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            root = Path(tmp).resolve() / "tree"
            for name, text in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text, encoding="utf-8")
            repro = Path(tmp) / "r.py"
            repro.write_text(snippet, encoding="utf-8")
            return run_snippet(root, repro, Path(tmp) / "home", sys.executable)

    def test_a_command_run_as_main_is_not_a_failed_import(self):
        got = self.run_repro({"prod/__init__.py": "", "prod/__main__.py": "import sys\nsys.exit(2)\n"},
                             "import runpy\n\n\ndef run():\n    try:\n"
                             "        runpy.run_module('prod', run_name='__main__')\n"
                             "    except SystemExit as e:\n        return repr(e.code)\n")
        self.assertEqual(got.get("result"), "2")
        self.assertNotIn("not_imported", got)

    def test_a_caught_import_of_a_missing_module_of_the_tree_is_flagged(self):
        snippet = ("def run():\n    try:\n        from pkg.totals import total\n    except ImportError:\n"
                   "        return 'none'\n    return 'some'\n")
        self.assertIn("not_imported", self.run_repro({"pkg/__init__.py": ""}, snippet))
        got = self.run_repro({"pkg/__init__.py": "", "pkg/totals.py": "total = 1\n"}, snippet)
        self.assertEqual(got.get("result"), "some")
        self.assertNotIn("not_imported", got)
        # A missing module of another project is not a module of the tree.
        other = ("def run():\n    try:\n        import no_such_project_xyz\n    except ImportError:\n"
                 "        return 'none'\n")
        self.assertNotIn("not_imported", self.run_repro({"pkg/__init__.py": ""}, other))


class LinkPathTest(unittest.TestCase):
    def test_an_audit_path_that_is_a_dangling_link_runs_as_a_link(self):
        if WINDOWS:
            self.skipTest("symbolic links need a privilege on Windows")
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            base = Path(tmp).resolve()
            out = base / "audit"
            for tree in (out / "src", base / "wt"):
                tree_with(tree, "")
                os.symlink("../outside.md", tree / "README.md")
            tree = base / "wt"
            (tree / "tests").mkdir()
            (tree / "tests" / "test_new.py").write_text("")
            info = base / "info"
            info.mkdir()
            (info / "r.py").write_text("import os\n\n\ndef run():\n    return repr(os.path.islink('README.md'))\n")
            (info / "spec.json").write_text(json.dumps({
                "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
                "test_cmd": "{python} -m unittest {tests}", "src": str(out / "src"), "paths": ["pkg", "README.md"],
                "bugs": [{"id": "b1", "repros": [{"file": "r.py", "result_now": "True", "result_flags": []}]}]}))
            problems = [p for p in fixcheck.check(info, tree)["problems"] if p.startswith("bug b1")]
            self.assertEqual(len(problems), 1)
            self.assertIn("still gives the old result", problems[0])


class RoundThreeTest(Folder):
    def test_a_folder_that_cannot_be_searched_is_given_back_its_permissions(self):
        if WINDOWS or ROOT:
            self.skipTest("POSIX permissions of a user that is not root")
        with slot.held(self.out) as here:
            (here / "pkg" / "deep").mkdir()
            (here / "pkg" / "deep" / "f").write_text("", encoding="utf-8")
            os.chmod(here / "pkg" / "deep", 0o600)
        with slot.held(self.out) as here:
            self.assertEqual(sorted(p.name for p in (here / "pkg").iterdir()), ["__init__.py"])

    def test_the_second_run_of_a_repro_does_not_see_a_write_of_the_first(self):
        repro = self.base / "r.py"
        repro.write_text("import os\n\n\ndef run():\n    n = len(os.listdir('.'))\n"
                         "    open('mark%d' % n, 'w').close()\n    return repr(n)\n", encoding="utf-8")
        ctx = commands.Context(self.out, None)
        got = commands.repro_grade(ctx, repro, sys.executable, 60, "")
        self.assertEqual((got["grade"], got.get("result")), (1, "1"))

    def test_a_missing_name_on_the_base_is_no_proof(self):
        slot.prepare(self.out)
        ctx = SimpleNamespace(out=self.out, home=self.base / "home")
        row = {"grade": 2, "result": "'AttributeError'"}
        with mock.patch.object(commands, "repro_grade", return_value=dict(row)), \
                mock.patch.object(commands, "run_snippet", return_value={"ok": True, "result": "'AttributeError'"}):
            got = commands.change_grade(ctx, self.other, self.base / "r.py", "regression", sys.executable, 10, "")
        self.assertEqual(got["grade"], 2)

    def test_init_with_a_moved_clone_writes_the_snapshot_from_the_new_path(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        ctx = commands.Context(self.base / "out2", None)
        commands.cmd_init(ctx, str(repo), commit, None, None, None)
        moved = self.base / "moved"
        repo.rename(moved)
        slot.remove(ctx.out / "snapshot")
        slot.remove(ctx.out / "src")
        report = commands.cmd_init(ctx, str(moved), commit, None, None, None)
        self.assertEqual(report["snapshot"], "written")
        self.assertEqual((ctx.out / "snapshot" / "pkg" / "__init__.py").read_text(), "X = 'commit'\n")

    def test_a_future_import_does_not_relate_a_module_named_annotations(self):
        self.assertFalse(fixcheck.imports_module("from __future__ import annotations\n", "annotations"))
        self.assertTrue(fixcheck.imports_module("from pkg import annotations\n", "annotations"))

    def test_the_test_command_of_the_brief_is_allowed(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            ctx = SimpleNamespace(lean=True, effort=adapters.DEFAULT_EFFORT, src=out / "snapshot", out=out,
                                  home=out / "home")
            audit = {"python": "python", "test_cmd": "PYTHONPATH=src {python} -m pytest {tests}", "repo": str(out),
                     "paths": ["src"]}
            g = {"bugs": [], "slug": "s", "file": "src/a.py", "test_file": "tests/test_a.py"}
            graph = commands.fix_graph(ctx, audit, g, "base", out / "info", adapters.DEFAULT_ADAPTER, None, "m", "j", "r")
            for node in (graph["nodes"][0], graph["nodes"][2]):
                self.assertIn("Bash(PYTHONPATH=src python -m pytest tests/test_a.py:*)", node["payload"]["allowed_tools"])

    def test_a_repro_ends_when_its_runner_is_killed(self):
        if WINDOWS:
            self.skipTest("the watch of the child is POSIX only")
        pid_file = self.base / "pid"
        repro = self.base / "r.py"
        repro.write_text("import os, time\n\n\ndef run():\n    open(%r, 'w').write(str(os.getpid()))\n"
                         "    time.sleep(60)\n" % str(pid_file), encoding="utf-8")
        p = child("""
            import sys
            from pathlib import Path
            from hpflow.common import run_snippet
            run_snippet(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.executable, timeout=120)
        """, str(self.other), str(repro), str(self.base / "home"))
        deadline = time.time() + 30
        while not pid_file.exists() or not pid_file.read_text():
            self.assertLess(time.time(), deadline)
            time.sleep(0.05)
        pid = int(pid_file.read_text())
        p.kill()
        p.communicate(timeout=30)
        deadline = time.time() + 10
        while True:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            # A child that ended is a zombie until its parent reaps it; a zombie of a parent that is gone is reaped.
            self.assertLess(time.time(), deadline, "the repro still runs after its runner was killed")
            time.sleep(0.05)


class RoundFourTest(Folder):
    def test_the_tests_of_a_second_changed_module_run(self):
        repo = tree_with(self.base / "wt", "def f():\n    return 1\n")
        (repo / "pkg" / "other.py").write_text("def g():\n    return 1\n", encoding="utf-8")
        (repo / "tests").mkdir()
        # The relation is by name only: the test does not import pkg in a form that the check reads.
        (repo / "tests" / "test_other.py").write_text(
            "import importlib\nimport unittest\n\n\nclass T(unittest.TestCase):\n    def test_g(self):\n"
            "        self.assertEqual(importlib.import_module('pkg.other').g(), 1)\n", encoding="utf-8")
        (repo / "tests" / "test_new.py").write_text("", encoding="utf-8")
        git_repo(repo)
        (repo / "pkg" / "other.py").write_text("def g():\n    return 2\n", encoding="utf-8")
        info = self.base / "info"
        info.mkdir()
        (info / "spec.json").write_text(json.dumps({
            "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
            "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
        got = fixcheck.check(info, repo)
        self.assertEqual(got["verdict"], "reject", got)
        self.assertTrue(any("tests of the repository fail" in p for p in got["problems"]), got)

    def test_a_write_that_puts_the_size_and_time_back_is_undone(self):
        if WINDOWS:
            self.skipTest("the inode change time is POSIX only")
        f = self.out / "src" / "pkg" / "__init__.py"
        with slot.held(self.out) as here:
            st = (here / "pkg" / "__init__.py").stat()
            (here / "pkg" / "__init__.py").write_text("X = 'snapshoX'\n", encoding="utf-8")
            os.utime(here / "pkg" / "__init__.py", ns=(st.st_atime_ns, st.st_mtime_ns))
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'snapshot'\n")
        self.assertEqual(f.read_text(encoding="utf-8"), "X = 'snapshot'\n")

    def test_a_stop_of_init_after_the_renames_leaves_no_clean_marker(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        git_repo(repo)
        ctx = commands.Context(self.base / "out2", None)
        commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        (repo / "pkg" / "__init__.py").write_text("X = 2\n", encoding="utf-8")
        git_repo(repo)
        ctx.redo = True
        # The stop comes at the third remove of init: the one after the two renames.
        calls = []
        real = slot.remove

        def remove(path):
            calls.append(path)
            if len(calls) == 3:
                raise RuntimeError("stopped")
            real(path)
        with mock.patch.object(slot, "remove", side_effect=remove):
            with self.assertRaises(RuntimeError):
                commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        # audit.json still names the old commit, so the snapshot is refused until an `init` is complete.
        with self.assertRaises(UsageError):
            with slot.held(ctx.out):
                pass
        commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        with slot.held(ctx.out) as here:
            self.assertEqual(self.text(here), "X = 2\n")

    def test_a_killed_init_of_hpflow_0_7_is_written_again_from_the_commit(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": commit, "paths": ["pkg"]}))
        (self.out / "src.incomplete").write_text("")
        (self.out / "src" / "pkg" / "__init__.py").write_text("X = 'part", encoding="utf-8")
        snap = slot.snapshot(self.out)
        self.assertEqual(self.text(snap), "X = 'commit'\n")
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'commit'\n")

    def test_a_repro_that_closes_its_files_still_ends_with_its_runner(self):
        if WINDOWS:
            self.skipTest("the watch of the child is POSIX only")
        pid_file = self.base / "pid"
        repro = self.base / "r.py"
        repro.write_text("import os, time\n\n\ndef run():\n    os.closerange(3, 4096)\n"
                         "    open(%r, 'w').write(str(os.getpid()))\n    time.sleep(60)\n" % str(pid_file),
                         encoding="utf-8")
        p = child("""
            import sys
            from pathlib import Path
            from hpflow.common import run_snippet
            run_snippet(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.executable, timeout=120)
        """, str(self.other), str(repro), str(self.base / "home"))
        deadline = time.time() + 30
        while not pid_file.exists() or not pid_file.read_text():
            self.assertLess(time.time(), deadline)
            time.sleep(0.05)
        pid = int(pid_file.read_text())
        p.kill()
        p.communicate(timeout=30)
        deadline = time.time() + 10
        while True:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            self.assertLess(time.time(), deadline, "the repro still runs after its runner was killed")
            time.sleep(0.05)


class RoundFiveTest(Folder):
    def run_repro(self, body: str, timeout: float = 60):
        repro = self.base / "r.py"
        repro.write_text(body, encoding="utf-8")
        return run_snippet(self.other, repro, self.base / "home", sys.executable, timeout=timeout)

    def test_the_repro_does_not_see_the_arguments_of_the_runner(self):
        got = self.run_repro("import sys\n\n\ndef run():\n    return repr(sys.argv[1:])\n")
        self.assertEqual(got.get("result"), "[]", got)

    def test_a_signal_to_the_group_of_the_repro_does_not_end_the_run(self):
        if WINDOWS:
            self.skipTest("process groups are POSIX only")
        # The sleep gives a watch that the signal ended time to end the group before the result is written.
        got = self.run_repro("import os, signal, time\n\n\ndef run():\n"
                             "    signal.signal(signal.SIGUSR1, lambda *a: None)\n"
                             "    os.killpg(0, signal.SIGUSR1)\n    time.sleep(1)\n    return 'ok'\n")
        self.assertEqual(got.get("result"), "ok", got)

    def test_a_repro_that_calls_setsid_ends_at_the_time_limit(self):
        if WINDOWS:
            self.skipTest("process groups are POSIX only")
        pid_file = self.base / "pid"
        got = self.run_repro("import os, time\n\n\ndef run():\n    try:\n        os.setsid()\n"
                             "    except OSError:\n        pass\n"
                             "    open(%r, 'w').write(str(os.getpid()))\n    time.sleep(60)\n" % str(pid_file),
                             timeout=3)
        self.assertEqual(got.get("error"), "time limit", got)
        pid = int(pid_file.read_text())
        deadline = time.time() + 10
        while True:
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            self.assertLess(time.time(), deadline, "the repro still runs after the time limit")
            time.sleep(0.05)


    def test_a_time_limit_does_not_wait_for_the_output_pipes(self):
        start = time.time()
        got = self.run_repro("import time\n\n\ndef run():\n    time.sleep(60)\n", timeout=1)
        self.assertEqual(got.get("error"), "time limit", got)
        # The drain of run_group waits 5 seconds for a pipe that a live process holds open.
        self.assertLess(time.time() - start, 4.5)

    def test_a_module_named_test_relates_only_its_own_tests(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "pkg" / "test.py").write_text("", encoding="utf-8")
        (tree / "tests").mkdir()
        for name in ("test_test.py", "test_other.py", "other_test.py"):
            (tree / "tests" / name).write_text("", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "pkg/test.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_test.py"])

    def test_the_tests_of_a_deleted_module_run(self):
        repo = tree_with(self.base / "wt", "")
        (repo / "pkg" / "other.py").write_text("def g():\n    return 1\n", encoding="utf-8")
        (repo / "tests").mkdir()
        (repo / "tests" / "test_other.py").write_text(
            "import importlib\nimport unittest\n\n\nclass T(unittest.TestCase):\n    def test_g(self):\n"
            "        self.assertEqual(importlib.import_module('pkg.other').g(), 1)\n", encoding="utf-8")
        (repo / "tests" / "test_new.py").write_text("", encoding="utf-8")
        git_repo(repo)
        (repo / "pkg" / "other.py").unlink()
        info = self.base / "info"
        info.mkdir()
        (info / "spec.json").write_text(json.dumps({
            "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
            "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
        got = fixcheck.check(info, repo)
        self.assertTrue(any("tests of the repository fail" in p for p in got["problems"]), got)

    def test_a_stop_of_init_on_a_folder_of_hpflow_0_7_writes_the_old_snapshot_again(self):
        repo = tree_with(self.base / "repo", "X = 'old'\n")
        old = git_repo(repo)
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": old, "paths": ["pkg"]}))
        (repo / "pkg" / "__init__.py").write_text("X = 'new'\n", encoding="utf-8")
        git_repo(repo)
        # A stop of init after its marker and before the new snapshot takes its place leaves only the marker.
        slot.mark(self.out, None)
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'old'\n")

class RoundSixTest(Folder):
    def test_two_gates_on_other_commits_each_get_their_own_tree(self):
        repo = tree_with(self.base / "repo", "X = 'a'\n")
        a = git_repo(repo)
        (repo / "pkg" / "__init__.py").write_text("X = 'b'\n", encoding="utf-8")
        b = git_repo(repo)
        code = """
            import sys
            from pathlib import Path
            from hpflow import commands, slot
            ctx = commands.Context(Path(sys.argv[1]), None)
            bad = 0
            for _ in range(15):
                tree = commands.commit_tree(ctx, Path(sys.argv[2]), sys.argv[3], ["pkg"], "gate")
                bad += (tree / "pkg" / "__init__.py").read_text() != sys.argv[4]
                slot.remove(tree)
            print(bad)
        """
        procs = [child(code, str(self.out), str(repo), c, f"X = '{x}'\n") for c, x in ((a, "a"), (b, "b"))]
        for p in procs:
            out, err = p.communicate(timeout=120)
            self.assertEqual(p.returncode, 0, err)
            self.assertEqual(out.strip(), "0", err)

    def test_a_test_of_another_subpackage_is_related(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "pkg" / "mod.py").write_text("def f():\n    return 1\n", encoding="utf-8")
        (tree / "pkg" / "sub" / "tests").mkdir(parents=True)
        (tree / "pkg" / "sub" / "tests" / "test_user.py").write_text("from ...mod import f\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "pkg/mod.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_user.py"])

    def test_the_repro_starts_with_the_locale_of_a_run_with_no_watch(self):
        body = "import os, sys\n\n\ndef run():\n    return repr((sys.flags.utf8_mode, os.environ.get('LC_CTYPE')))\n"
        direct = subprocess.run([sys.executable, "-s", "-c", "import os, sys\n"
                                 "print(repr((sys.flags.utf8_mode, os.environ.get('LC_CTYPE'))))"],
                                env=common.snippet_env(self.base / "home"), capture_output=True, text=True)
        repro = self.base / "r.py"
        repro.write_text(body, encoding="utf-8")
        got = run_snippet(self.other, repro, self.base / "home", sys.executable)
        self.assertEqual(got.get("result"), direct.stdout.strip(), got)

    def test_a_repro_finds_the_tools_on_the_path_of_hpflow(self):
        # Code under audit can start a tool (such as `rg`). With no tool on PATH, a repro shows the fallback.
        tool_dir = self.base / "tools"
        tool_dir.mkdir()
        env = common.snippet_env(self.base / "home")
        folders = env["PATH"].split(os.pathsep)
        self.assertTrue(all(f in folders for f in os.environ.get("PATH", "").split(os.pathsep) if f), env["PATH"])
        old = os.environ.get("PATH", "")
        os.environ["PATH"] = str(tool_dir) + os.pathsep + old
        try:
            folders = common.snippet_env(self.base / "home")["PATH"].split(os.pathsep)
        finally:
            os.environ["PATH"] = old
        self.assertIn(str(tool_dir), folders)
        # The system folders come first, so a tool of the system is the one that runs.
        system = ["/usr/bin", "/bin"] if os.name != "nt" else folders[:2]
        self.assertEqual(folders[:len(system)], system)

    def test_a_killed_init_of_hpflow_0_7_with_no_slot_is_written_again(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": commit, "paths": ["pkg"]}))
        (self.out / "src.incomplete").write_text("")
        slot.remove(self.out / "src")
        snap = slot.snapshot(self.out)
        self.assertEqual(self.text(snap), "X = 'commit'\n")

class RoundSevenTest(Folder):
    def legacy_audit(self, repo: Path, commit: str) -> None:
        (self.out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": commit, "paths": ["pkg"]}))

    def test_the_snapshot_of_hpflow_0_7_comes_from_the_commit_not_from_a_changed_slot(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        self.legacy_audit(repo, git_repo(repo))
        # A 0.7 repro ran in the slot and changed it.
        (self.out / "src" / "pkg" / "__init__.py").write_text("X = 999\n", encoding="utf-8")
        self.assertEqual(self.text(slot.snapshot(self.out)), "X = 'commit'\n")
        with slot.held(self.out) as here:
            self.assertEqual(self.text(here), "X = 'commit'\n")

    def test_the_slot_of_hpflow_0_7_is_copied_when_git_cannot_write_the_commit(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        self.legacy_audit(repo, git_repo(repo))
        slot.remove(repo)
        self.assertEqual(self.text(slot.snapshot(self.out)), "X = 'snapshot'\n")

    def test_a_failed_init_on_a_folder_of_hpflow_0_7_leaves_the_slot_usable(self):
        repo = tree_with(self.base / "repo", "X = 'commit'\n")
        commit = git_repo(repo)
        self.legacy_audit(repo, commit)
        ctx = commands.Context(self.out, None)
        with mock.patch.object(commands, "write_commit", return_value=(1, "smudge filter failed")):
            with self.assertRaises(common.StepError):
                commands.cmd_init(ctx, str(repo), commit, None, None, None)
        self.assertFalse((self.out / "src.incomplete").exists())
        # Git still cannot write the commit: the intact slot is the snapshot.
        slot.remove(repo)
        self.assertEqual(self.text(slot.snapshot(self.out)), "X = 'snapshot'\n")

    @unittest.skipIf(WINDOWS, "a backslash is a separator on Windows")
    def test_a_second_init_keeps_a_stored_path_with_a_backslash(self):
        repo = self.base / "repo"
        (repo / "c\\d").mkdir(parents=True)
        (repo / "c\\d" / "__init__.py").write_text("X = 1\n", encoding="utf-8")
        commit = git_repo(repo)
        ctx = commands.Context(self.base / "out2", None)
        first = commands.cmd_init(ctx, str(repo), commit, None, None, None)
        second = commands.cmd_init(ctx, str(repo), commit, None, None, None)
        self.assertEqual(first["audit"]["paths"], ["c\\d"])
        self.assertEqual(second["audit"]["paths"], ["c\\d"])

    def test_an_interrupted_commit_tree_leaves_no_part_folder(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        commit = git_repo(repo)
        ctx = commands.Context(self.out, None)
        with mock.patch.object(commands, "write_commit", side_effect=KeyboardInterrupt):
            with self.assertRaises(KeyboardInterrupt):
                commands.commit_tree(ctx, repo, commit, ["pkg"], "gate")
        self.assertEqual([p.name for p in (self.out / "gate").iterdir()], [])
        tree = commands.commit_tree(ctx, repo, commit, ["pkg"], "gate")
        self.assertEqual(self.text(tree), "X = 1\n")

    @unittest.skipIf(WINDOWS, "a pid is not tested on Windows")
    def test_the_part_folder_of_a_killed_run_is_removed(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        commit = git_repo(repo)
        ctx = commands.Context(self.out, None)
        dead = subprocess.Popen([sys.executable, "-c", "pass"])
        dead.wait()
        live = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
        try:
            name = f"{commit[:12]}-{common.digest('tree', json.dumps(['pkg']))[-8:]}"
            gone = self.out / "gate" / f"{name}.part-{dead.pid}-1"
            kept = self.out / "gate" / f"{name}.part-{live.pid}-1"
            for part in (gone, kept):
                part.mkdir(parents=True)
            commands.commit_tree(ctx, repo, commit, ["pkg"], "gate")
            self.assertFalse(gone.exists())
            self.assertTrue(kept.exists())
        finally:
            live.kill()
            live.wait()

    def test_bug_text_lists_the_result_of_each_claim(self):
        bug = {"id": "b1", "function": "f", "claims": [1, 2], "what_goes_wrong": "w", "claim": "c",
               "result_now": "'one'", "caller": "x", "fix_idea": "i",
               "repros": [{"k": 1, "result_now": "'one'"}, {"k": 2, "result_now": "'two'"}]}
        text = commands.bug_text([bug])
        self.assertIn("Result now of claim 1: 'one'", text)
        self.assertIn("Result now of claim 2: 'two'", text)
        # A bug with no list of repros keeps the one result.
        text = commands.bug_text([dict(bug, repros=[])])
        self.assertIn("Result now: 'one'", text)

    def test_the_fix_briefs_do_not_pass_a_bug_that_the_worker_calls_by_design(self):
        from hpflow import briefs
        self.assertNotIn("shown to be by design", briefs.BUILD)
        self.assertIn("hpf waive", briefs.BUILD)
        self.assertNotIn("by design", briefs.JUDGE)

    @unittest.skipIf(sys.version_info < (3, 10), "sys.orig_argv is new in Python 3.10")
    def test_the_repro_does_not_see_the_interpreter_arguments_of_the_runner(self):
        repro = self.base / "r.py"
        repro.write_text("import sys\n\n\ndef run():\n    return repr(sys.orig_argv[1:] == sys.argv)\n",
                         encoding="utf-8")
        got = run_snippet(self.other, repro, self.base / "home", sys.executable)
        self.assertEqual(got.get("result"), "True", got)

    @unittest.skipIf(WINDOWS, "the watch runs only on POSIX")
    def test_the_watch_ends_the_repro_when_it_cannot_write_its_group_file(self):
        pid_file = self.base / "pid"
        code = f"import os, time\nopen({str(pid_file)!r}, 'w').write(str(os.getpid()))\ntime.sleep(60)\n"
        read, write = os.pipe()
        try:
            watch = subprocess.run([sys.executable, "-I", "-c", common.WATCHER, str(read),
                                    str(self.base / "gone" / "group"), "60", "null", sys.executable, "-c", code],
                                   pass_fds=(read,), capture_output=True, timeout=60)
        finally:
            os.close(read)
            os.close(write)
        self.assertNotEqual(watch.returncode, 0)
        deadline = time.time() + 10
        alive = True
        while alive and time.time() < deadline:
            try:
                os.kill(int(pid_file.read_text()), 0)
                time.sleep(0.1)
            except (ProcessLookupError, ValueError, FileNotFoundError):
                alive = False
        self.assertFalse(alive)

    def test_a_test_file_too_deep_for_the_parser_is_not_related(self):
        self.assertFalse(fixcheck.imports_module("x = " + "-" * 100000 + "1\n", "mod"))

    def test_a_root_test_that_imports_the_module_is_related_with_a_nested_tests_folder(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "pkg" / "mod.py").write_text("def f():\n    return 1\n", encoding="utf-8")
        (tree / "pkg" / "tests").mkdir()
        (tree / "tests").mkdir()
        (tree / "tests" / "test_util.py").write_text("from pkg.mod import f\n", encoding="utf-8")
        # Only an import counts in the root folder: this test has the name of the module and tests another one.
        (tree / "tests" / "test_mod.py").write_text("import json\n", encoding="utf-8")
        got = fixcheck.related_tests({"tests_dir": "pkg/tests"}, tree, "pkg/mod.py", tree / "pkg" / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_util.py"])

    def test_a_relative_import_of_a_helper_does_not_relate_a_module_of_the_same_name(self):
        tree = self.base / "wt"
        (tree / "app").mkdir(parents=True)
        (tree / "app" / "core.py").write_text("def f():\n    return 1\n", encoding="utf-8")
        (tree / "tests" / "core").mkdir(parents=True)
        (tree / "tests" / "core" / "helpers.py").write_text("x = 1\n", encoding="utf-8")
        (tree / "tests" / "core" / "test_other.py").write_text("from .helpers import x\n", encoding="utf-8")
        (tree / "tests" / "core" / "test_uses.py").write_text("from app.core import f\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "app/core.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_uses.py"])
        self.assertTrue(fixcheck.imports_module("from .. import f\n", "pkg", ("pkg", "tests"), ("pkg",)))
        self.assertTrue(fixcheck.imports_module("from .. import mod\n", "mod", ("pkg", "tests"), ("pkg", "mod")))


class RoundEightTest(Folder):
    def test_a_stopped_init_to_a_new_commit_refuses_the_snapshot_until_the_next_init(self):
        repo = tree_with(self.base / "repo", "X = 'old'\n")
        git_repo(repo)
        ctx = commands.Context(self.base / "out2", None)
        commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        (repo / "pkg" / "__init__.py").write_text("X = 'new'\n", encoding="utf-8")
        git_repo(repo)
        ctx.redo = True
        with mock.patch.object(commands, "write_json", side_effect=RuntimeError("stopped")):
            with self.assertRaises(RuntimeError):
                commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        with self.assertRaises(UsageError):
            ctx.src
        with self.assertRaises(UsageError):
            with slot.held(ctx.out):
                pass
        commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        self.assertEqual(self.text(ctx.src), "X = 'new'\n")

    def test_a_gate_tree_of_hpflow_0_7_is_not_used(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        commit = git_repo(repo)
        ctx = commands.Context(self.out, None)
        old = self.out / "gate" / f"{commit[:12]}-{common.digest('paths', 'pkg')[-8:]}"
        tree_with(old, "X = 'left by a 0.7 run'\n")
        tree = commands.commit_tree(ctx, repo, commit, ["pkg"], "gate")
        self.assertNotEqual(tree, old)
        self.assertEqual(self.text(tree), "X = 1\n")

    @unittest.skipIf(WINDOWS, "a pid is not tested on Windows")
    def test_a_dead_part_folder_that_another_gate_removes_is_no_error(self):
        dead = subprocess.Popen([sys.executable, "-c", "pass"])
        dead.wait()
        tree = self.out / "gate" / "abc-12345678"
        (tree.parent / f"{tree.name}.part-{dead.pid}-1").mkdir(parents=True)
        with mock.patch.object(slot, "remove", side_effect=FileNotFoundError):
            commands.remove_dead_parts(tree)

    def test_a_smudge_filter_relative_to_the_work_tree_runs(self):
        repo = self.base / "repo"
        repo.mkdir()
        (repo / "f.sh").write_text("#!/bin/sh\nsed s/raw/SMUDGED/\n", encoding="utf-8")
        (repo / "f.sh").chmod(0o755)
        (repo / ".gitattributes").write_text("*.txt filter=f\n", encoding="utf-8")
        (repo / "a.txt").write_text("raw\n", encoding="utf-8")
        commit = git_repo(repo)
        for key, value in (("filter.f.smudge", "./f.sh"), ("filter.f.required", "true")):
            subprocess.run(["git", "config", key, value], cwd=repo, check=True)
        if WINDOWS:
            self.skipTest("a shell script is not a filter command on Windows")
        dest = self.base / "dest"
        dest.mkdir()
        code, detail = common.write_commit(repo, commit, ["a.txt"], dest, self.base / "idx")
        self.assertEqual(code, 0, detail)
        self.assertEqual((dest / "a.txt").read_text(), "SMUDGED\n")

    def test_a_git_with_no_attr_source_writes_with_an_empty_work_tree(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        commit = git_repo(repo)
        real = common.git
        calls = []

        def old_git(repo, *args, **kw):
            calls.append(args[0])
            if args[0].startswith("--attr-source"):
                return 129, "unknown option: " + args[0]
            return real(repo, *args, **kw)
        dest = self.base / "dest"
        dest.mkdir()
        with mock.patch.object(common, "git", side_effect=old_git):
            code, detail = common.write_commit(repo, commit, ["pkg"], dest, self.base / "idx")
        self.assertEqual(code, 0, detail)
        self.assertEqual(self.text(dest), "X = 1\n")
        self.assertEqual(calls[-2:], [f"--attr-source={commit}", "checkout-index"])

    def test_a_module_that_raises_at_import_is_a_failed_import_and_not_an_error_of_run(self):
        tree = tree_with(self.base / "boom", "raise RuntimeError('boom')\n")
        repro = self.base / "r.py"
        repro.write_text("from pkg import X\n\n\ndef run():\n    return X\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), got.get("before_run"), bool(got.get("not_imported"))),
                         ("RuntimeError", True, True), got)
        ctx = commands.Context(self.out, None)
        with mock.patch.object(commands, "run_snippet", return_value=got):
            row = commands.repro_grade(ctx, repro, sys.executable, 60, "")
        self.assertEqual(row["reason"], "the repro cannot import the function: RuntimeError: boom")
        # An error that run() raises keeps its text.
        raised = {"ok": False, "error": "RuntimeError", "message": "boom"}
        with mock.patch.object(commands, "run_snippet", return_value=raised):
            row = commands.repro_grade(ctx, repro, sys.executable, 60, "")
        self.assertEqual(row["reason"], "run() raised RuntimeError: boom")

    def test_a_call_that_does_not_fit_in_a_thread_of_the_repro_is_flagged(self):
        tree = tree_with(self.base / "fn", "def save(a):\n    return a\n")
        repro = self.base / "r.py"
        repro.write_text(textwrap.dedent("""
            import threading
            from pkg import save


            def run():
                out = []

                def work():
                    try:
                        save(b=1)
                    except TypeError:
                        out.append("caught")
                t = threading.Thread(target=work)
                t.start()
                t.join()
                return out
        """), encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertTrue(got.get("not_bound"), got)

    def test_the_fix_check_drops_the_caches_that_the_snapshot_does_not_have(self):
        here = tree_with(self.base / "slot", "X = 1\n")
        snap = tree_with(self.base / "snap", "X = 1\n")
        (here / "pkg" / "__pycache__").mkdir()
        (here / "pkg" / "__pycache__" / "x.pyc").write_bytes(b"x")
        (here / "pkg" / "y.pyc").write_bytes(b"y")
        (here / "pkg" / ".pytest_cache").mkdir()
        (snap / "pkg" / ".pytest_cache").mkdir()
        fixcheck.drop_caches(here, snap)
        self.assertEqual(sorted(p.name for p in (here / "pkg").iterdir()), [".pytest_cache", "__init__.py"])

    def test_a_killed_init_of_hpflow_0_7_with_no_slot_records_a_snapshot(self):
        (self.out / "src.incomplete").write_text("")
        slot.remove(self.out / "src")
        slot.mark(self.out, None)
        self.assertIs(json.loads((self.out / slot.MARK).read_text())["snapshot"], True)


class RoundNineTest(Folder):
    def test_each_hold_starts_with_an_empty_home(self):
        home = self.out / slot.HOME
        repro = self.base / "r.py"
        repro.write_text(textwrap.dedent("""
            import os


            def run():
                mark = os.path.join(os.environ["HOME"], "state")
                seen = os.path.exists(mark)
                open(mark, "w").close()
                return seen
        """), encoding="utf-8")
        for tree in (None, self.other):
            with slot.held(self.out, tree) as here:
                got = run_snippet(here, repro, home, sys.executable)
            self.assertEqual(got.get("result"), "False", got)

    def test_a_top_level_error_of_the_repro_is_not_an_error_of_run(self):
        repro = self.base / "r.py"
        repro.write_text("raise ValueError('setup failed')\n\n\ndef run():\n    return 1\n", encoding="utf-8")
        ctx = commands.Context(self.out, None)
        row = commands.repro_grade(ctx, repro, sys.executable, 60, "")
        self.assertEqual(row["reason"], "the repro failed before run() was called: ValueError: setup failed")

    def test_two_path_lists_that_join_to_one_text_get_two_trees(self):
        repo = self.base / "repo"
        for name in ("a", "b", "a|b"):
            if WINDOWS and "|" in name:
                continue
            (repo / name).mkdir(parents=True)
            (repo / name / "x.py").write_text(f"N = {name!r}\n", encoding="utf-8")
        if WINDOWS:
            self.skipTest("a | is not a file name on Windows")
        commit = git_repo(repo)
        ctx = commands.Context(self.out, None)
        one = commands.commit_tree(ctx, repo, commit, ["a", "b"], "gate")
        two = commands.commit_tree(ctx, repo, commit, ["a|b"], "gate")
        self.assertNotEqual(one, two)
        self.assertEqual(sorted(p.name for p in two.iterdir()), ["a|b"])

    def test_the_repro_has_its_own_file_name(self):
        repro = self.base / "r.py"
        repro.write_text("def run():\n    return __file__\n", encoding="utf-8")
        got = run_snippet(self.other, repro, self.base / "home", sys.executable)
        self.assertEqual(got.get("result"), str(repro.resolve()), got)

    @unittest.skipIf(WINDOWS, "a link needs a privilege on Windows")
    def test_the_fix_check_keeps_a_dangling_bytecode_link_of_the_snapshot(self):
        here = tree_with(self.base / "slot", "")
        snap = tree_with(self.base / "snap", "")
        for tree in (here, snap):
            (tree / "pkg" / "gone.pyc").symlink_to(tree / "missing")
        fixcheck.drop_caches(here, snap)
        self.assertTrue(os.path.lexists(here / "pkg" / "gone.pyc"))

    @unittest.skipIf(sys.version_info < (3, 10), "Python 3.9 has no list of the standard library modules")
    def test_an_import_of_the_standard_library_does_not_relate_a_module_of_the_same_name(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "pkg" / "path.py").write_text("X = 1\n", encoding="utf-8")
        (tree / "tests").mkdir()
        (tree / "tests" / "test_other.py").write_text("import os.path\nfrom os import path\n", encoding="utf-8")
        (tree / "tests" / "test_uses.py").write_text("from pkg import path\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "pkg/path.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_uses.py"])
        # A module of the tree with the name of a standard library module still counts.
        (tree / "json.py").write_text("X = 1\n", encoding="utf-8")
        (tree / "tests" / "test_json_user.py").write_text("import json\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "json.py", tree / "tests" / "test_new.py")
        self.assertIn("test_json_user.py", [t.name for t in got])

    def test_the_build_brief_says_when_the_check_fails_for_a_bug_by_design(self):
        from hpflow import briefs
        self.assertIn("fails for that bug while its repro gives the listed result", briefs.BUILD)


class RoundTenTest(Folder):
    def test_a_lazy_import_that_fails_in_the_code_is_an_error_of_run(self):
        tree = tree_with(self.base / "lazy", "def f():\n    from pkg import broken\n    return broken\n")
        (tree / "pkg" / "broken.py").write_text("missing_name\n", encoding="utf-8")
        repro = self.base / "r.py"
        repro.write_text("from pkg import f\n\n\ndef run():\n    return f()\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), got.get("in_code"), bool(got.get("not_imported"))), ("NameError", True, True))
        ctx = commands.Context(self.out, None)
        with mock.patch.object(commands, "run_snippet", return_value=got):
            row = commands.repro_grade(ctx, repro, sys.executable, 60, "")
        self.assertTrue(row["reason"].startswith("run() raised NameError"), row)

    def test_an_error_of_the_top_level_of_the_repro_does_not_close_a_bug(self):
        got = {"ok": False, "error": "KeyError", "message": "'x'", "before_run": True}
        self.assertEqual(common.repro_state(got, "'old'", []), "unknown")
        # An error that run() raised is still a new result.
        self.assertEqual(common.repro_state({"ok": False, "error": "KeyError", "message": "'x'"}, "'old'", []), "new")

    def test_a_folder_deeper_than_path_max_is_removed(self):
        if WINDOWS:
            self.skipTest("the limit of a path differs on Windows")
        top = self.base / "deep"
        top.mkdir()
        here = top
        # Each step goes in by a relative name, so the full path can be longer than PATH_MAX.
        cwd = os.getcwd()
        try:
            os.chdir(top)
            for _ in range(int(os.pathconf("/", "PC_PATH_MAX")) // 100 + 2):
                os.mkdir("d" * 99)
                os.chdir("d" * 99)
        finally:
            os.chdir(cwd)
        slot.remove(here)
        self.assertFalse(here.exists())

    @unittest.skipIf(sys.version_info < (3, 10), "Python 3.9 has no list of the standard library modules")
    def test_a_test_of_a_deleted_module_with_a_standard_library_name_is_related(self):
        tree = self.base / "wt"
        (tree / "tests").mkdir(parents=True)
        (tree / "tests" / "test_api.py").write_text("import secrets\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "secrets.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_api.py"])


class RoundElevenTest(Folder):
    def test_the_fix_scope_has_the_test_folders_above_the_file(self):
        ctx = commands.Context(self.out, None)
        audit = {"paths": ["pkg"]}
        scope = commands.fix_scope(ctx, audit, "pkg/sub/mod.py")
        for entry in ("pkg/**", "tests/**", "test/**", "testing/**", "pkg/sub/tests/**"):
            self.assertIn(entry, scope)
        self.assertEqual(commands.fix_scope(ctx, audit), ["pkg/**", "tests/**"])

    def test_a_regression_whose_call_no_longer_fits_is_kept(self):
        ctx = commands.Context(self.out, None)
        row = {"grade": 1, "result": "'TypeError'", "run_result": {"ok": True, "result": "'TypeError'", "not_bound": True}}
        before = {"ok": True, "result": "'TypeError'"}
        with mock.patch.object(commands, "repro_grade", return_value=dict(row)), \
                mock.patch.object(commands, "run_snippet", return_value=before):
            got = commands.change_grade(ctx, self.other, self.base / "r.py", "regression", sys.executable, 60, "")
        self.assertEqual(got["grade"], 1, got)
        row["run_result"].pop("not_bound")
        with mock.patch.object(commands, "repro_grade", return_value=dict(row)), \
                mock.patch.object(commands, "run_snippet", return_value=before):
            got = commands.change_grade(ctx, self.other, self.base / "r.py", "regression", sys.executable, 60, "")
        self.assertEqual(got["grade"], 0, got)

    def test_each_init_writes_its_snapshot_in_a_folder_of_its_own(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        git_repo(repo)
        ctx = commands.Context(self.base / "out2", None)
        seen = []
        real = commands.write_commit

        def write(root, commit, paths, dest, index):
            seen.append(dest)
            return real(root, commit, paths, dest, index)
        with mock.patch.object(commands, "write_commit", side_effect=write):
            commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
            ctx.redo = True
            commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        self.assertNotEqual(seen[0], seen[1])
        self.assertEqual(self.text(ctx.src), "X = 1\n")
        self.assertEqual([p.name for p in ctx.out.glob("snapshot.new*")], [])

    @unittest.skipIf(WINDOWS, "a mode does not take the rights on Windows")
    def test_a_slot_folder_with_no_rights_is_copied_into_a_lost_snapshot_of_0_7(self):
        (self.out / slot.MARK).unlink(missing_ok=True)
        slot.remove(self.out / slot.SNAPSHOT)
        shut = self.out / slot.SLOT / "pkg" / "shut"
        shut.mkdir()
        (shut / "x.py").write_text("Y = 1\n", encoding="utf-8")
        shut.chmod(0)
        try:
            common.write_json(self.out / "audit.json", {"repo": str(self.base / "no-repo"), "commit": "0" * 40, "paths": ["pkg"]})
            snap = slot.snapshot(self.out)
            self.assertEqual((snap / "pkg" / "shut" / "x.py").read_text(), "Y = 1\n")
        finally:
            if shut.exists():
                shut.chmod(0o755)

    @unittest.skipIf(WINDOWS, "a mode does not take the rights on Windows")
    def test_each_hold_gives_the_slot_and_the_home_the_mode_of_a_new_folder(self):
        home = self.out / slot.HOME
        repro = self.base / "r.py"
        repro.write_text(textwrap.dedent("""
            import os, stat


            def run():
                home = os.environ["HOME"]
                got = (oct(stat.S_IMODE(os.stat(home).st_mode)), oct(stat.S_IMODE(os.stat(".").st_mode)))
                os.chmod(home, 0o700)
                os.chmod(".", 0o700)
                return got
        """), encoding="utf-8")
        results = []
        for _ in range(2):
            with slot.held(self.out) as here:
                results.append(run_snippet(here, repro, home, sys.executable).get("result"))
        self.assertEqual(results[0], results[1])

    def test_a_folder_that_held_only_bytecode_goes(self):
        here = tree_with(self.base / "slot", "")
        snap = tree_with(self.base / "snap", "")
        (here / "pkg" / "old" / "__pycache__").mkdir(parents=True)
        (here / "pkg" / "old" / "__pycache__" / "m.pyc").write_bytes(b"x")
        (here / "pkg" / "kept").mkdir()
        (snap / "pkg" / "kept").mkdir()
        fixcheck.drop_caches(here, snap)
        self.assertEqual(sorted(p.name for p in (here / "pkg").iterdir()), ["__init__.py", "kept"])

    @unittest.skipIf(WINDOWS, "a link needs a privilege on Windows")
    def test_a_dangling_test_link_is_no_error(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "tests").mkdir()
        (tree / "tests" / "test_gone.py").symlink_to(tree / "missing.py")
        (tree / "tests" / "test_pkg.py").write_text("import pkg\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "pkg/__init__.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_pkg.py"])

    def test_a_product_module_below_a_testing_folder_is_a_changed_module(self):
        self.assertFalse(fixcheck.is_test_name("pkg/testing/helpers.py"))
        self.assertTrue(fixcheck.is_test_name("pkg/tests/test_x.py"))
        self.assertTrue(fixcheck.is_test_name("conftest.py"))

    def test_a_module_of_the_tree_with_the_name_of_one_that_the_runner_loads_is_the_module_of_the_tree(self):
        tree = self.base / "tok"
        tree.mkdir()
        (tree / "token.py").write_text("def make_token():\n    return 'tree'\n", encoding="utf-8")
        repro = self.base / "r.py"
        repro.write_text("from token import make_token\n\n\ndef run():\n    return make_token()\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual(got.get("result"), "tree", got)

    @unittest.skipIf(WINDOWS, "a link needs a privilege on Windows")
    def test_a_python_path_with_dots_after_a_link_is_kept_as_given(self):
        real = self.base / "real" / "bin"
        real.mkdir(parents=True)
        os.symlink(sys.executable, self.base / "real" / "py")
        (self.base / "link").symlink_to(real)
        given = str(self.base / "link" / ".." / "py")
        self.assertEqual(common.find_python(given, self.base), given)


class RoundTwelveTest(Folder):
    def test_a_base_run_that_misses_a_module_of_the_new_source_did_not_reach_the_code(self):
        new = tree_with(self.base / "new", "")
        (new / "addon.py").write_text("X = 1\n", encoding="utf-8")
        repro = self.base / "r.py"
        repro.write_text(textwrap.dedent("""
            def run():
                try:
                    import addon
                except ImportError:
                    return "load failed"
                return "ok"
        """), encoding="utf-8")
        got = run_snippet(self.other, repro, self.base / "home", sys.executable, also=[new])
        self.assertTrue(got.get("not_imported"), got)
        got = run_snippet(self.other, repro, self.base / "home", sys.executable)
        self.assertFalse(got.get("not_imported"), got)

    @unittest.skipIf(WINDOWS, "a shell script is no program on Windows")
    def test_a_program_whose_output_does_not_decode_is_a_usage_error(self):
        prog = self.base / "bad"
        prog.write_text("#!/bin/sh\nprintf '\\377\\376'\n", encoding="utf-8")
        prog.chmod(0o755)
        with self.assertRaises(UsageError):
            common.find_python(str(prog), self.base)

    def test_a_module_in_a_folder_that_is_no_package_is_not_the_standard_library(self):
        tree = self.base / "wt"
        (tree / "scripts").mkdir(parents=True)
        (tree / "scripts" / "statistics.py").write_text("X = 1\n", encoding="utf-8")
        (tree / "tests").mkdir()
        (tree / "tests" / "test_stats.py").write_text("import statistics\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "scripts/statistics.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_stats.py"])

    def test_a_test_in_a_declared_encoding_is_read_as_python_reads_it(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "tests").mkdir()
        (tree / "tests" / "test_l1.py").write_bytes(b"# -*- coding: latin-1 -*-\nimport pkg\nn\xe9 = 1\n")
        got = fixcheck.related_tests({}, tree, "pkg/__init__.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_l1.py"])

    def test_a_failed_git_write_leaves_nothing_in_the_copy_of_the_slot(self):
        repo = tree_with(self.base / "repo", "")
        (repo / "pkg" / "a.py").write_text("A = 'commit'\n", encoding="utf-8")
        commit = git_repo(repo)
        (self.out / slot.MARK).unlink(missing_ok=True)
        slot.remove(self.out / slot.SNAPSHOT)
        common.write_json(self.out / "audit.json", {"repo": str(repo), "commit": commit, "paths": ["pkg"]})
        real = slot.write_commit

        def partial(root, c, paths, dest, index):
            real(root, c, paths, dest, index)
            return 1, "the filter failed"
        with mock.patch.object(slot, "write_commit", side_effect=partial):
            snap = slot.snapshot(self.out)
        self.assertFalse((snap / "pkg" / "a.py").exists())


class RoundThirteenTest(Folder):
    def test_a_long_path_gets_a_short_slug(self):
        file = "pkg/" + "/".join(["a_very_long_folder_name_of_the_package"] * 8) + "/mod.py"
        slug = commands.slug_of(file)
        self.assertLessEqual(len(slug), commands.SLUG_MAX + 9)
        self.assertNotEqual(slug, commands.slug_of(file.replace("mod.py", "other.py")))
        self.assertEqual(commands.slug_of("pkg/mod.py"), "pkg-mod")

    def test_a_helper_that_the_top_level_of_a_failing_module_calls_is_a_part_of_its_import(self):
        tree = tree_with(self.base / "load", "def _load():\n    return missing\n\n\nX = _load()\n")
        repro = self.base / "r.py"
        repro.write_text("def run():\n    from pkg import X\n    return X\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), bool(got.get("not_imported")), got.get("in_code")), ("NameError", True, None))

    def test_an_encoding_text_below_the_second_line_of_a_file_with_cr_line_ends_does_not_count(self):
        data = "# a\rx = 1\rs = 'coding: latin-1'\ry = 'é'\r".encode("utf-8")
        self.assertEqual(common.decode_source(data), "# a\rx = 1\rs = 'coding: latin-1'\ry = 'é'\r")
        self.assertEqual(common.decode_source(b"# -*- coding: latin-1 -*-\nn\xe9 = 1\n"), "# -*- coding: latin-1 -*-\nné = 1\n")

    @unittest.skipIf(WINDOWS, "a shell script is no program on Windows")
    def test_a_python_that_prints_at_its_start_is_python_3(self):
        prog = self.base / "py"
        prog.write_text(f'#!/bin/sh\necho "a line of a .pth file"\nexec {shlex.quote(sys.executable)} "$@"\n', encoding="utf-8")
        prog.chmod(0o755)
        self.assertEqual(common.find_python(str(prog), self.base), str(prog))

    @unittest.skipIf(sys.version_info < (3, 10), "Python 3.9 has no list of the standard library modules")
    def test_a_package_with_a_standard_library_name_in_a_folder_that_is_no_package(self):
        tree = self.base / "wt"
        (tree / "scripts" / "statistics").mkdir(parents=True)
        (tree / "scripts" / "statistics" / "__init__.py").write_text("X = 1\n", encoding="utf-8")
        (tree / "tests").mkdir()
        (tree / "tests" / "test_stats.py").write_text("import statistics\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "scripts/statistics/__init__.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_stats.py"])

    def test_a_test_folder_is_found_in_its_spelling_on_disk(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "Tests").mkdir()
        (tree / "Tests" / "test_pkg.py").write_text("import pkg\n", encoding="utf-8")
        self.assertEqual(common.disk_spelling(tree, "tests/x.py").as_posix(),
                         "Tests/x.py" if (tree / "tests").exists() else "tests/x.py")
        got = fixcheck.related_tests({}, tree, "pkg/__init__.py", tree / "Tests" / "test_new.py")
        # On a file system that keeps case (Linux), `Tests` is another folder than `tests`.
        self.assertEqual([t.relative_to(tree).as_posix() for t in got],
                         ["Tests/test_pkg.py"] if (tree / "tests").exists() else [])


class RoundFourteenTest(Folder):
    def test_a_waiver_holds_for_the_same_claims_under_a_new_id(self):
        waivers = {"OLD": {"reason": "r", "claim_keys": ["k2", "k1"]}}
        self.assertTrue(commands.waived(waivers, {"id": "NEW", "claim_keys": ["k1", "k2"]}))
        self.assertFalse(commands.waived(waivers, {"id": "NEW", "claim_keys": ["k1"]}))
        # A waiver of 0.7.0 has no keys and holds only for its id.
        self.assertFalse(commands.waived({"OLD": {"reason": "r", "claim_keys": None}}, {"id": "NEW", "claim_keys": ["k1"]}))

    def test_a_waiver_of_a_shared_id_holds_for_each_bug_of_it(self):
        bugs = [{"id": "A", "claim_keys": ["k1"]}, {"id": "A", "claim_keys": ["k2"]}]
        common.write_json(self.out / "confirmed.json", bugs)
        commands.cmd_waive(commands.Context(self.out, None), "A", "by design", None)
        waivers = json.loads((self.out / "waivers.json").read_text())
        self.assertEqual([commands.waived(waivers, b) for b in bugs], [True, True])

    def test_a_test_folder_above_the_file_is_in_the_scope_in_its_spelling_on_disk(self):
        tree = tree_with(self.base / "wt", "")
        (tree / "pkg" / "Tests").mkdir()
        scope = commands.fix_scope(commands.Context(self.out, None), {"paths": ["pkg/__init__.py"]}, "pkg/__init__.py",
                                   tree=tree)
        self.assertIn("pkg/Tests/**" if (tree / "pkg" / "tests").exists() else "pkg/tests/**", scope)

    def test_two_inits_of_one_folder_do_not_overlap(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        git_repo(repo)
        ctx = commands.Context(self.base / "out2", None)
        commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)
        held = threading.Event()
        free = threading.Event()

        def hold():
            with slot.file_lock(ctx.out / slot.INIT_LOCK):
                held.set()
                free.wait(5)
        t = threading.Thread(target=hold)
        t.start()
        held.wait(5)
        done = []
        other = threading.Thread(target=lambda: done.append(commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)))
        other.start()
        time.sleep(0.3)
        self.assertEqual(done, [])
        free.set()
        other.join(10)
        t.join(5)
        self.assertEqual(len(done), 1)

    def test_a_failed_init_of_a_new_folder_leaves_no_folder(self):
        out = self.base / "never"
        with self.assertRaises(UsageError):
            commands.cmd_init(commands.Context(out, None), str(self.base / "no-repo"), "HEAD", None, None, None)
        self.assertFalse(out.exists())

    def test_a_caught_read_of_a_name_that_a_module_of_the_tree_does_not_have_did_not_reach_the_code(self):
        tree = tree_with(self.base / "old", "X = 1\n")
        repro = self.base / "r.py"
        repro.write_text(textwrap.dedent("""
            import pkg


            def run():
                try:
                    pkg.helper()
                except AttributeError:
                    return "report written: False"
                return "report written: True"
        """), encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertTrue(got.get("not_imported"), got)
        # An AttributeError that the code raises in its own frame is an error of the code.
        code = tree_with(self.base / "own", "def helper():\n    raise AttributeError(\"module 'pkg' has no attribute 'x'\")\n")
        got = run_snippet(code, repro, self.base / "home", sys.executable)
        self.assertFalse(got.get("not_imported"), got)

    @unittest.skipIf(WINDOWS, "a shell script is no program on Windows")
    def test_a_python_whose_start_text_has_no_line_end_is_python_3(self):
        prog = self.base / "py"
        prog.write_text(f"#!/bin/sh\nprintf 'no line end'\nexec {shlex.quote(sys.executable)} \"$@\"\n", encoding="utf-8")
        prog.chmod(0o755)
        self.assertEqual(common.find_python(str(prog), self.base), str(prog))

    @unittest.skipIf(WINDOWS, "a link needs a privilege on Windows")
    def test_a_venv_python_whose_target_is_gone_is_a_usage_error(self):
        root = self.base / "proj"
        (root / ".venv" / "bin").mkdir(parents=True)
        (root / ".venv" / "bin" / "python").symlink_to(self.base / "gone" / "python3")
        with self.assertRaises(UsageError):
            common.find_python(None, root)

    @unittest.skipIf(sys.version_info < (3, 10), "Python 3.9 has no list of the standard library modules")
    def test_a_submodule_of_a_package_with_a_standard_library_name_relates_its_tests(self):
        tree = self.base / "wt"
        (tree / "scripts" / "email").mkdir(parents=True)
        (tree / "scripts" / "email" / "__init__.py").write_text("", encoding="utf-8")
        (tree / "scripts" / "email" / "sender.py").write_text("def send():\n    pass\n", encoding="utf-8")
        (tree / "tests").mkdir()
        (tree / "tests" / "test_mail.py").write_text("from email.sender import send\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "scripts/email/sender.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_mail.py"])

    @unittest.skipIf(WINDOWS, "no flock on Windows")
    def test_the_copy_child_holds_the_lock_of_the_slot(self):
        seen = []
        real = common.run_group

        def spy(cmd, *a, **kw):
            seen.append(tuple(kw.get("pass_fds") or ()))
            return real(cmd, *a, **kw)
        with mock.patch.object(common, "run_group", side_effect=spy):
            with slot.held(self.out, self.other):
                pass
        if sys.platform == "darwin":
            self.assertTrue(seen and all(seen), seen)
        self.assertEqual(slot.held_fds(), ())

    def test_the_fix_check_runs_the_repro_file_that_review_ran(self):
        info = self.base / "info"
        info.mkdir()
        review = self.base / "review" / "finding_1.py"
        review.parent.mkdir()
        review.write_text("def run():\n    return __file__\n", encoding="utf-8")
        (info / "A_claim_1.py").write_bytes(review.read_bytes())
        tree = tree_with(self.base / "wt", "")
        spec = {"file": "pkg/__init__.py", "test_file": "tests/t.py", "python": sys.executable,
                "test_cmd": "{python} -c pass", "src": str(self.out / slot.SNAPSHOT), "paths": ["pkg"],
                "bugs": [{"id": "A", "repros": [{"k": 1, "file": "A_claim_1.py", "path": str(review),
                                                 "result_now": str(review.resolve())}]}]}
        (info / "spec.json").write_text(json.dumps(spec), encoding="utf-8")
        got = fixcheck.check(info, tree)
        self.assertTrue(any("still gives the old result" in p for p in got["problems"]), got)


class RoundFifteenTest(Folder):
    def test_a_fix_record_of_two_bugs_with_one_id_matches_each(self):
        r = {"claim_keys": {"A": ["k2"]}, "claim_key_sets": {"A": [["k1"], ["k2"]]}}
        self.assertEqual([commands.fix_matches(self.out, r, {"id": "A", "claim_keys": k}) for k in (["k1"], ["k2"], ["k3"])],
                         [True, True, False])

    def test_an_older_fix_record_of_two_bugs_with_one_id_matches_each_by_its_repro_files(self):
        info = self.out / "fixinfo" / "s"
        info.mkdir(parents=True)
        (info / "a1.py").write_text("one", encoding="utf-8")
        (info / "a2.py").write_text("two", encoding="utf-8")
        common.write_json(info / "spec.json", {"file": "pkg/m.py", "bugs": [{"id": "A", "repros": [{"file": "a1.py"}]},
                                                                           {"id": "A", "repros": [{"file": "a2.py"}]}]})
        r = {"slug": "s", "file": "pkg/m.py", "bugs": ["A"]}
        got = []
        for text in ("one", "two"):
            repro = self.base / f"{text}.py"
            repro.write_text(text, encoding="utf-8")
            got.append(commands.fix_matches(self.out, r, {"id": "A", "claim_keys": ["k"], "repros": [{"path": str(repro)}]}))
        self.assertEqual(got, [True, True])

    def test_a_failed_snapshot_write_of_a_new_folder_leaves_no_folder(self):
        repo = tree_with(self.base / "repo", "X = 1\n")
        git_repo(repo)
        out = self.base / "never"
        with mock.patch.object(commands, "write_commit", return_value=(1, "the filter failed")):
            with self.assertRaises(commands.StepError):
                commands.cmd_init(commands.Context(out, None), str(repo), "HEAD", None, None, None)
        self.assertFalse(out.exists())

    def test_a_new_waiver_under_an_id_keeps_the_waiver_of_other_claims(self):
        common.write_json(self.out / "confirmed.json", [{"id": "A", "claim_keys": ["k1"]}])
        commands.cmd_waive(commands.Context(self.out, None), "A", "first", None)
        common.write_json(self.out / "confirmed.json", [{"id": "A", "claim_keys": ["k2"]}, {"id": "B", "claim_keys": ["k1"]}])
        commands.cmd_waive(commands.Context(self.out, None), "A", "second", None)
        waivers = json.loads((self.out / "waivers.json").read_text())
        self.assertEqual((commands.waiver_of(waivers, {"id": "B", "claim_keys": ["k1"]}) or {}).get("reason"), "first")
        self.assertEqual((commands.waiver_of(waivers, {"id": "A", "claim_keys": ["k2"]}) or {}).get("reason"), "second")

    @unittest.skipIf(sys.version_info < (3, 10), "Python 3.9 gives no object with an AttributeError")
    def test_a_caught_read_of_a_method_that_a_class_of_the_tree_does_not_have_did_not_reach_the_code(self):
        tree = tree_with(self.base / "cls", "class C:\n    def new_name(self):\n        return 1\n")
        repro = self.base / "r.py"
        repro.write_text("from pkg import C\n\n\ndef run():\n    try:\n        return C().old_name()\n"
                         "    except AttributeError as e:\n        return repr(e)\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual(common.repro_state(got, "'old'", []), "unknown", got)

    def test_a_caught_failed_import_and_then_another_error_did_not_reach_the_code(self):
        tree = tree_with(self.base / "imp", "raise RuntimeError('broken')\n")
        repro = self.base / "r.py"
        repro.write_text("def run():\n    try:\n        import pkg\n    except RuntimeError:\n        pass\n"
                         "    raise ValueError('after')\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), common.repro_state(got, "'old'", [])), ("ValueError", "unknown"), got)

    def test_a_wrong_star_call_of_the_code_is_an_error_of_the_code(self):
        tree = tree_with(self.base / "star", "def pair(a, b):\n    return a, b\n\n\ndef parse(line):\n"
                                             "    return pair(*line.split('='))\n")
        repro = self.base / "r.py"
        repro.write_text("from pkg import parse\n\n\ndef run():\n    return parse('a=b=c')\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), common.repro_state(got, "'old'", [])), ("TypeError", "new"), got)

    @unittest.skipIf(WINDOWS, "a link needs a privilege on Windows")
    def test_a_venv_folder_link_whose_target_is_gone_is_a_usage_error(self):
        root = self.base / "proj"
        root.mkdir()
        (root / ".venv").symlink_to(self.base / "gone-venv")
        with self.assertRaises(UsageError):
            common.find_python(None, root)

    @unittest.skipIf(sys.version_info < (3, 10), "Python 3.9 has no list of the standard library modules")
    def test_a_test_of_a_deleted_package_with_a_standard_library_name_is_related(self):
        tree = self.base / "wt"
        (tree / "scripts").mkdir(parents=True)
        (tree / "tests").mkdir()
        (tree / "tests" / "test_stats.py").write_text("import statistics\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "scripts/statistics/__init__.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.name for t in got], ["test_stats.py"])


class RoundSixteenTest(Folder):
    @unittest.skipIf(WINDOWS or os.geteuid() == 0, "a mode does not stop a read on Windows or of root")
    def test_an_unreadable_file_of_an_old_slot_is_still_copied_into_the_snapshot(self):
        locked = self.out / "src" / "pkg" / "data.txt"
        locked.write_text("d", encoding="utf-8")
        locked.chmod(0)
        snap = slot.snapshot(self.out)
        self.assertEqual((snap / "pkg" / "data.txt").read_text(encoding="utf-8"), "d")

    def test_a_second_waiver_of_a_once_shared_id_keeps_the_waiver_of_the_other_bug(self):
        common.write_json(self.out / "confirmed.json", [{"id": "A", "claim_keys": ["k1"]}, {"id": "A", "claim_keys": ["k2"]}])
        commands.cmd_waive(commands.Context(self.out, None), "A", "first", None)
        common.write_json(self.out / "confirmed.json", [{"id": "A", "claim_keys": ["k1"]}, {"id": "B", "claim_keys": ["k2"]}])
        commands.cmd_waive(commands.Context(self.out, None), "A", "second", None)
        waivers = json.loads((self.out / "waivers.json").read_text())
        self.assertEqual((commands.waiver_of(waivers, {"id": "B", "claim_keys": ["k2"]}) or {}).get("reason"), "first")
        self.assertEqual((commands.waiver_of(waivers, {"id": "A", "claim_keys": ["k1"]}) or {}).get("reason"), "second")

    def test_a_test_of_the_same_name_in_another_subpackage_is_related_only_by_an_import(self):
        tree = self.base / "wt"
        for sub in ("a", "b"):
            (tree / "pkg" / sub / "tests").mkdir(parents=True)
            (tree / "pkg" / sub / "mod.py").write_text("X = 1\n", encoding="utf-8")
        (tree / "pkg" / "b" / "tests" / "test_mod.py").write_text("from pkg.b import mod\n", encoding="utf-8")
        (tree / "pkg" / "c").mkdir()
        (tree / "pkg" / "c" / "test_use.py").write_text("from pkg.a import mod\n", encoding="utf-8")
        got = fixcheck.related_tests({}, tree, "pkg/a/mod.py", tree / "tests" / "test_new.py")
        self.assertEqual([t.relative_to(tree).as_posix() for t in got], ["pkg/c/test_use.py"])


class RoundSeventeenTest(Folder):
    def test_a_repro_that_calls_run_at_its_top_level_reached_the_code(self):
        tree = tree_with(self.base / "t", "def f():\n    raise ValueError('bad')\n")
        repro = self.base / "r.py"
        repro.write_text("from pkg import f\n\n\ndef run():\n    return f()\n\n\nrun()\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), got.get("before_run"), common.repro_state(got, "'old'", [])),
                         ("ValueError", None, "new"), got)
        # An error before run() is still before it.
        repro.write_text("raise ValueError('top')\n\n\ndef run():\n    return 1\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertTrue(got.get("before_run"), got)

    def test_a_test_file_with_the_prefix_and_the_suffix_does_not_match_a_module_named_test(self):
        self.assertEqual(fixcheck.test_name("test_foo_test"), "foo")


class RoundEighteenTest(Folder):
    def test_a_failed_init_in_a_folder_that_another_init_made_leaves_no_folder(self):
        out = self.base / "raced"
        # Another `init` made the folder and failed: only the lock files are left.
        (out / slot.STATE).mkdir(parents=True)
        (out / slot.LOCK).touch()
        with self.assertRaises(UsageError):
            commands.cmd_init(commands.Context(out, None), str(self.base / "no-repo"), "HEAD", None, None, None)
        self.assertFalse(out.exists())

    def test_a_failed_init_keeps_a_folder_with_an_audit(self):
        out = self.base / "kept"
        out.mkdir()
        (out / "audit.json").write_text("{}", encoding="utf-8")
        with self.assertRaises(UsageError):
            commands.cmd_init(commands.Context(out, None), str(self.base / "no-repo"), "HEAD", None, None, None)
        self.assertTrue((out / "audit.json").exists())


class CiAuditTest(Folder):
    def test_an_attribute_error_of_a_function_of_the_tree_is_a_new_result(self):
        tree = tree_with(self.base / "t", "def f():\n    return None.size\n")
        repro = self.base / "r.py"
        repro.write_text("from pkg import f\n\n\ndef run():\n    return f()\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual((got.get("error"), got.get("in_code"), common.repro_state(got, "'old'", [])),
                         ("AttributeError", True, "new"), got)
        # The same error class from the repro itself is no answer of the code.
        repro.write_text("import pkg\n\n\ndef run():\n    return None.size\n", encoding="utf-8")
        got = run_snippet(tree, repro, self.base / "home", sys.executable)
        self.assertEqual(common.repro_state(got, "'old'", []), "unknown", got)


# A function whose result holds the path of its module in the forms that the path mapping of hpflow 0.7 read,
# and in one that it could not read: two stray apostrophes around the path.
PATHS = textwrap.dedent('''
    import os


    def where():
        f = __file__
        return [f, repr(f), "it's '%s isn't" % f, "'%s'" % f, os.fsencode(f), {"p": f}]
''')


class PlainTextTest(unittest.TestCase):
    """A result is compared as plain text, as each tree runs at one path."""

    def test_a_result_with_a_path_in_any_form_is_the_same_on_another_tree(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            # A folder name that repr() escapes, with an apostrophe.
            out = Path(tmp).resolve() / "it's\xa0audit"
            tree_with(out / "src", PATHS)
            other = tree_with(Path(tmp).resolve() / "other", PATHS)
            repro = Path(tmp) / "r.py"
            repro.write_text("def run():\n    import pkg\n    return repr(pkg.where())\n", encoding="utf-8")
            with slot.held(out) as here:
                before = run_snippet(here, repro, out / "home", sys.executable)
            with slot.held(out, other) as here:
                after = run_snippet(here, repro, out / "home", sys.executable)
            self.assertTrue(before["ok"], before)
            self.assertIn("audit/src/pkg", before["result"].replace("\\\\", "/"))
            self.assertEqual(after["result"], before["result"])


class ParallelFixCheckTest(unittest.TestCase):
    """Fix checks of several worktrees run at one time, each in its own process, on one audit folder."""

    def test_parallel_fix_checks_each_get_their_own_tree(self):
        code = "from pathlib import Path\n\n\ndef label():\n    return Path(__file__).read_text()[:20]\n"
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            base = Path(tmp).resolve()
            out = base / "audit"
            tree_with(out / "src", code)
            snap = slot.snapshot(out)
            infos = []
            for i, fixed in enumerate([True, False, True, False]):
                tree = tree_with(base / f"wt{i}", code + ("\n# fixed\n" if fixed else ""))
                if fixed:
                    (tree / "pkg" / "__init__.py").write_text("def label():\n    return 'fixed %d'\n" % i)
                (tree / "tests").mkdir()
                (tree / "tests" / "test_new.py").write_text("import unittest\n\n\nclass T(unittest.TestCase):\n"
                                                            "    def test_x(self):\n        pass\n")
                info = base / f"info{i}"
                info.mkdir()
                (info / "r.py").write_text("import time\n\n\ndef run():\n    import pkg\n    time.sleep(0.2)\n"
                                           "    return repr(pkg.label())\n")
                with slot.held(out) as here:
                    now = run_snippet(here, info / "r.py", out / "home", sys.executable)["result"]
                (info / "spec.json").write_text(json.dumps({
                    "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
                    "test_cmd": "{python} -m unittest {tests}", "src": str(snap), "paths": ["pkg"],
                    "bugs": [{"id": f"b{i}", "repros": [{"file": "r.py", "result_now": now, "result_flags": []}]}]}))
                infos.append((info, tree, fixed))
            procs = [(subprocess.Popen([sys.executable, "-m", "hpflow.fixcheck", str(info)], cwd=str(tree),
                                       env=dict(os.environ, PYTHONPATH=str(TOOL)), stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE, text=True), fixed) for info, tree, fixed in infos]
            for p, fixed in procs:
                stdout, stderr = p.communicate(timeout=300)
                verdict = json.loads(stdout)["verdict"]
                self.assertEqual(verdict, "accept" if fixed else "reject", stdout + stderr)
            self.assertEqual(slot.holds(out), slot.HOLDS_SNAPSHOT)
            self.assertEqual((out / "src" / "pkg" / "__init__.py").read_text(), code)


class ContextTest(unittest.TestCase):
    def test_the_snapshot_of_a_context_is_the_fixed_snapshot_folder(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            out = Path(tmp).resolve()
            tree_with(out / "src", "X = 1\n")
            ctx = commands.Context(out, None)
            self.assertEqual(ctx.src, out / "snapshot")
            self.assertTrue((ctx.src / "pkg" / "__init__.py").is_file())

    def test_the_fix_check_takes_the_audit_folder_from_a_spec_of_hpflow_0_7(self):
        # spec.json of hpflow 0.7 names `<audit>/src` as `src`, and of 0.8 `<audit>/snapshot`: one parent.
        with tempfile.TemporaryDirectory(prefix="hpflow-slot-") as tmp:
            base = Path(tmp).resolve()
            out = base / "audit"
            tree_with(out / "src", "def f():\n    return __file__\n")
            tree = tree_with(base / "wt", "def f():\n    return __file__\n")
            (tree / "tests").mkdir()
            (tree / "tests" / "test_new.py").write_text("")
            info = base / "info"
            info.mkdir()
            (info / "r.py").write_text("def run():\n    import pkg\n    return pkg.f()\n")
            now = str(out / "src" / "pkg" / "__init__.py")
            (info / "spec.json").write_text(json.dumps({
                "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
                "test_cmd": "{python} -m unittest {tests}", "src": str(out / "src"),
                "bugs": [{"id": "b1", "repros": [{"file": "r.py", "result_now": now, "result_flags": []}]}]}))
            problems = [p for p in fixcheck.check(info, tree)["problems"] if p.startswith("bug b1")]
            self.assertEqual(len(problems), 1)
            self.assertIn("still gives the old result", problems[0])


if __name__ == "__main__":
    unittest.main()
