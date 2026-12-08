"""The fixed path of the repro runs (hpflow/slot.py): the slot `<out>/src`, its lock and its recovery."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import unittest
from pathlib import Path

TOOL = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOL))

from hpflow import commands, fixcheck, slot  # noqa: E402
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
        with slot.file_lock(self.out / slot.LOCK, shared=False):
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
        self.assertFalse((self.out / "src").exists())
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

    def test_runs_on_the_snapshot_share_the_lock(self):
        if WINDOWS:
            self.skipTest("msvcrt.locking has no shared lock, so each hold is exclusive there")
        slot.snapshot(self.out)
        both = threading.Barrier(2, timeout=10)
        errors = []

        def reader():
            try:
                with slot.held(self.out):
                    both.wait()
            except threading.BrokenBarrierError as e:
                errors.append(e)

        threads = [threading.Thread(target=reader) for _ in range(2)]
        for t in threads:
            t.start()
        for t in threads:
            t.join(20)
        self.assertEqual(errors, [])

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
