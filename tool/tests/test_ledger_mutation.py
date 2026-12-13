"""Tests of the regression ledger, the mutation kill check and the brief rules (hpflow 0.9). No model call."""
from __future__ import annotations

import io
import json
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

TOOL = Path(__file__).resolve().parent.parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))

from hpflow import briefs, fixcheck, ledger, mutation  # noqa: E402
from hpflow.cli import main  # noqa: E402

# A function with a planted bug: the clamp lets a value past the top through.
BUGGY = '''def clamp(x, lo, hi):
    """Return x limited to the range lo..hi."""
    if x < lo:
        return lo
    return x


def other(x):
    return x
'''
FIXED = BUGGY.replace("    return x\n\n\ndef other", "    if x > hi:\n        return hi\n    return x\n\n\ndef other").replace(
    "range lo..hi.", "range lo..hi, both ends included.")
# A weak test: it fails on the old code, but no edit of the comparisons or the returns changes its result.
WEAK = '''import unittest

from pkg.mod import clamp


class T(unittest.TestCase):
    def test_top(self):
        self.assertNotEqual(clamp(20, 0, 10), 20)
'''
# Still weak, and it passes on the old code: no red evidence.
GREEN_ON_OLD = '''import unittest

from pkg.mod import clamp


class T(unittest.TestCase):
    def test_inside(self):
        clamp(5, 0, 10)
'''
# A weak test that fails on the old code but reads only the docstring: no mutant changes its result.
SHAPE_ONLY = '''import unittest

from pkg.mod import clamp


class T(unittest.TestCase):
    def test_doc(self):
        self.assertIn("both ends", clamp.__doc__)
'''
STRONG = '''import unittest

from pkg.mod import clamp


class T(unittest.TestCase):
    def test_values(self):
        self.assertEqual(clamp(20, 0, 10), 10)
        self.assertEqual(clamp(-5, 0, 10), 0)
        self.assertEqual(clamp(5, 0, 10), 5)
        self.assertEqual(clamp(10, 0, 10), 10)
        self.assertEqual(clamp(0, 0, 10), 0)
        self.assertEqual(clamp(0.5, 0, 10), 0.5)
'''
TEST_CMD = "{python} -m unittest {tests}"


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout.strip()


def make_repo(root: Path, source: str = BUGGY) -> Path:
    repo = root / "repo"
    (repo / "pkg").mkdir(parents=True)
    (repo / "tests").mkdir()
    (repo / "pkg" / "__init__.py").write_text("")
    (repo / "pkg" / "mod.py").write_text(source)
    git(repo, "init", "-q", "-b", "main")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "a")
    return repo


class MutantFilesTest(unittest.TestCase):
    def test_a_mutant_changes_only_the_function_and_keeps_the_decorator(self):
        source = "import functools\n\n\nclass A:\n    @functools.lru_cache()\n    def f(self, x):\n        if x > 1:\n            return 2\n        return x\n\n\ndef g():\n    return 7\n"
        mutants, sites = mutation.mutant_files(source, "A.f", 100, 1)
        self.assertGreater(sites, 3)
        self.assertEqual(len(mutants), sites)
        for m in mutants:
            self.assertIsNotNone(m["source"], m)
            self.assertIn("    @functools.lru_cache()\n    def f(self, x):", m["source"])
            self.assertTrue(m["source"].endswith("def g():\n    return 7\n"))
        self.assertTrue(any("`>` to `>=`" in m["desc"] for m in mutants))

    def test_the_sample_follows_the_seed(self):
        a, n = mutation.mutant_files(FIXED, "clamp", 3, 7)
        b, _ = mutation.mutant_files(FIXED, "clamp", 3, 7)
        self.assertEqual([m["desc"] for m in a], [m["desc"] for m in b])
        self.assertEqual(len(a), 3)
        self.assertGreater(n, 3)

    def test_an_unknown_function_raises(self):
        with self.assertRaises(ValueError):
            mutation.mutant_files(FIXED, "nothing", 3, 1)

    def test_the_function_source_and_its_hash(self):
        text = mutation.function_source(FIXED, "clamp")
        self.assertTrue(text.startswith("def clamp(x, lo, hi):"))
        self.assertNotIn("def other", text)
        # A change in another function does not change the hash.
        self.assertEqual(mutation.source_hash(text),
                         mutation.source_hash(mutation.function_source(FIXED + "\n\ndef third():\n    pass\n", "clamp")))
        self.assertNotEqual(mutation.source_hash(text),
                            mutation.source_hash(mutation.function_source(FIXED.replace("> hi", ">= hi"), "clamp")))
        self.assertIsNone(mutation.function_source(FIXED, "gone"))


class KillCheckTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-mut-test-")
        self.tree = make_repo(Path(self._tmp.name), FIXED)
        self.command = TEST_CMD.format(python=sys.executable, tests="tests/test_new.py")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def kill(self, test: str) -> dict:
        (self.tree / "tests" / "test_new.py").write_text(test)
        return mutation.kill_check(self.tree, "pkg/mod.py", "clamp", self.command, limit=40, seed=3, timeout=60)

    def test_a_weak_test_kills_fewer_mutants_than_a_strong_test(self):
        weak, strong = self.kill(WEAK), self.kill(STRONG)
        self.assertEqual(weak["seed"], 3)
        self.assertEqual(weak["killed"] + weak["survived"] + weak["invalid"], weak["mutants"])
        self.assertGreater(len(weak["survivors"]), len(strong["survivors"]))
        self.assertGreater(strong["killed"], weak["killed"])
        self.assertTrue(strong["first_kill"]["output_digest"].startswith("sha256:"))
        self.assertNotEqual(strong["first_kill"]["exit_code"], 0)
        self.assertIsNotNone(strong["score"])
        # The source file is as it was after the check.
        self.assertEqual((self.tree / "pkg" / "mod.py").read_text(), FIXED)

    def test_a_test_that_does_nothing_kills_no_mutant(self):
        r = self.kill(GREEN_ON_OLD)
        self.assertEqual(r["killed"], 0)
        self.assertEqual(r["survived"], r["mutants"] - r["invalid"])
        self.assertIsNone(r["first_kill"])

    def test_a_timeout_counts_as_a_kill_and_the_score_without_it_is_reported(self):
        (self.tree / "tests" / "test_new.py").write_text(STRONG)
        r = mutation.kill_check(self.tree, "pkg/mod.py", "clamp",
                                f"{sys.executable} -c \"import time; time.sleep(30)\"", limit=2, seed=1, timeout=1)
        self.assertEqual((r["killed"], r["timeouts"]), (2, 2))
        self.assertEqual(r["score"], 1.0)
        self.assertIsNone(r["score_without_timeouts"])

    def test_the_red_run_needs_a_failure_on_the_old_code(self):
        (self.tree / "tests" / "test_new.py").write_text(STRONG)
        red = mutation.red_run(self.tree, self.command, {"pkg/mod.py": BUGGY}, 60)
        self.assertTrue(red["failed"])
        (self.tree / "tests" / "test_new.py").write_text(GREEN_ON_OLD)
        self.assertFalse(mutation.red_run(self.tree, self.command, {"pkg/mod.py": BUGGY}, 60)["failed"])


class FixCheckStrengthTest(unittest.TestCase):
    """The script check of a fix with the mutation step."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-fc-")
        root = Path(self._tmp.name)
        self.tree = make_repo(root)
        self.info = root / "info"
        self.info.mkdir()
        (self.info / "spec.json").write_text(json.dumps({
            "file": "pkg/mod.py", "test_file": "tests/test_hpfix_pkg_mod.py", "python": sys.executable,
            "test_cmd": TEST_CMD, "bugs": [{"id": "b1", "repros": [], "function": "clamp"}],
            "mutation": {"limit": 40, "seed": 2, "timeout": 60}, "base": git(self.tree, "rev-parse", "HEAD")}))
        (self.tree / "pkg" / "mod.py").write_text(FIXED)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def check(self, test: str) -> dict:
        (self.tree / "tests" / "test_hpfix_pkg_mod.py").write_text(test)
        return fixcheck.check(self.info, self.tree)

    def test_a_strong_test_passes(self):
        r = self.check(STRONG)
        self.assertEqual(r["verdict"], "accept", r["problems"])
        k = r["mutation"]["functions"][0]
        self.assertGreater(k["killed"], 0)
        self.assertNotEqual(r["mutation"]["red"]["exit_code"], 0)

    def test_a_test_that_kills_no_mutant_fails(self):
        r = self.check(SHAPE_ONLY)
        self.assertEqual(r["verdict"], "reject", r)
        self.assertTrue(any("kills 0 of" in p for p in r["problems"]), r["problems"])

    def test_a_test_that_passes_on_the_old_code_fails(self):
        r = self.check(GREEN_ON_OLD)
        self.assertEqual(r["verdict"], "reject")
        self.assertTrue(any("passes on the code before the fix" in p for p in r["problems"]), r["problems"])

    def test_a_spec_with_no_mutation_key_runs_no_mutation_step(self):
        spec = json.loads((self.info / "spec.json").read_text())
        del spec["mutation"]
        (self.info / "spec.json").write_text(json.dumps(spec))
        r = self.check(GREEN_ON_OLD)
        self.assertEqual(r["verdict"], "accept", r)
        self.assertNotIn("mutation", r)


class LedgerTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-led-")
        self.repo = make_repo(Path(self._tmp.name), FIXED)
        (self.repo / "tests" / "test_hpfix_pkg_mod.py").write_text(STRONG)
        source = mutation.function_source(FIXED, "clamp")
        self.row = {"id": "c0ffee-b1", "bug": "b1", "function": "pkg/mod.py:clamp",
                    "source_hash": mutation.source_hash(source), "test_file": "tests/test_hpfix_pkg_mod.py",
                    "test_command": "{python} -m unittest tests/test_hpfix_pkg_mod.py",
                    "red": {"command": "x", "exit_code": 1, "output_digest": "sha256:0"},
                    "status": "holds", "checked_at": "2026-12-12T00:00:00Z", "commit": "c0ffee"}
        self.path = self.repo / ledger.LEDGER

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def hpf(self, *args: str) -> tuple:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main(["ledger", *args, "--repo", str(self.repo)])
        return code, json.loads(buf.getvalue())

    def test_upsert_is_idempotent(self):
        self.assertEqual(ledger.upsert(self.path, [self.row]), 1)
        first = self.path.read_bytes()
        self.assertEqual(ledger.upsert(self.path, [dict(self.row)]), 0)
        self.assertEqual(self.path.read_bytes(), first)
        self.assertEqual(len(ledger.load(self.path)["rows"]), 1)

    def test_an_edit_makes_the_row_stale_and_a_run_makes_it_hold(self):
        ledger.upsert(self.path, [self.row])
        code, r = self.hpf("status")
        self.assertEqual((code, r["counts"]), (0, {"holds": 1, "stale": 0, "broken": 0}), r)
        mod = self.repo / "pkg" / "mod.py"
        mod.write_text(FIXED.replace("both ends included", "ends included"))
        code, r = self.hpf("status")
        self.assertEqual((code, r["rows"][0]["status"]), (1, "stale"), r)
        # An edit of another function does not touch the row.
        code, r = self.hpf("run", "--stale", "--python", sys.executable)
        self.assertEqual((code, r["ran"][0]["was"], r["ran"][0]["status"]), (0, "stale", "holds"), r)
        before = self.path.read_bytes()
        # A second run with the same result gives the same file.
        code, r = self.hpf("run", "--python", sys.executable)
        self.assertEqual(code, 0, r)
        self.assertEqual(self.path.read_bytes(), before)
        # `--stale` runs nothing when each row holds.
        self.assertEqual(self.hpf("run", "--stale")[1]["ran"], [])

    def test_a_failing_test_makes_the_row_broken(self):
        ledger.upsert(self.path, [self.row])
        (self.repo / "pkg" / "mod.py").write_text(FIXED.replace("        return hi\n", "        return x\n"))
        code, r = self.hpf("run", "--stale", "--python", sys.executable)
        self.assertEqual((code, r["ran"][0]["status"]), (1, "broken"), r)
        self.assertIn("FAIL", r["ran"][0]["output_tail"])
        # Broken stays broken until a run passes, also with the same source.
        self.assertEqual(self.hpf("status")[1]["rows"][0]["status"], "broken")
        (self.repo / "pkg" / "mod.py").write_text(FIXED)
        self.assertEqual(self.hpf("status")[1]["rows"][0]["status"], "stale")
        self.assertEqual(self.hpf("run", "--stale", "--python", sys.executable)[0], 0)

    def test_a_removed_function_is_stale(self):
        ledger.upsert(self.path, [self.row])
        (self.repo / "pkg" / "mod.py").write_text("def other(x):\n    return x\n")
        r = self.hpf("status")[1]["rows"][0]
        self.assertEqual((r["status"], r["reason"]), ("stale", "the function is gone"))

    def test_no_ledger_is_an_empty_ledger(self):
        code, r = self.hpf("status")
        self.assertEqual((code, r["counts"]), (0, {"holds": 0, "stale": 0, "broken": 0}))

    def test_the_gate_check_reads_the_ledger_of_a_commit(self):
        ledger.upsert(self.path, [self.row])
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "ledger")
        good = git(self.repo, "rev-parse", "HEAD")
        (self.repo / "pkg" / "mod.py").write_text(FIXED.replace("> hi", ">= hi"))
        git(self.repo, "commit", "-q", "-am", "edit")
        bad = git(self.repo, "rev-parse", "HEAD")
        self.assertEqual(ledger.gate_check(ledger.commit_reader(self.repo, good))["failing"], [])
        failing = ledger.gate_check(ledger.commit_reader(self.repo, bad))["failing"]
        self.assertEqual([(f["id"], f["status"]) for f in failing], [("c0ffee-b1", "stale")])


import test_hpflow as th  # noqa: E402  (the module, so its tests are not collected two times)


class FixLedgerGateTest(th.FlowCase):
    """`fix` adds the ledger rows, and `gate` fails on a stale row until `ledger run`."""

    def ledger_cli(self, *args: str) -> tuple:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main(["ledger", *args, "--repo", str(self.repo)])
        return code, json.loads(buf.getvalue())

    def test_fix_writes_rows_and_the_gate_reads_them(self):
        self.through_verify()
        code, r = self.hpf("fix")
        self.assertEqual(code, 0, r)
        w = r["worktrees"][0]
        strength = w["test_strength"]
        self.assertNotEqual(strength["red_exit_code"], 0)
        self.assertGreater(strength["functions"][0]["killed"], 0)
        self.assertEqual(len(w["ledger_rows"]), 1)
        tree = Path(w["worktree"])
        rows = ledger.load(tree / ledger.LEDGER)["rows"]
        self.assertEqual(rows[0]["function"], "pkg/mod.py:add")
        self.assertEqual(rows[0]["status"], "holds")
        self.assertIn("{python}", rows[0]["test_command"])
        self.assertTrue(rows[0]["red"]["output_digest"].startswith("sha256:"))
        # A second `fix` reuses the run and gives the same ledger file.
        before = (tree / ledger.LEDGER).read_bytes()
        self.assertEqual(self.hpf("fix")[0], 0)
        self.assertEqual((tree / ledger.LEDGER).read_bytes(), before)
        # Merge the fix by hand, as the user does.
        for rel in ("pkg/mod.py", "tests/test_hpfix_pkg_mod.py", ledger.LEDGER):
            (self.repo / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.repo / rel).write_bytes((tree / rel).read_bytes())
        th.git(self.repo, "add", "-A")
        th.git(self.repo, "commit", "-q", "-m", "fix")
        code, g = self.hpf("gate", "--allow-partial")
        self.assertEqual((code, g["verdict"], g["ledger"]["counts"]["holds"]), (0, "pass", 1), g)
        # An edit of the covered function makes the row stale, and the gate fails and names it.
        mod = self.repo / "pkg" / "mod.py"
        mod.write_text(mod.read_text().replace("    return a + b", "    total = a + b\n    return total", 1))
        code, g = self.hpf("gate", "--allow-partial")
        self.assertEqual((code, g["verdict"]), (1, "fail"), g)
        self.assertEqual([(f["function"], f["status"]) for f in g["ledger"]["failing"]], [("pkg/mod.py:add", "stale")])
        th.git(self.repo, "commit", "-q", "-am", "edit")
        code, g = self.hpf("gate", "--ref", "HEAD", "--allow-partial", "--repro-timeout", "5")
        self.assertEqual((code, len(g["ledger"]["failing"])), (1, 1), g)
        # `ledger run` makes the row hold again, and the gate passes.
        code, lr = self.ledger_cli("run", "--stale", "--python", sys.executable)
        self.assertEqual((code, lr["ran"][0]["status"]), (0, "holds"), lr)
        th.git(self.repo, "commit", "-q", "-am", "ledger")
        code, g = self.hpf("gate", "--ref", "HEAD", "--allow-partial", "--repro-timeout", "5")
        self.assertEqual((code, g["verdict"], g["ledger"]["failing"]), (0, "pass", []), g)

    def test_fix_with_no_mutants_writes_no_row(self):
        self.through_verify()
        code, r = self.hpf("fix", "--mutants", "0")
        self.assertEqual(code, 0, r)
        w = r["worktrees"][0]
        self.assertIsNone(w["test_strength"])
        self.assertFalse((Path(w["worktree"]) / ledger.LEDGER).exists())


class BriefRulesTest(unittest.TestCase):
    def test_the_verifier_fix_and_judge_briefs_have_the_three_rules(self):
        fmt = dict(repo="r", head="h", imp=".", base="b", n=1, file="f.py", bugs="-", info="i", test_file="t.py",
                   test_run="tr", rules="x", check="c")
        for text in (briefs.VERIFY.format(**fmt), briefs.BUILD.format(**fmt), briefs.JUDGE.format(**fmt)):
            self.assertIn("boundary values: zero, a negative value, a fraction, a value past each limit, an empty value, and None", text)
            self.assertIn("Assert each field and each output that the function changes", text)
            self.assertIn("A quiet return", text)
            self.assertNotIn("should", text.lower().split("three rules")[1])


if __name__ == "__main__":
    unittest.main()


class AuditRound1Test(unittest.TestCase):
    """The bugs that the CI audit of hpflow 0.9.0 confirmed."""

    def test_a_definition_in_an_except_block_is_found(self):
        src = "try:\n    import x\nexcept ImportError:\n    def f():\n        return 1\n"
        self.assertIsNotNone(mutation.function_source(src, "f"))

    @unittest.skipIf(sys.version_info < (3, 10), "match needs Python 3.10")
    def test_a_definition_in_a_match_case_is_found(self):
        src = "match 1:\n    case 1:\n        def f():\n            return 1\n"
        self.assertIsNotNone(mutation.function_source(src, "f"))

    def test_the_nth_definition_has_its_own_source(self):
        src = "def f():\n    return 1\n\n\ndef f():\n    return 2\n"
        self.assertIn("return 2", mutation.function_source(src, "f", 2))
        self.assertIn("return 1", mutation.function_source(src, "f"))
        self.assertIsNone(mutation.function_source(src, "f", 3))

    def test_a_ledger_row_of_a_later_definition_follows_that_definition(self):
        from hpflow import commands
        from hpflow.common import digest
        bug = {"file": "m.py", "function": "f", "target": digest("target", "m.py", "f", 2)}
        self.assertEqual(commands.target_nth(bug), 2)
        self.assertEqual(commands.target_nth(dict(bug, target=digest("target", "m.py", "f"))), 1)
        src = "def f():\n    return 1\n\n\ndef f():\n    return 2\n"
        row = {"function": "m.py:f", "nth": 2, "source_hash": mutation.source_hash(mutation.function_source(src, "f", 2))}
        changed = src.replace("return 2", "return 3")
        self.assertEqual(ledger.current_hash(row, lambda rel: src), row["source_hash"])
        self.assertNotEqual(ledger.current_hash(row, lambda rel: changed), row["source_hash"])

    def test_a_space_at_a_line_end_inside_a_string_changes_the_hash(self):
        a = 'def f():\n    return """a  \nb"""\n'
        b = 'def f():\n    return """a\nb"""\n'
        self.assertNotEqual(mutation.source_hash(mutation.function_source(a, "f")),
                            mutation.source_hash(mutation.function_source(b, "f")))

    def test_a_method_source_loses_only_its_own_indent(self):
        src = "class C:\n    def m(self):\n        return 1\n"
        self.assertEqual(mutation.function_source(src, "C.m"), "def m(self):\n    return 1\n")

    def test_a_mutant_of_a_method_keeps_its_docstring(self):
        import ast
        src = 'class C:\n    def m(self, x):\n        """One.\n\n        Two."""\n        return x + 1\n'
        want = ast.get_docstring(ast.parse(src).body[0].body[0], clean=False)
        mutants, _ = mutation.mutant_files(src, "C.m", 10, 1)
        self.assertTrue(mutants)
        for m in mutants:
            if m["source"] is not None:
                got = ast.get_docstring(ast.parse(m["source"]).body[0].body[0], clean=False)
                self.assertEqual(got, want, m["desc"])

    def test_digits_at_the_end_of_a_name_are_not_a_run_time(self):
        root = Path("/no/such/tree")
        self.assertNotEqual(mutation.output_digest("test_case1s ok", root), mutation.output_digest("test_case2s ok", root))
        self.assertEqual(mutation.output_digest("ran in 1.2s", root), mutation.output_digest("ran in 3.4 s", root))

    def test_the_ledger_text_of_a_commit_cleans_a_lone_surrogate_as_load_does(self):
        data = ledger.parse_text('{"version": 1, "rows": [{"id": "a\\ud83d"}]}')
        self.assertEqual(data["rows"][0]["id"], "a\ufffd")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "l.json"
            path.write_text('{"version": 1, "rows": [{"id": "a\\ud83d"}]}', encoding="utf-8")
            self.assertEqual(ledger.load(path)["rows"], data["rows"])

    def test_the_tree_reader_reads_a_file_that_is_not_utf8(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "m.py").write_bytes(b"def f():\n    return '\xff'\n")
            text = ledger.tree_reader(Path(tmp))("m.py")
            self.assertIsNotNone(text)
            self.assertIsNotNone(mutation.function_source(text, "f"))

    def test_a_passing_run_with_the_function_gone_is_stale_not_broken(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            (repo / "m.py").write_text("def g():\n    return 1\n")
            row = {"id": "r1", "function": "m.py:f", "source_hash": "sha256:x", "test_command": "{python} -c pass",
                   "status": "holds"}
            ledger.upsert(repo / ledger.LEDGER, [row])
            r = ledger.cmd_run(repo, False, sys.executable, 60)
            self.assertEqual(r["ran"][0]["exit_code"], 0)
            self.assertEqual(r["ran"][0]["status"], "stale")
            self.assertEqual(r["rows"][0]["status"], "stale")
            self.assertNotEqual(ledger.load(repo / ledger.LEDGER)["rows"][0]["status"], "broken")

    def test_ledger_with_no_action_is_a_usage_error(self):
        out = io.StringIO()
        with redirect_stdout(out):
            code = main(["ledger"])
        self.assertNotEqual(code, 0)
        self.assertIn("give a ledger action", json.loads(out.getvalue())["usage_error"])


class AuditRound2Test(unittest.TestCase):
    """The bugs of the second audit of hpflow 0.9.0 (the whole range, and the CI audit of the first fixes)."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-r2-")
        self.root = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    @unittest.skipIf(sys.platform == "win32", "a link with no .exe name to python.exe does not run on Windows")
    def test_a_relative_python_is_the_path_of_the_caller(self):
        import os
        repo = make_repo(self.root, FIXED)
        ledger.upsert(repo / ledger.LEDGER, [{"id": "r1", "function": "pkg/mod.py:clamp", "status": "holds",
                                              "source_hash": mutation.source_hash(mutation.function_source(FIXED, "clamp")),
                                              "test_command": "{python} -c pass"}])
        # A path that exists only below the caller: the repository has no bin/py.
        here = self.root / "caller"
        (here / "bin").mkdir(parents=True)
        try:
            (here / "bin" / "py").symlink_to(sys.executable)
        except OSError:
            self.skipTest("this system makes no links")
        old = os.getcwd()
        os.chdir(here)
        try:
            with redirect_stdout(io.StringIO()) as out:
                code = main(["ledger", "run", "--repo", str(repo), "--python", "bin/py"])
        finally:
            os.chdir(old)
        r = json.loads(out.getvalue())
        self.assertEqual((code, r["ran"][0]["exit_code"], r["ran"][0]["status"]), (0, 0, "holds"), r)

    def test_the_mutants_of_a_later_definition_change_that_definition(self):
        src = "def f(x):\n    return x + 1\n\n\ndef f(x):\n    return x + 2\n"
        mutants, _ = mutation.mutant_files(src, "f", 20, 1, nth=2)
        self.assertTrue(mutants)
        for m in mutants:
            if m["source"] is not None:
                self.assertTrue(m["source"].startswith("def f(x):\n    return x + 1\n"), m["desc"])
        with self.assertRaises(ValueError):
            mutation.mutant_files(src, "f", 20, 1, nth=3)

    def test_the_old_source_of_a_latin1_file_keeps_its_bytes(self):
        data = b"# -*- coding: latin-1 -*-\ndef f():\n    return '\xe9'\n"
        repo = make_repo(self.root, FIXED)
        (repo / "pkg" / "lat.py").write_bytes(data)
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "lat")
        (repo / "pkg" / "lat.py").write_bytes(data.replace(b"\xe9", b"\xe8"))
        old = fixcheck.old_sources({"base": "HEAD", "test_file": "tests/test_x.py"}, repo)
        self.assertEqual(old["pkg/lat.py"], data.decode("latin-1"))
        self.assertEqual(mutation.source_bytes(old["pkg/lat.py"]), data)
        for raw in (b"def f():\n    return '\xff'\n", b"\xef\xbb\xbfdef f():\n    return 1\n"):
            self.assertEqual(mutation.source_bytes(mutation.source_text(raw)), raw)

    def test_one_bad_byte_does_not_empty_the_ledger(self):
        path = self.root / "ledger.json"
        path.write_bytes(b'{"version": 1, "rows": [{"id": "a\xff"}]}')
        self.assertEqual(ledger.load(path)["rows"], [{"id": "a\ufffd"}])

    def test_deep_json_is_the_empty_ledger(self):
        self.assertEqual(ledger.parse_text("[" * 100000)["rows"], [])

    def test_a_decorator_with_the_at_sign_on_its_own_line_is_in_the_source(self):
        src = "@(\n    dec\n)\ndef f():\n    return 1\n"
        self.assertTrue(mutation.function_source(src, "f").startswith("@(\n"))
        other = src.replace("@(", "@ (")
        self.assertNotEqual(mutation.source_hash(mutation.function_source(src, "f")),
                            mutation.source_hash(mutation.function_source(other, "f")))

    def test_the_commit_and_the_tree_read_a_bad_byte_the_same(self):
        repo = make_repo(self.root, FIXED)
        (repo / "pkg" / "bad.py").write_bytes(b"def f():\n    return '\xff'\n")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "bad")
        head = git(repo, "rev-parse", "HEAD")
        self.assertEqual(ledger.commit_reader(repo, head)("pkg/bad.py"), ledger.tree_reader(repo)("pkg/bad.py"))

    def test_a_negative_constant_mutant_keeps_its_meaning(self):
        src = "def f(x):\n    return 0 ** x\n"
        mutants, _ = mutation.mutant_files(src, "f", 50, 1)
        seen = 0
        for m in mutants:
            if m["source"] is not None and "-1" in m["desc"]:
                ns: dict = {}
                exec(compile(m["source"], "<m>", "exec"), ns)
                self.assertEqual(ns["f"](2), 1, m["source"])
                seen += 1
        self.assertTrue(seen)

    def test_a_time_in_milliseconds_is_not_in_the_digest(self):
        root = Path("/no/such/tree")
        self.assertEqual(mutation.output_digest("ran in 12ms", root), mutation.output_digest("ran in 40 ms", root))

    def test_a_package_named_venv_is_copied(self):
        tree = self.root / "t"
        (tree / "pkg" / "venv").mkdir(parents=True)
        (tree / "pkg" / "venv" / "__init__.py").write_text("x = 1\n")
        (tree / ".venv").mkdir()
        (tree / ".venv" / "pyvenv.cfg").write_text("home = /x\n")
        mutation.copy_tree(tree, self.root / "copy")
        self.assertTrue((self.root / "copy" / "pkg" / "venv" / "__init__.py").exists())
        self.assertFalse((self.root / "copy" / ".venv").exists())

    def test_the_indent_inside_a_string_stays_in_the_source(self):
        a = 'class C:\n    def m(self):\n        return """x\n  b"""\n'
        b = 'class C:\n    def m(self):\n        return """x\n      b"""\n'
        self.assertNotEqual(mutation.source_hash(mutation.function_source(a, "C.m")),
                            mutation.source_hash(mutation.function_source(b, "C.m")))


class AuditRound3Test(unittest.TestCase):
    def test_a_ledger_with_a_byte_order_mark_keeps_its_rows(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "l.json"
            path.write_bytes(b'\xef\xbb\xbf{"version": 1, "rows": [{"id": "a"}]}')
            self.assertEqual(ledger.load(path)["rows"], [{"id": "a"}])

    def test_the_commit_text_of_a_ledger_with_a_byte_order_mark_keeps_its_rows(self):
        self.assertEqual(ledger.parse_text('\ufeff{"version": 1, "rows": [{"id": "a"}]}')["rows"], [{"id": "a"}])
