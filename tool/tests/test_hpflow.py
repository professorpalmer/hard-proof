"""Tests of hpflow. A FakeRunner writes the files that a worker would write. No test makes a model call."""
from __future__ import annotations

import io
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any, Dict, List

TOOL = Path(__file__).resolve().parent.parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))

from hpflow import adapters  # noqa: E402
from hpflow.adapters import CODEX_NO_NET  # noqa: E402
from hpflow.direct import DirectRunner  # noqa: E402
from hpflow.cli import build_parser, main  # noqa: E402
from hpflow.common import apply_cost_rule, run_group, run_snippet  # noqa: E402
from hpflow.runner import Runner  # noqa: E402

MOD_A = '''def add(a, b):
    """Return the sum of a and b."""
    return a + b


def sub(a, b):
    return a - b


def gone(x):
    return x


def long_one(x):
    y = x
    return y
'''

LONG_BODY = "".join(f"    y = y + {i}\n" for i in range(200))
MOD_B = MOD_A.replace("return a + b", "return a - b").replace(
    "def gone(x):\n    return x\n\n\n", "").replace("    y = x\n", "    y = x\n" + LONG_BODY)

TEST_A = '''import unittest

from pkg.mod import sub


class SubTest(unittest.TestCase):
    def test_sub(self):
        self.assertEqual(sub(3, 1), 2)
'''
TEST_B = TEST_A + '''
    def test_sub_zero(self):
        self.assertEqual(sub(0, 0), 0)
'''

REPROS = {
    1: "def run():\n    from pkg.mod import add\n    return repr(add(2, 3))\n",
    2: "def run():\n    from pkg.mod import missing_name\n    return repr(missing_name())\n",
    3: "def run():\n    while True:\n        pass\n",
    4: "def run():\n    from pkg.mod import add\n    return repr(add(1, 1))\n",
    5: "def run():\n    from pkg.mod import add\n    return repr(add(0, 0))\n",
}

NEW_TEST = '''import unittest

from pkg.mod import add


class AddTest(unittest.TestCase):
    def test_add(self):
        self.assertEqual(add(2, 3), 5)

    def test_add_zero(self):
        self.assertEqual(add(0, 0), 0)
'''

OPUS, SONNET = "claude-opus-5-5", "claude-sonnet-5-5"


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout.strip()


class FakeRunner(Runner):
    """Writes the files of a reviewer, a verifier or a fix worker, and counts the runs."""

    def __init__(self) -> None:
        self.calls: List[Dict[str, Any]] = []
        self.lock = threading.Lock()
        self.first_verdict = "real"
        self.no_report = False
        self.first_model = SONNET

    def run(self, graph: Dict[str, Any], folder: Path) -> Dict[str, Any]:
        model = graph["defaults"]["model"]
        if graph["entry"] == "build":
            kind = "fix"
            mod = folder / "pkg" / "mod.py"
            mod.write_text(mod.read_text().replace("return a - b", "return a + b", 1))
            (folder / "tests" / "test_hpfix_pkg_mod.py").write_text(NEW_TEST)
            steps = [{"node": "build", "ok": True, "verdict": "PASS", "seconds": 5, "cost_usd": 0.3},
                     {"node": "check", "ok": True}, {"node": "review", "ok": True, "verdict": "PASS", "seconds": 2,
                                                     "cost_usd": 0.1}]
        elif (folder / "claims.json").exists():
            kind = "verify"
            claims = json.loads((folder / "claims.json").read_text())
            out = []
            for c in claims:
                if model == self.first_model:
                    v = {"k": c["k"], "verdict": self.first_verdict, "duplicate_of": 1 if c["k"] == 2 else None,
                         "what_goes_wrong": "add subtracts", "caller": "pkg/mod.py:1", "fix_idea": "use +"}
                else:
                    v = {"k": c["k"], "verdict": "intended" if c["k"] == 3 else "real", "duplicate_of": None}
                out.append(v)
            (folder / "verdicts.json").write_text(json.dumps(out))
            steps = [{"node": "work", "ok": True, "verdict": "PASS", "seconds": 4, "cost_usd": 0.2}]
        else:
            kind = "review"
            assert (folder / "project" / "pkg" / "mod.py").exists() or (folder / "project" / "src" / "pkg" / "mod.py").exists()
            findings = [{"n": n, "claim": f"claim {n}", "expected": "5", "confidence": "high"} for n in REPROS]
            if (folder / "functions.json").exists():
                names = json.loads((folder / "functions.json").read_text())
                if len(names) > 1:
                    findings = [dict(findings[0], function=names[0]), dict(findings[3], function=names[1]),
                                dict(findings[4], function="not_in_the_list")]
                else:
                    findings = [dict(f, function=names[0]) for f in findings]
            if not self.no_report:
                (folder / "findings.json").write_text(json.dumps(findings))
                for n, text in REPROS.items():
                    (folder / f"finding_{n}.py").write_text(text)
            steps = [{"node": "work", "ok": True, "verdict": "PASS", "seconds": 3, "cost_usd": 0.1}]
        adapter = graph["defaults"]["adapter"]
        with self.lock:
            self.calls.append({"kind": kind, "model": model, "adapter": adapter, "folder": str(folder), "graph": graph})
        # Only the Claude Code adapter reports a cost. Another adapter gives an unknown cost, as a real run does.
        cost = sum(s.get("cost_usd", 0) for s in steps) if adapter == "claude-code" else None
        return {"status": "done", "steps": steps, "jobs": ["j"], "cost_usd": cost,
                "seconds": sum(s.get("seconds", 0) for s in steps)}

    def count(self, kind: str) -> int:
        return sum(1 for c in self.calls if c["kind"] == kind)


class FlowCase(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-")
        root = Path(self._tmp.name)
        self.repo = root / "repo"
        (self.repo / "pkg").mkdir(parents=True)
        (self.repo / "tests").mkdir()
        (self.repo / "pkg" / "__init__.py").write_text("")
        (self.repo / "pkg" / "mod.py").write_text(MOD_A)
        (self.repo / "tests" / "test_mod.py").write_text(TEST_A)
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "a")
        (self.repo / "pkg" / "mod.py").write_text(MOD_B)
        (self.repo / "tests" / "test_mod.py").write_text(TEST_B)
        git(self.repo, "commit", "-q", "-am", "b")
        self.out = (root / "audit").resolve()
        self.runner = FakeRunner()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def hpf(self, *args: str) -> tuple:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main([*args, "--out", str(self.out)], runner=self.runner)
        return code, json.loads(buf.getvalue())

    def init(self) -> None:
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--test-cmd", "{python} -m unittest {tests}",
                           "--python", sys.executable)
        self.assertEqual(code, 0, r)
        self.assertEqual(r["audit"]["paths"], ["pkg", "tests"])

    def through_verify(self) -> None:
        self.init()
        self.assertEqual(self.hpf("targets", "--changed", "HEAD~1..HEAD")[0], 0)
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual(code, 0, r)
        code, r = self.hpf("verify")
        self.assertEqual(code, 0, r)


class TargetsTest(FlowCase):
    def test_changed(self):
        self.init()
        code, r = self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual(code, 0, r)
        self.assertEqual(r["targets"], ["pkg/mod.py:add"])
        reasons = {(s["file"], s["function"]): s["reason"] for s in r["skipped"]}
        self.assertTrue(reasons[("pkg/mod.py", "long_one")].startswith("too long"))
        self.assertEqual(reasons[("tests/test_mod.py", "SubTest.test_sub_zero")], "test file")
        self.assertEqual(reasons[("pkg/mod.py", "gone")], "removed")
        self.assertNotIn(("pkg/mod.py", "sub"), reasons)

    def test_named_and_usage_error(self):
        self.init()
        code, r = self.hpf("targets", "--function", "pkg/mod.py:sub")
        self.assertEqual((code, r["targets"]), (0, ["pkg/mod.py:sub"]))
        code, r = self.hpf("targets", "--function", "pkg/mod.py:nothing")
        self.assertEqual(code, 2, r)

    def test_a_count_or_a_time_below_one_is_a_usage_error(self):
        self.init()
        for args in (["targets", "--changed", "HEAD~1..HEAD", "--max", "-1"],
                     ["targets", "--changed", "HEAD~1..HEAD", "--max", "0"],
                     ["targets", "--changed", "HEAD~1..HEAD", "--max-lines", "-5"],
                     ["review", "--repro-timeout", "-1"], ["review", "--repro-timeout", "nan"],
                     ["gate", "--repro-timeout", "0"]):
            code, r = self.hpf(*args)
            self.assertEqual(code, 2, (args, r))
        self.assertEqual(self.runner.calls, [])

    def test_a_path_given_two_times_is_one_path(self):
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--paths", "pkg", "pkg/", "tests",
                           "--python", sys.executable)
        self.assertEqual((code, r["audit"]["paths"]), (0, ["pkg", "tests"]), r)

    def test_a_named_path_in_another_form_is_one_target(self):
        self.init()
        code, r = self.hpf("targets", "--function", "./pkg/mod.py:sub", "pkg/mod.py:sub", "--redo")
        self.assertEqual((code, r["targets"]), (0, ["pkg/mod.py:sub"]), r)
        code, r = self.hpf("targets", "--function", "../pkg/mod.py:sub", "--redo")
        self.assertEqual(code, 2, r)


class FixCheckTest(unittest.TestCase):
    def test_a_very_large_related_test_file_is_not_run(self):
        from hpflow import fixcheck

        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            (tree / "pkg").mkdir(parents=True)
            (tree / "tests").mkdir()
            info.mkdir()
            (tree / "pkg" / "__init__.py").write_text("")
            (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a + b\n")
            ok = "import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n    def test_add(self):\n        self.assertEqual(add(1, 2), 3)\n"
            (tree / "tests" / "test_hpfix_pkg_mod.py").write_text(ok)
            (tree / "tests" / "test_mod_small.py").write_text(ok)
            big = ok.replace("add(1, 2), 3", "add(1, 2), 4") + "# pad\n" * (fixcheck.MAX_RELATED_BYTES // 6 + 10)
            (tree / "tests" / "test_mod_big.py").write_text(big)
            (info / "spec.json").write_text(json.dumps({"file": "pkg/mod.py", "test_file": "tests/test_hpfix_pkg_mod.py", "python": sys.executable,
                                                        "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
            result = fixcheck.check(info, tree)
        self.assertEqual(result["verdict"], "accept", result)
        self.assertEqual(result["large_test_files_not_run"], ["tests/test_mod_big.py"])


    def test_a_change_outside_the_write_scope_rejects_the_fix(self):
        from hpflow import fixcheck

        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            (tree / "pkg").mkdir(parents=True)
            (tree / "tests").mkdir()
            info.mkdir()
            (tree / "pkg" / "__init__.py").write_text("")
            (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a - b\n")
            (tree / "README.md").write_text("old\n")
            git(tree, "init", "-q", "-b", "main")
            git(tree, "add", "-A")
            git(tree, "commit", "-q", "-m", "a")
            (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a + b\n")
            ok = "import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n    def test_add(self):\n        self.assertEqual(add(1, 2), 3)\n"
            (tree / "tests" / "test_hpfix_pkg_mod.py").write_text(ok)
            (tree / "README.md").write_text("new\n")
            (tree / "notes with space.txt").write_text("x\n")
            (info / "spec.json").write_text(json.dumps({"file": "pkg/mod.py", "test_file": "tests/test_hpfix_pkg_mod.py", "python": sys.executable,
                                                        "test_cmd": "{python} -m unittest {tests}", "bugs": [],
                                                        "scope": ["pkg/**", "tests/**"]}))
            result = fixcheck.check(info, tree)
            self.assertEqual(result["verdict"], "reject", result)
            self.assertIn("README.md, notes with space.txt", result["problems"][0])
            # The files of a test run and the files in the scope are not a problem.
            self.assertNotIn("__pycache__", result["problems"][0])
            self.assertNotIn("pkg/mod.py", result["problems"][0].split("): ")[1])
            git(tree, "checkout", "--", "README.md")
            (tree / "notes with space.txt").unlink()
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "accept")


class ImportRootTest(FlowCase):
    """A repository that keeps its package below `src/`."""

    def setUp(self) -> None:
        super().setUp()
        (self.repo / "src").mkdir()
        git(self.repo, "mv", "pkg", "src/pkg")
        git(self.repo, "commit", "-q", "-m", "src layout")
        (self.repo / "src" / "pkg" / "mod.py").write_text(MOD_B + "\n\ndef twice(a):\n    return add(a, a)\n")
        git(self.repo, "commit", "-q", "-am", "c")

    def test_a_package_below_src_is_found_imported_and_graded(self):
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--import-root", "src",
                           "--test-cmd", "{python} -m unittest {tests}", "--python", sys.executable)
        self.assertEqual(code, 0, r)
        self.assertEqual(r["audit"]["paths"], ["src/pkg", "tests"])
        self.assertEqual(r["audit"]["import_root"], "src")
        code, r = self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual((code, r["targets"]), (0, ["src/pkg/mod.py:twice"]), r)
        target = json.loads((self.out / "targets.json").read_text())["targets"][0]
        self.assertEqual(target["top"], "pkg")
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual(code, 0, r)
        task = self.runner.calls[0]["graph"]["nodes"][0]["task"]
        self.assertIn("the folder `project/src/` is the first entry of `sys.path`, so `import pkg` works", task)
        findings = {f["n"]: f for f in json.loads((self.out / "review.json").read_text())["findings"]}
        # The repro imports `pkg.mod`, which is importable only with `src` on the path.
        self.assertEqual((findings[1]["grade"], findings[1]["result"]), (1, "-1"))
        code, r = self.hpf("verify")
        self.assertEqual(code, 0, r)
        verify_task = next(c for c in self.runner.calls if c["kind"] == "verify")["graph"]["nodes"][0]["task"]
        self.assertIn("sys.path.insert(0, 'src')", verify_task)

    def test_an_import_root_that_is_absent_is_a_usage_error(self):
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--import-root", "lib")
        self.assertEqual(code, 2, r)

    def test_an_import_root_that_is_a_file_is_a_usage_error(self):
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--import-root", "src/pkg/mod.py",
                           "--paths", "src/pkg")
        self.assertEqual(code, 2, r)
        self.assertIn("takes a folder", r["usage_error"])
        self.assertFalse((self.out / "audit.json").exists())


class FunctionsOfTest(unittest.TestCase):
    def test_a_lone_carriage_return_does_not_move_the_lines(self):
        from hpflow.commands import functions_of
        # Lines as git counts them: 1 def f, 2 the docstring with a lone CR, 3 empty, 4 def g, 5 pass.
        fns = functions_of("def f():\n    '''a\rb'''\n\ndef g():\n    pass\n")
        self.assertEqual([(f["function"], f["start"], f["end"]) for f in fns], [("f", 1, 2), ("g", 4, 5)])
        # A line end of Windows stays one line end.
        fns = functions_of("def f():\r\n    pass\r\n\r\ndef g():\r\n    pass\r\n")
        self.assertEqual([(f["function"], f["start"]) for f in fns], [("f", 1), ("g", 4)])

    def test_a_lone_carriage_return_after_a_backslash_is_a_line_continuation(self):
        from hpflow.commands import functions_of
        # Python reads a backslash and a lone CR as a line continuation. Lines of git: 1 the statement, 2 def f.
        fns = functions_of("x = 1 + \\\r    2\ndef f():\n    pass\n")
        self.assertEqual([(f["function"], f["start"], f["end"]) for f in fns], [("f", 2, 3)])

    def test_a_very_deep_expression_gives_no_function(self):
        from unittest import mock
        from hpflow import commands
        # How deep an expression must be for RecursionError differs between Python versions, so the parse raises it.
        with mock.patch.object(commands.ast, "parse", side_effect=RecursionError("maximum recursion depth exceeded")):
            self.assertIsNone(commands.parse_module("x = 1\n"))
            self.assertEqual(commands.functions_of("def f():\n    pass\n"), [])

    def test_the_encoding_line_of_a_file_is_used(self):
        from hpflow.commands import decode_source, functions_of
        data = "# -*- coding: latin-1 -*-\ndef café():\n    return 1\n".encode("latin-1")
        self.assertEqual([f["function"] for f in functions_of(decode_source(data))], ["café"])
        # No encoding line: UTF-8, also with a byte order mark.
        self.assertEqual(decode_source("﻿x = 'é'\n".encode("utf-8")), "x = 'é'\n")
        # An encoding line that names no encoding: UTF-8, as before.
        self.assertEqual(decode_source(b"# coding: no-such-codec\nx = 1\n"), "# coding: no-such-codec\nx = 1\n")
        # A codec that does not decode.
        self.assertEqual(decode_source(b"# coding: undefined\nx = 1\n"), "# coding: undefined\nx = 1\n")

    def test_a_byte_order_mark_is_not_a_syntax_error(self):
        from hpflow.commands import functions_of
        fns = functions_of("﻿def f():\n    pass\n\ndef g():\n    pass\n")
        self.assertEqual([(f["function"], f["start"]) for f in fns], [("f", 1), ("g", 4)])


class NamedLinesTest(FlowCase):
    def test_a_named_file_has_the_line_numbers_of_git(self):
        (self.repo / "pkg" / "cr.py").write_bytes(b"def f():\n    '''a\rb'''\n\ndef g():\n    pass\n")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "cr")
        self.init()
        code, r = self.hpf("targets", "--file", "pkg/cr.py", "--redo")
        self.assertEqual(code, 0, r)
        lines = {t["function"]: t["lines"] for t in json.loads((self.out / "targets.json").read_text())["targets"]}
        self.assertEqual(lines, {"f": [1, 2], "g": [4, 5]})

    def test_a_file_with_an_encoding_line_gives_its_functions(self):
        source = "# -*- coding: latin-1 -*-\ndef café():\n    return 1\n"
        (self.repo / "pkg" / "lat.py").write_bytes(source.encode("latin-1"))
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "lat")
        self.init()
        code, r = self.hpf("targets", "--file", "pkg/lat.py", "--redo")
        self.assertEqual((code, r["targets"]), (0, ["pkg/lat.py:café"]), r)
        code, r = self.hpf("targets", "--changed", "HEAD~1..HEAD", "--redo")
        self.assertEqual((code, r["targets"]), (0, ["pkg/lat.py:café"]), r)

    def test_a_changed_file_that_does_not_parse_is_not_removed(self):
        (self.repo / "pkg" / "mod.py").write_text((self.repo / "pkg" / "mod.py").read_text() + "\ndef broken(:\n")
        git(self.repo, "commit", "-q", "-am", "broken")
        self.init()
        code, r = self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual((code, r["targets"]), (0, []), r)
        skipped = json.loads((self.out / "targets.json").read_text())["skipped"]
        self.assertEqual([(s["file"], s["reason"]) for s in skipped],
                         [("pkg/mod.py", "the file does not parse at the end of the range")])


class LadderTest(FlowCase):
    def test_review_grades(self):
        self.init()
        self.hpf("targets", "--changed", "HEAD~1..HEAD")
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual(code, 0, r)
        self.assertEqual(self.runner.count("review"), 1)
        findings = {f["n"]: f for f in json.loads((self.out / "review.json").read_text())["findings"]}
        self.assertEqual(findings[1]["grade"], 1)
        self.assertEqual(findings[1]["result"], "-1")
        self.assertEqual(findings[2]["grade"], 0)
        self.assertIn("ImportError", findings[2]["reason"])
        self.assertEqual(findings[3]["grade"], 0)
        self.assertIn("timed out", findings[3]["reason"])
        self.assertEqual(r["grade_1"], 3)

    def test_verify_grades_and_duplicates(self):
        self.through_verify()
        self.assertEqual(self.runner.count("verify"), 2)
        self.assertEqual({c["model"] for c in self.runner.calls if c["kind"] == "verify"}, {OPUS, SONNET})
        claims = {c["k"]: c for c in json.loads((self.out / "verify.json").read_text())["claims"]}
        self.assertEqual(claims[1]["grade"], 2)
        self.assertEqual(claims[2]["grade"], 2)
        self.assertEqual(claims[2]["duplicate_of"], 1)
        self.assertEqual(claims[3]["grade"], 1)
        self.assertEqual(claims[3]["class"], "mixed")
        bugs = json.loads((self.out / "confirmed.json").read_text())
        self.assertEqual(len(bugs), 1)
        self.assertEqual(bugs[0]["claims"], [1, 2])
        report = (self.out / "REPORT.md").read_text()
        for title in ("## Confirmed (2)", "## Real but not reachable (0)", "## By design (0)", "## Mixed (1)"):
            self.assertIn(title, report)

    def test_fix(self):
        self.through_verify()
        before = git(self.repo, "rev-list", "--all")
        head = git(self.repo, "rev-parse", "HEAD")
        code, r = self.hpf("fix")
        self.assertEqual(code, 0, r)
        self.assertEqual(len(r["worktrees"]), 1)
        w = r["worktrees"][0]
        self.assertTrue(Path(w["worktree"]).is_dir())
        self.assertEqual(Path(w["worktree"]), self.out / "fix" / "pkg-mod")
        self.assertTrue(w["branch"].startswith("hpfix/pkg-mod-"), w)
        self.assertEqual(git(self.repo, "rev-parse", w["branch"]), head)
        self.assertIn("pkg/mod.py", w["diffstat"])
        self.assertIn("tests/test_hpfix_pkg_mod.py", w["new_files"])
        self.assertEqual(w["check"], "accept", w)
        self.assertEqual(w["judge"], "PASS")
        self.assertEqual(git(self.repo, "rev-list", "--all"), before)
        self.assertEqual(git(self.repo, "rev-parse", "HEAD"), head)
        self.assertEqual(git(self.repo, "status", "--porcelain"), "")
        code, s = self.hpf("status")
        self.assertEqual(code, 0, s)
        self.assertEqual(s["grades"], {"0": 2, "1": 1, "2": 0, "3": 2})
        self.assertEqual(s["not_done"], [])

    def bug_id(self) -> str:
        return json.loads((self.out / "confirmed.json").read_text())[0]["id"]

    def test_a_second_audit_of_the_repository_has_fix_branches_of_its_own(self):
        self.through_verify()
        code, first = self.hpf("fix")
        self.assertEqual(code, 0, first)
        # A second audit folder for the same repository and the same file, while the first worktree is there.
        first_out, self.out = self.out, self.out.parent / "audit2"
        self.through_verify()
        code, second = self.hpf("fix")
        self.assertEqual(code, 0, second)
        a, b = first["worktrees"][0], second["worktrees"][0]
        self.assertNotEqual(a["worktree"], b["worktree"])
        # The branch of the first audit is still there with its worktree.
        self.assertTrue(Path(a["worktree"]).is_dir())
        self.assertEqual(git(self.repo, "rev-parse", "--verify", a["branch"]), git(self.repo, "rev-parse", "HEAD"))
        self.out = first_out

    def test_gate_fails_when_a_reviewer_wrote_no_report(self):
        # A worker that cannot sign in ends at once with no report. That is not a clean review.
        self.init()
        self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.runner.no_report = True
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual((code, r["findings"], len(r["failed_runs"])), (1, 0, 1), r)
        code, g = self.hpf("gate")
        self.assertEqual((code, g["verdict"]), (1, "fail"), g)
        self.assertEqual(g["incomplete"], ["review: 1 targets have no reviewer result", "review: 1 runs failed"])
        # A second review with a report makes the audit complete again.
        self.runner.no_report = False
        code, r = self.hpf("review", "--repro-timeout", "2", "--redo")
        self.assertEqual(code, 0, r)
        self.assertNotIn("review: 1 runs failed", self.hpf("status")[1]["not_done"])

    def test_gate_fails_before_the_review(self):
        self.init()
        self.hpf("targets", "--changed", "HEAD~1..HEAD")
        code, r = self.hpf("gate")
        self.assertEqual((code, r["verdict"]), (1, "fail"))
        self.assertIn("review: not run", r["incomplete"])

    def test_gate_fails_on_an_open_bug_and_passes_after_an_accepted_fix(self):
        self.through_verify()
        code, r = self.hpf("gate")
        self.assertEqual((code, r["verdict"], len(r["open"])), (1, "fail", 1))
        self.assertEqual(self.hpf("fix")[0], 0)
        calls = len(self.runner.calls)
        # The fixture function long_one is over 150 lines, so no reviewer reads it: the plain gate fails.
        code, r = self.hpf("gate")
        self.assertEqual((code, r["verdict"], r["open"]), (1, "fail", []), r)
        self.assertEqual([x["function"] for x in r["not_reviewed"]], ["long_one"])
        code, r = self.hpf("gate", "--allow-partial")
        self.assertEqual((code, r["verdict"], r["closed"], r["open"]), (0, "pass", 1, []))
        self.assertEqual(len(self.runner.calls), calls)

    def test_gate_with_a_ref_needs_a_new_repro_result_on_that_commit(self):
        self.through_verify()
        self.assertEqual(self.hpf("fix")[0], 0)
        code, r = self.hpf("gate", "--ref", "HEAD", "--repro-timeout", "5")
        self.assertEqual((code, r["verdict"]), (1, "fail"), r)
        self.assertIn("old result", r["open"][0]["reason"])
        mod = self.repo / "pkg" / "mod.py"
        mod.write_text(mod.read_text().replace("return a - b", "return a + b", 1))
        git(self.repo, "commit", "-q", "-am", "fix add")
        code, r = self.hpf("gate", "--ref", "HEAD", "--repro-timeout", "5", "--allow-partial")
        self.assertEqual((code, r["verdict"], r["closed"]), (0, "pass", 1), r)
        self.assertNotEqual(r["checked_commit"], r["audited_commit"])

    def test_a_repro_that_puts_its_own_project_copy_first_sees_the_ref(self):
        # A worker can write a repro that puts the folder `project` beside it (a copy of the audited source) first on
        # sys.path. The gate must still run it on the checked commit, else a fixed bug stays open.
        own = "import os, sys\nsys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'project'))\n"
        with mock.patch.dict(REPROS, {n: own + text for n, text in REPROS.items()}):
            self.through_verify()
        mod = self.repo / "pkg" / "mod.py"
        mod.write_text(mod.read_text().replace("return a - b", "return a + b", 1))
        git(self.repo, "commit", "-q", "-am", "fix add")
        code, r = self.hpf("gate", "--ref", "HEAD", "--repro-timeout", "5", "--allow-partial")
        self.assertEqual((code, r["verdict"], r["closed"]), (0, "pass", 1), r)

    def test_a_repro_that_does_not_run_on_the_ref_keeps_the_bug_open(self):
        self.through_verify()
        mod = self.repo / "pkg" / "mod.py"
        mod.write_text(mod.read_text().replace("def add(", "def plus("))
        git(self.repo, "commit", "-q", "-am", "rename")
        code, r = self.hpf("gate", "--ref", "HEAD", "--repro-timeout", "5")
        self.assertEqual((code, len(r["open"])), (1, 1), r)
        self.assertIn("does not run", r["open"][0]["reason"])

    def test_a_range_with_no_changed_function_passes_the_gate_with_no_worker(self):
        self.init()
        code, r = self.hpf("targets", "--changed", "HEAD..HEAD")
        self.assertEqual((code, r["targets"]), (0, []), r)
        self.assertEqual(self.hpf("review")[0], 0)
        code, r = self.hpf("gate", "--ref", "HEAD")
        self.assertEqual((code, r["verdict"], r["targets"], r["confirmed_bugs"]), (0, "pass", 0, 0), r)
        self.assertEqual(self.runner.calls, [])

    def test_one_reviewer_session_for_the_functions_of_one_file(self):
        self.init()
        code, r = self.hpf("targets", "--function", "pkg/mod.py:add", "pkg/mod.py:sub")
        self.assertEqual((code, len(r["targets"])), (0, 2), r)
        code, r = self.hpf("review", "--repro-timeout", "2", "--group", "file")
        self.assertEqual((code, r["group"]), (0, "file"), r)
        self.assertEqual(self.runner.count("review"), 1)
        findings = json.loads((self.out / "review.json").read_text())["findings"]
        self.assertEqual(sorted((f["n"], f["function"]) for f in findings), [(1, "add"), (4, "sub")])
        self.assertEqual(self.hpf("status")[1]["not_done"], ["verify: not run"])
        code, r = self.hpf("verify")
        self.assertEqual((code, r["groups"], self.runner.count("verify")), (0, 1, 2), r)
        claims = json.loads((self.out / "verify.json").read_text())["claims"]
        self.assertEqual({c["function"] for c in claims}, {"add", "sub"})

    def test_one_session_for_each_function_and_each_verifier_on_request(self):
        self.init()
        self.hpf("targets", "--function", "pkg/mod.py:add", "pkg/mod.py:sub")
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual((code, r["group"], self.runner.count("review")), (0, "function", 2), r)
        payload = self.runner.calls[0]["graph"]["nodes"][0]["payload"]
        args = payload["extra_args"]
        self.assertEqual(args[args.index("--setting-sources"):][:3], ["--setting-sources", "", "--strict-mcp-config"])
        self.assertEqual(payload["effort"], "medium")
        # The worker gets only the tools of its task: the schemas of all built-in tools were most of each request.
        self.assertEqual(args[args.index("--tools") + 1], "Bash,Read,Grep,Glob,Write,Edit")
        self.assertNotIn("--exclude-dynamic-system-prompt-sections", args)
        self.assertNotIn("--system-prompt", args)
        self.assertNotIn(adapters.READ_LESS.strip(), self.runner.calls[0]["graph"]["nodes"][0]["task"])
        self.runner.first_verdict = "intended"
        code, r = self.hpf("verify", "--all-verifiers")
        self.assertEqual((code, r["group"], r["groups"], self.runner.count("verify")), (0, "function", 2, 4), r)

    def test_the_short_prompt_of_a_reviewer_is_an_option(self):
        self.init()
        self.hpf("targets", "--function", "pkg/mod.py:add")
        code, r = self.hpf("review", "--repro-timeout", "2", "--short-prompt")
        self.assertEqual(code, 0, r)
        node = self.runner.calls[0]["graph"]["nodes"][0]
        args = node["payload"]["extra_args"]
        self.assertEqual(args[args.index("--system-prompt") + 1], adapters.REVIEW_PROMPT)
        self.assertNotIn("--exclude-dynamic-system-prompt-sections", args)
        self.assertIn(adapters.READ_LESS.strip(), node["task"])

    def test_a_verifier_keeps_the_default_system_prompt(self):
        self.through_verify()
        args = next(c for c in self.runner.calls if c["kind"] == "verify")["graph"]["nodes"][0]["payload"]["extra_args"]
        self.assertNotIn("--system-prompt", args)
        self.assertEqual(args[-2:], ["--tools", "Bash,Read,Grep,Glob,Write,Edit"])

    def test_the_second_verifier_runs_only_where_the_first_says_real(self):
        self.init()
        self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual(self.hpf("review", "--repro-timeout", "2")[0], 0)
        self.runner.first_verdict = "intended"
        code, r = self.hpf("verify")
        self.assertEqual((code, r["staged"], self.runner.count("verify")), (0, True, 1), r)
        self.assertEqual({c["model"] for c in self.runner.calls if c["kind"] == "verify"}, {SONNET})
        self.assertEqual(r["classes"], {"by_design": 3})
        self.assertEqual(r["confirmed_bugs"], 0)
        code, g = self.hpf("gate", "--ref", "HEAD", "--allow-partial")
        self.assertEqual((code, g["verdict"]), (0, "pass"), g)

    def test_a_worker_gets_the_user_settings_only_on_request(self):
        self.init()
        self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual(self.hpf("review", "--repro-timeout", "2", "--user-settings")[0], 0)
        self.assertNotIn("extra_args", self.runner.calls[0]["graph"]["nodes"][0]["payload"])

    def test_waive(self):
        self.through_verify()
        bug = self.bug_id()
        self.assertEqual(self.hpf("waive", "--bug", "nothing", "--reason", "x")[0], 2)
        self.assertEqual(self.hpf("waive", "--bug", bug, "--reason", "  ")[0], 2)
        code, r = self.hpf("waive", "--bug", bug, "--reason", "the owner accepts this behavior", "--by", "owner")
        self.assertEqual(code, 0, r)
        code, r = self.hpf("gate", "--ref", "HEAD", "--allow-partial")
        self.assertEqual((code, r["verdict"], r["waived"]), (0, "pass", 1), r)
        self.assertEqual(r["bugs"][0]["reason"], "the owner accepts this behavior")

    def test_second_call_reuses_and_redo_runs(self):
        self.through_verify()
        self.assertEqual(self.hpf("fix")[0], 0)
        counts = (self.runner.count("review"), self.runner.count("verify"), self.runner.count("fix"))
        self.assertEqual(counts, (1, 2, 1))
        self.init()
        for cmd in (["targets", "--changed", "HEAD~1..HEAD"], ["review", "--repro-timeout", "2"], ["verify"], ["fix"]):
            code, r = self.hpf(*cmd)
            self.assertEqual(code, 0, r)
            self.assertEqual(r.get("worker_runs", 0), 0, cmd)
        code, r = self.hpf("audit", "--repo", str(self.repo), "--ref", "HEAD", "--changed", "HEAD~1..HEAD",
                           "--repro-timeout", "2", "--test-cmd", "{python} -m unittest {tests}", "--python", sys.executable)
        self.assertEqual(code, 0, r)
        self.assertEqual((self.runner.count("review"), self.runner.count("verify"), self.runner.count("fix")), counts)
        self.assertEqual(self.hpf("review", "--repro-timeout", "2", "--redo")[1]["worker_runs"], 1)
        self.assertEqual(self.hpf("verify", "--redo")[1]["worker_runs"], 2)
        code, r = self.hpf("fix", "--redo")
        self.assertEqual((code, r["worker_runs"]), (0, 1), r)
        self.assertEqual((self.runner.count("review"), self.runner.count("verify"), self.runner.count("fix")), (2, 4, 2))

    def test_run_folder_names(self):
        self.through_verify()
        banned = ["test", "eval", "bug", "add", "sub", "long_one", "gone"]
        names = [p.name for p in (self.out / "runs").iterdir()]
        self.assertEqual(len(names), 3)
        for c in self.runner.calls:
            self.assertEqual(Path(c["folder"]).parent, self.out / "runs")
        for name in names:
            for word in banned:
                self.assertNotIn(word, name.lower())
            self.assertRegex(name, r"^[0-9]+$")


LUNA, SOL = "gpt-6-luna", "gpt-6.1-sol"


class AdapterTest(FlowCase):
    def review_ready(self) -> None:
        self.init()
        self.assertEqual(self.hpf("targets", "--changed", "HEAD~1..HEAD")[0], 0)

    def test_the_graph_has_the_adapter_and_model_of_the_options_and_no_claude_arguments(self):
        self.review_ready()
        code, r = self.hpf("review", "--repro-timeout", "2", "--adapter", "codex", "--model", SOL)
        self.assertEqual((code, r["adapter"]), (0, "codex"), r)
        graph = self.runner.calls[0]["graph"]
        self.assertEqual((graph["defaults"]["adapter"], graph["defaults"]["model"]), ("codex", SOL))
        payload = graph["nodes"][0]["payload"]
        self.assertEqual(payload, {"extra_args": CODEX_NO_NET, "lean_home": True, "effort": "medium"})
        self.assertNotIn("--setting-sources", json.dumps(graph))
        self.assertNotIn("allowed_tools", payload)
        self.assertEqual(json.loads((self.out / "audit.json").read_text())["adapter"], "codex")

    def test_a_later_command_uses_the_adapter_of_the_audit_folder(self):
        self.review_ready()
        self.assertEqual(self.hpf("review", "--repro-timeout", "2", "--adapter", "codex", "--model", SOL)[0], 0)
        self.runner.first_model = SOL
        code, r = self.hpf("verify", "--models", SOL, LUNA)
        self.assertEqual((code, r["adapter"]), (0, "codex"), r)
        verifiers = [c for c in self.runner.calls if c["kind"] == "verify"]
        self.assertEqual({(c["adapter"], c["model"]) for c in verifiers}, {("codex", SOL), ("codex", LUNA)})
        self.assertEqual(json.loads((self.out / "verify.json").read_text())["adapter"], "codex")
        code, s = self.hpf("status")
        self.assertEqual((code, s["adapter"]), (0, "codex"), s)
        self.assertEqual((s["steps"]["review"]["adapters"], s["steps"]["verify"]["adapters"]), (["codex"], ["codex"]))
        # A short Claude name in a later command of a codex audit folder is an error too.
        self.assertEqual(self.hpf("verify", "--redo")[0], 2)

    def test_redo_function_reviews_only_the_named_target_again(self):
        self.review_ready()
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual(code, 0, r)
        first = r["worker_runs"]
        targets = json.loads((self.out / "targets.json").read_text())["targets"]
        t = targets[0]
        code, r = self.hpf("review", "--repro-timeout", "2", "--redo-function", f"{t['file']}:{t['function']}")
        self.assertEqual((code, r["worker_runs"], r["reused"]), (0, 1, first - 1), r)
        self.assertIn(f"`{t['function']}`", json.dumps(self.runner.calls[-1]["graph"]))
        # A name that is no target is a usage error, and no worker runs.
        calls = len(self.runner.calls)
        self.assertEqual(self.hpf("review", "--redo-function", f"{t['file']}:no_such_function")[0], 2)
        self.assertEqual(self.hpf("review", "--redo-function", "no_colon")[0], 2)
        self.assertEqual(len(self.runner.calls), calls)

    def test_stored_results_of_two_adapters_do_not_mix(self):
        self.review_ready()
        code, r = self.hpf("review", "--repro-timeout", "2")
        self.assertEqual((code, r["worker_runs"], r["adapter"]), (0, 1, "claude-code"), r)
        # The same model id on another adapter is another worker run.
        code, r = self.hpf("review", "--repro-timeout", "2", "--adapter", "codex", "--model", SONNET)
        self.assertEqual((code, r["worker_runs"], r["reused"]), (0, 1, 0), r)
        folders = {c["folder"] for c in self.runner.calls}
        self.assertEqual(len(folders), 2)
        code, r = self.hpf("review", "--repro-timeout", "2", "--adapter", "claude-code")
        self.assertEqual((code, r["worker_runs"], r["reused"]), (0, 0, 1), r)
        records = [json.loads(p.read_text()) for p in (self.out / "records").iterdir()]
        self.assertEqual(sorted(r["adapter"] for r in records), ["claude-code", "codex"])
        # Another effort is another worker run too; the default effort keeps the ids of hpflow 0.4.
        code, r = self.hpf("review", "--repro-timeout", "2", "--effort", "high")
        self.assertEqual((code, r["worker_runs"], r["effort"]), (0, 1, "high"), r)
        self.assertEqual(self.runner.calls[-1]["graph"]["nodes"][0]["payload"]["effort"], "high")

    def test_a_short_claude_name_on_another_adapter_is_a_usage_error(self):
        self.review_ready()
        code, r = self.hpf("review", "--adapter", "codex", "--model", "sonnet")
        self.assertEqual(code, 2, r)
        self.assertIn("short Claude Code name", r["usage_error"])
        self.assertIn("model name that the codex tool knows", r["usage_error"])
        code, r = self.hpf("review", "--adapter", "codex")
        self.assertEqual(code, 2, r)
        self.assertIn("give --model", r["usage_error"])
        code, r = self.hpf("audit", "--repo", str(self.repo), "--ref", "HEAD", "--changed", "HEAD~1..HEAD",
                           "--adapter", "codex", "--model", SOL, "--python", sys.executable)
        self.assertEqual(code, 2, r)
        self.assertIn("give --models", r["usage_error"])
        self.assertEqual(self.runner.calls, [])
        # A command that stops on a usage error does not change the adapter of the audit folder.
        self.assertNotIn("adapter", json.loads((self.out / "audit.json").read_text()))

    def test_codex_has_no_plain_arm(self):
        self.review_ready()
        code, r = self.hpf("review", "--adapter", "codex", "--model", SOL, "--no-shell")
        self.assertEqual(code, 2, r)
        self.assertIn("shell tool", r["usage_error"])
        self.assertEqual(self.runner.calls, [])

    def test_the_command_adapter_needs_a_template_and_stores_it(self):
        self.review_ready()
        code, r = self.hpf("review", "--adapter", "command", "--model", "m1")
        self.assertEqual(code, 2, r)
        self.assertIn("--agent-cmd", r["usage_error"])
        code, r = self.hpf("review", "--adapter", "command", "--model", "m1", "--agent-cmd", "tool 'open")
        self.assertEqual(code, 2, r)
        code, r = self.hpf("review", "--repro-timeout", "2", "--adapter", "command", "--model", "m1",
                           "--agent-cmd", "mytool --model {model} --task {prompt_file}")
        self.assertEqual((code, r["adapter"]), (0, "command"), r)
        self.assertEqual(self.runner.calls[0]["graph"]["nodes"][0]["payload"], {"command": "mytool --model {model} --task {prompt_file}"})
        self.assertEqual(json.loads((self.out / "audit.json").read_text())["agent_cmd"], "mytool --model {model} --task {prompt_file}")
        # A second template is another tool: its results do not mix with the first.
        code, r = self.hpf("review", "--repro-timeout", "2", "--model", "m1", "--agent-cmd", "othertool {prompt_file}")
        self.assertEqual((code, r["worker_runs"]), (0, 1), r)

    def test_an_unknown_adapter_is_a_usage_error(self):
        self.review_ready()
        code, r = self.hpf("review", "--adapter", "hermes", "--model", "x")
        self.assertEqual(code, 2, r)
        self.assertEqual(self.runner.calls, [])

    def test_a_settings_file_with_a_byte_order_mark_is_used(self):
        with tempfile.TemporaryDirectory() as tmp:
            old = os.environ.get("CLAUDE_CONFIG_DIR")
            os.environ["CLAUDE_CONFIG_DIR"] = tmp
            try:
                path = Path(tmp) / "settings.json"
                path.write_bytes(b"\xef\xbb\xbf" + b'{"env": {"A": "1"}}')
                self.assertEqual(adapters.claude_settings_file(), path.resolve())
            finally:
                if old is None:
                    os.environ.pop("CLAUDE_CONFIG_DIR")
                else:
                    os.environ["CLAUDE_CONFIG_DIR"] = old

    def test_a_lean_claude_worker_gets_the_settings_file_of_the_user(self):
        self.review_ready()
        with tempfile.TemporaryDirectory() as tmp:
            old = os.environ.get("CLAUDE_CONFIG_DIR")
            os.environ["CLAUDE_CONFIG_DIR"] = tmp
            try:
                (Path(tmp) / "settings.json").write_text('{"env": {"A": "1"}}')
                self.assertEqual(self.hpf("review", "--repro-timeout", "2")[0], 0)
                (Path(tmp) / "settings.json").write_text('[1]')
                self.assertEqual(self.hpf("review", "--repro-timeout", "2", "--redo")[0], 0)
            finally:
                if old is None:
                    os.environ.pop("CLAUDE_CONFIG_DIR")
                else:
                    os.environ["CLAUDE_CONFIG_DIR"] = old
            first, second = (c["graph"]["nodes"][0]["payload"]["extra_args"] for c in self.runner.calls)
        self.assertEqual(first[:2], ["--settings", str((Path(tmp) / "settings.json").resolve())])
        # A file that is not a JSON object is not passed, as with Puppetmaster 1.52.0.
        self.assertNotIn("--settings", second)

    def test_an_unknown_cost_is_null_not_zero(self):
        self.review_ready()
        code, r = self.hpf("review", "--repro-timeout", "2", "--adapter", "codex", "--model", SOL)
        self.assertEqual(code, 0, r)
        self.assertIsNone(r["cost_usd_api_equivalent"])
        self.assertEqual(r["cost_unknown_runs"], 1)
        code, s = self.hpf("status")
        self.assertIsNone(s["steps"]["review"]["cost_usd_api_equivalent"], s)
        self.assertEqual(s["steps"]["verify"]["cost_usd_api_equivalent"], 0)


class CostTest(unittest.TestCase):
    def test_rule(self):
        steps = [{"node": "work", "reported_usd": 0.4}, {"node": "work", "reported_usd": 0.5}]
        nodes = apply_cost_rule(steps)
        self.assertAlmostEqual(nodes["work"], 0.5)
        self.assertAlmostEqual(steps[0]["cost_usd"], 0.4)
        self.assertAlmostEqual(steps[1]["cost_usd"], 0.1)

    def test_an_unknown_cost_makes_the_total_unknown(self):
        steps = [{"node": "work", "reported_usd": 0.4}, {"node": "check"}, {"node": "work", "reported_usd": None}]
        self.assertIsNone(apply_cost_rule(steps))
        self.assertIsNone(steps[2]["cost_usd"])
        self.assertNotIn("cost_usd", steps[1])


def alive(pid: int) -> bool:
    """True while the process `pid` runs. On Windows `os.kill(pid, 0)` ends the process, so this asks the kernel."""
    if os.name == "nt":
        import ctypes
        kernel = ctypes.windll.kernel32  # type: ignore[attr-defined]
        kernel.OpenProcess.restype = ctypes.c_void_p
        handle = kernel.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not handle:
            return False
        code = ctypes.c_ulong()
        ok = kernel.GetExitCodeProcess(ctypes.c_void_p(handle), ctypes.byref(code))
        kernel.CloseHandle(ctypes.c_void_p(handle))
        return bool(ok) and code.value == 259  # STILL_ACTIVE
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def gone(pid: int, seconds: float = 5) -> bool:
    """True when the process `pid` ends within `seconds`."""
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        if not alive(pid):
            return True
        time.sleep(0.05)
    return False


# A Python child that sleeps. The tests start it, and not `sh` or `sleep`, so they run on each system.
SLEEPER = "[sys.executable, '-c', 'import time; time.sleep(30)']"


class ProcessGroupTest(unittest.TestCase):
    def test_timeout_ends_the_whole_group(self):
        start = time.monotonic()
        leader = ("import subprocess, sys, time\n"
                  f"p = subprocess.Popen({SLEEPER})\n"
                  "print(p.pid, flush=True)\n"
                  "time.sleep(30)\n")
        code, out, _ = run_group([sys.executable, "-c", leader], timeout=3)
        self.assertIsNone(code)
        self.assertLess(time.monotonic() - start, 15)
        self.assertTrue(gone(int(out.split()[0])), "the child of the command still runs after the timeout")

    @unittest.skipIf(os.name == "nt", "Windows has no process group signal: `taskkill /T` cannot find the children of "
                                      "a leader that is gone (README, Limits)")
    def test_a_child_left_after_a_normal_exit_ends(self):
        leader = ("import subprocess, sys\n"
                  f"p = subprocess.Popen({SLEEPER}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                  "print(p.pid)\n")
        code, out, _ = run_group([sys.executable, "-c", leader], timeout=10)
        self.assertEqual(code, 0)
        self.assertTrue(gone(int(out.split()[0])))

    def test_repro_timeout_ends_its_children(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pidfile = root / "pid"
            snippet = root / "s.py"
            snippet.write_text("def run():\n    import subprocess, sys, time\n"
                               f"    p = subprocess.Popen({SLEEPER})\n"
                               f"    open({str(pidfile)!r}, 'w').write(str(p.pid))\n"
                               "    time.sleep(30)\n")
            got = run_snippet(root, snippet, root / "home", sys.executable, timeout=3)
            self.assertEqual(got["error"], "time limit", got)
            self.assertTrue(gone(int(pidfile.read_text())))


    def test_a_copy_of_the_source_beside_the_repro_is_the_tree(self):
        # `<run>/project` (and `<run>/base` of a change review) is a copy of the audited source. A repro that puts it
        # first on sys.path, in any form, must import the tree that the run checks.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tree, run_dir = root / "tree", root / "run"
            for where, value in ((tree, "new"), (run_dir / "project", "old"), (run_dir / "base", "old")):
                (where / "pkg").mkdir(parents=True)
                (where / "pkg" / "__init__.py").write_text("")
                (where / "pkg" / "mod.py").write_text(f"VALUE = {value!r}\n")
            here = "os.path.dirname(os.path.abspath(__file__))"
            forms = [f"sys.path.insert(0, os.path.join({here}, 'project'))",
                     f"sys.path.insert(0, os.path.join({here}, 'project', ''))",
                     f"sys.path.append(os.path.join({here}, 'base'))\nsys.path[:] = sys.path[-1:] + sys.path[:-1]",
                     f"sys.path = [os.path.join({here}, 'project', 'pkg', '..')] + sys.path"]
            for n, form in enumerate(forms):
                snippet = run_dir / f"finding_{n}.py"
                snippet.write_text(f"import os, sys\n{form}\nfrom pkg.mod import VALUE\n\n\n"
                                   "def run():\n    import pkg.mod\n    return VALUE + ' ' + pkg.mod.__file__\n")
                got = run_snippet(tree, snippet, root / "home", sys.executable, timeout=10)
                self.assertTrue(got.get("ok"), (form, got))
                value, where = got["result"].split(" ", 1)
                self.assertEqual(value, "new", (form, got))
                self.assertTrue(os.path.realpath(where).startswith(os.path.realpath(tree)), (form, got))


class ConcurrencyTest(unittest.TestCase):
    def test_default_is_five(self):
        self.assertEqual(DirectRunner(Path("/nonexistent")).concurrency, 5)
        args = build_parser().parse_args(["review", "--out", "/nonexistent"])
        self.assertEqual(args.concurrency, 5)

    def test_runner_limits_parallel_flows(self):
        runner = DirectRunner(Path("/nonexistent"), concurrency=2)
        lock, live, peak = threading.Lock(), [0], [0]

        def fake(graph: Dict[str, Any], folder: Path) -> Dict[str, Any]:
            with lock:
                live[0] += 1
                peak[0] = max(peak[0], live[0])
            time.sleep(0.2)
            with lock:
                live[0] -= 1
            return {"status": "done"}

        runner._run = fake  # type: ignore[method-assign]
        threads = [threading.Thread(target=runner.run, args=({}, Path("/nonexistent"))) for _ in range(6)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(peak[0], 2)

    def test_concurrency_zero_is_a_usage_error(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main(["status", "--out", "/nonexistent", "--concurrency", "0"], runner=FakeRunner())
        self.assertEqual(code, 2)


if __name__ == "__main__":
    unittest.main()
