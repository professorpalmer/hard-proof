"""The gate fails when `targets` left code unreviewed, and the list options keep each value. No model call.

The CI audit of hpflow 0.7.0 ran with `--max 12`: each run reviewed the same 12 functions of `cli.py`, skipped up to
547 others, and the gate passed each time.
"""
from __future__ import annotations

import io
import json
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import cli, commands  # noqa: E402
from hpflow.cli import main  # noqa: E402


def git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                   check=True, capture_output=True, text=True)


class GateCoverageTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.out = Path(self._tmp.name).resolve() / "out"
        self.out.mkdir()
        self.put("audit.json", {"repo": str(self.out), "commit": "0" * 40, "paths": ["pkg"], "python": sys.executable})
        self.put("review.json", {"runs": [], "findings": []})

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def put(self, name: str, data) -> None:
        (self.out / name).write_text(json.dumps(data))

    def targets(self, skipped=None) -> None:
        # No target: the coverage rule is the one under test, not the state of the review.
        data = {"targets": []}
        if skipped is not None:
            data["skipped"] = skipped
        self.put("targets.json", data)

    def gate(self, allow_partial: bool = False) -> dict:
        return commands.cmd_gate(commands.Context(self.out, None), None, 60, allow_partial)

    def test_a_function_over_max_fails_the_gate(self):
        self.targets([{"file": "pkg/b.py", "function": "g", "reason": "over --max 12"}])
        r = self.gate()
        self.assertEqual((r["verdict"], r["coverage"]["not_reviewed"]), ("fail", 1))
        self.assertEqual([x["function"] for x in r["not_reviewed"]], ["g"])

    def test_each_reason_that_leaves_code_unreviewed_fails_the_gate(self):
        for reason in ("too long (152 lines, the limit is 150)", "the file does not parse",
                       "the file does not parse at the end of the range"):
            self.targets([{"file": "pkg/b.py", "function": None, "reason": reason}])
            self.assertEqual(self.gate()["verdict"], "fail", reason)

    def test_allow_partial_passes_and_still_reports_the_coverage(self):
        self.targets([{"file": "pkg/b.py", "function": "g", "reason": "over --max 12"}])
        r = self.gate(allow_partial=True)
        self.assertEqual((r["verdict"], r["coverage"]["not_reviewed"], r["coverage"]["allow_partial"]), ("pass", 1, True))

    def test_test_files_and_removed_functions_do_not_count(self):
        self.targets([{"file": "tests/test_a.py", "function": "test_x", "reason": "test file"},
                      {"file": "tests/test_b.py", "function": None, "reason": "test file"},
                      {"file": "pkg/a.py", "function": "old", "reason": "removed"}])
        r = self.gate()
        self.assertEqual((r["verdict"], r["coverage"]["not_reviewed"]), ("pass", 0))

    def test_a_targets_file_with_no_skipped_list_passes(self):
        # An audit folder of an older hpflow, or of named targets with nothing skipped.
        self.targets()
        self.assertEqual(self.gate()["verdict"], "pass")

    def test_the_cli_flag_reaches_the_gate(self):
        self.targets([{"file": "pkg/b.py", "function": "g", "reason": "over --max 12"}])
        for argv, verdict in ((["gate", "--out", str(self.out)], "fail"),
                              (["gate", "--out", str(self.out), "--allow-partial"], "pass")):
            args = cli.build_parser().parse_args(argv)
            self.assertEqual(cli.run_command(args, commands.Context(self.out, None))["verdict"], verdict, argv)


class BrokenTestFileTest(unittest.TestCase):
    """A changed test file that does not parse holds no code under audit: `targets` names it a test file, and the
    gate does not count it as unreviewed code."""

    def test_a_test_file_that_does_not_parse_is_a_test_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo, out = Path(tmp).resolve() / "repo", Path(tmp).resolve() / "out"
            (repo / "pkg").mkdir(parents=True)
            (repo / "tests").mkdir()
            (repo / "pkg" / "__init__.py").write_text("")
            (repo / "pkg" / "a.py").write_text("def f():\n    return 1\n")
            (repo / "tests" / "test_a.py").write_text("def test_f():\n    assert True\n")
            git(repo, "init", "-q")
            git(repo, "add", ".")
            git(repo, "commit", "-q", "-m", "a")
            (repo / "tests" / "test_a.py").write_text("def test_f(:\n")
            git(repo, "commit", "-q", "-am", "b")

            def hpf(*args: str) -> tuple:
                buf = io.StringIO()
                with redirect_stdout(buf):
                    code = main([*args, "--out", str(out)])
                return code, json.loads(buf.getvalue())

            code, r = hpf("init", "--repo", str(repo), "--ref", "HEAD", "--python", sys.executable)
            self.assertEqual(code, 0, r)
            code, r = hpf("targets", "--changed", "HEAD~1..HEAD")
            self.assertEqual(code, 0, r)
            self.assertEqual(r["skipped"], [{"file": "tests/test_a.py", "function": None, "reason": "test file"}])
            self.assertEqual(commands.not_reviewed(commands.Context(out, None)), [])


class OldTargetsFileTest(unittest.TestCase):
    """An audit folder of hpflow 0.7.0 can name a broken test file "does not parse". In `--changed` mode it is a test
    file all the same, so the gate does not count it. A named target (`--file`) still counts."""

    def run_on(self, mode: str) -> list:
        entry = {"file": "tests/test_bad.py", "function": None, "reason": "the file does not parse at the end of the range"}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "targets.json").write_text(json.dumps({"mode": mode, "targets": [], "skipped": [entry]}))
            return commands.not_reviewed(commands.Context(out, None))

    def test_changed_mode_skips_a_test_file(self):
        self.assertEqual(self.run_on("changed"), [])

    def test_named_mode_counts_it(self):
        self.assertEqual(len(self.run_on("named")), 1)


class CodeCellTest(unittest.TestCase):
    """The text in a code span of REPORT.md is the value itself: Markdown does not process escapes there."""

    def test_a_backslash_stays_single(self):
        self.assertEqual(commands.code_cell("'a\\nb'"), "`'a\\nb'`")

    def test_a_bar_gets_the_escape_of_the_table(self):
        self.assertEqual(commands.code_cell("a|b"), "`a\\|b`")

    def test_a_backtick_gets_a_longer_fence(self):
        self.assertEqual(commands.code_cell("a`b"), "``a`b``")
        self.assertEqual(commands.code_cell("`x``"), "``` `x`` ```")

    def test_spaces_at_the_two_ends_are_kept(self):
        self.assertEqual(commands.code_cell(" x "), "`  x  `")

    def test_a_run_of_spaces_stays_and_a_line_feed_is_one_space(self):
        self.assertEqual(commands.code_cell("'a  b'"), "`'a  b'`")
        self.assertEqual(commands.code_cell("a\n\tb"), "`a  b`")

    def test_a_dunder_name_in_not_reviewed_is_code(self):
        text = commands.report_md(ReportNotReviewedTest.AUDIT, ["m1"], [], [],
                                  [{"file": "pkg/b.py", "function": "Foo.__init__", "reason": "over --max 1"}])
        self.assertIn("| `pkg/b.py` | `Foo.__init__` | over --max 1 |", text)

    def test_no_text_gives_no_span(self):
        self.assertEqual((commands.code_cell(None), commands.code_cell("  ")), ("", ""))


class CellCodeSpanTest(unittest.TestCase):
    """Free text of a reviewer (a claim) can hold a code span. Its backslashes stay single there."""

    def test_a_backslash_in_a_code_span_stays_single(self):
        self.assertEqual(commands.cell("gives `'\\n'` not C:\\x"), "gives `'\\n'` not C:\\\\x")

    def test_a_bar_in_a_code_span_gets_the_table_escape(self):
        self.assertEqual(commands.cell("`a|b` c|d"), "`a\\|b` c\\|d")

    def test_a_longer_fence_closes_only_on_a_run_of_its_length(self):
        self.assertEqual(commands.cell("``a`\\b``"), "``a`\\b``")

    def test_a_backtick_with_no_close_is_plain_text(self):
        self.assertEqual(commands.cell("a ` b\\c"), "a ` b\\\\c")
        self.assertEqual(commands.cell("``a`\\b"), "``a`\\\\b")


class ReportNotReviewedTest(unittest.TestCase):
    AUDIT = {"repo": "/r", "commit": "0" * 40}

    def test_the_report_lists_the_code_that_no_reviewer_read(self):
        text = commands.report_md(self.AUDIT, ["m1", "m2"], [], [],
                                  [{"file": "pkg/b.py", "function": "g", "reason": "over --max 12"},
                                   {"file": "pkg/c.py", "function": None, "reason": "the file does not parse"}])
        self.assertIn("## Not reviewed (2)", text)
        self.assertIn("| `pkg/b.py` | `g` | over --max 12 |", text)
        self.assertIn("| `pkg/c.py` | (the file) | the file does not parse |", text)

    def test_the_header_does_not_count_the_verifiers(self):
        text = commands.report_md(self.AUDIT, ["m1", "m2", "m3"], [], [], [])
        self.assertIn("Grade 2 is the agreement of the verifier agents", text)
        self.assertNotIn("two agents", text)

    def test_a_full_review_says_none(self):
        text = commands.report_md(self.AUDIT, ["m1", "m2"], [], [], [])
        self.assertIn("## Not reviewed (0)\n\nNone.", text)


class RepeatedListOptionTest(unittest.TestCase):
    """A list option given two times keeps the values of each time. Before, only the last values stayed, and the
    targets of the first `--function` were dropped with no error and no `skipped` entry."""

    def parse(self, argv: list):
        return cli.build_parser().parse_args(argv)

    def test_repeated_function_and_file_keep_each_value(self):
        a = self.parse(["targets", "--out", "o", "--function", "a.py:f", "b.py:g", "--function", "c.py:h"])
        self.assertEqual(a.functions, ["a.py:f", "b.py:g", "c.py:h"])
        a = self.parse(["targets", "--out", "o", "--file", "a.py", "--file", "b.py"])
        self.assertEqual(a.files, ["a.py", "b.py"])

    def test_repeated_paths_only_and_models_keep_each_value(self):
        a = self.parse(["init", "--out", "o", "--repo", ".", "--ref", "HEAD", "--paths", "pkg", "--paths", "tests"])
        self.assertEqual(a.paths, ["pkg", "tests"])
        a = self.parse(["fix", "--out", "o", "--only", "A", "--only", "B"])
        self.assertEqual(a.only, ["A", "B"])
        a = self.parse(["verify", "--out", "o", "--models", "sonnet", "--models", "opus"])
        self.assertEqual(a.models, ["sonnet", "opus"])

    def test_one_option_with_no_repeat_is_unchanged(self):
        self.assertEqual(self.parse(["targets", "--out", "o", "--function", "a.py:f"]).functions, ["a.py:f"])
        self.assertIsNone(self.parse(["targets", "--out", "o", "--file", "a.py"]).functions)


if __name__ == "__main__":
    unittest.main()
