"""The gate fails when `targets` left code unreviewed, and the list options keep each value. No model call.

The CI audit of hpflow 0.7.0 ran with `--max 12`: each run reviewed the same 12 functions of `cli.py`, skipped up to
547 others, and the gate passed each time.
"""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import cli, commands  # noqa: E402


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
        self.assertEqual((r["verdict"], r["coverage"]["reviewed"], r["coverage"]["not_reviewed"]), ("fail", 0, 1))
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


class ReportNotReviewedTest(unittest.TestCase):
    AUDIT = {"repo": "/r", "commit": "0" * 40}

    def test_the_report_lists_the_code_that_no_reviewer_read(self):
        text = commands.report_md(self.AUDIT, ["m1", "m2"], [], [],
                                  [{"file": "pkg/b.py", "function": "g", "reason": "over --max 12"},
                                   {"file": "pkg/c.py", "function": None, "reason": "the file does not parse"}])
        self.assertIn("## Not reviewed (2)", text)
        self.assertIn("| `pkg/b.py` | g | over --max 12 |", text)
        self.assertIn("| `pkg/c.py` | (the file) | the file does not parse |", text)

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
