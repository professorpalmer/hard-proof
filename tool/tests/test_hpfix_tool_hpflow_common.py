"""Regression tests of shell_quote, run_group and git in hpflow.common."""
from __future__ import annotations

import os
import sys
import time
import unittest
from pathlib import Path

TOOL = Path(__file__).resolve().parent.parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))

from hpflow import common  # noqa: E402
from hpflow.common import run_group, shell_quote  # noqa: E402


class WindowsQuoteTest(unittest.TestCase):
    def setUp(self):
        self.old = common.WINDOWS
        common.WINDOWS = True

    def tearDown(self):
        common.WINDOWS = self.old

    def test_cmd_metacharacters_are_quoted(self):
        self.assertEqual(shell_quote("a&calc"), '"a&calc"')
        self.assertEqual(shell_quote(r"C:\R&D\out"), r'"C:\R&D\out"')
        self.assertEqual(shell_quote("a|b"), '"a|b"')

    def test_a_trailing_backslash_doubles_inside_quotes(self):
        self.assertEqual(shell_quote("C:\\R&D\\"), '"C:\\R&D\\\\"')

    def test_plain_and_spaced_arguments_keep_their_form(self):
        self.assertEqual(shell_quote(r"C:\Python\python.exe"), r"C:\Python\python.exe")
        self.assertEqual(shell_quote(r"C:\Program Files\a&b"), r'"C:\Program Files\a&b"')


class PosixQuoteTest(unittest.TestCase):
    def test_posix_quote_is_unchanged(self):
        old = common.WINDOWS
        common.WINDOWS = False
        try:
            self.assertEqual(shell_quote("a&calc"), "'a&calc'")
            self.assertEqual(shell_quote("plain"), "plain")
        finally:
            common.WINDOWS = old


@unittest.skipIf(os.name == "nt", "the test command uses POSIX sh")
class BackgroundChildTest(unittest.TestCase):
    def test_a_background_child_does_not_hold_the_result(self):
        start = time.monotonic()
        result = run_group("sleep 30 & echo done", shell=True, timeout=10)
        self.assertEqual(result, (0, "done\n", ""))
        self.assertLess(time.monotonic() - start, 8)

    def test_a_command_that_runs_too_long_still_times_out(self):
        code, out, _ = run_group("echo start; sleep 30", shell=True, timeout=1)
        self.assertIsNone(code)
        self.assertEqual(out, "start\n")

    def test_exit_code_output_and_input_stay(self):
        self.assertEqual(run_group("cat; echo err >&2; exit 3", shell=True, timeout=10, stdin="hi\n"),
                         (3, "hi\n", "err\n"))
        big = "x" * 1_000_000
        code, out, _ = run_group([sys.executable, "-c", "import sys; sys.stdout.write(sys.stdin.read())"],
                                 timeout=30, stdin=big)
        self.assertEqual((code, len(out)), (0, len(big)))


class GitExactBytesTest(unittest.TestCase):
    """A name that is not UTF-8 must come back from git() as the real name, so it can go back to git."""

    def setUp(self):
        import subprocess
        import tempfile
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / "repo"
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True, capture_output=True)
        blob = subprocess.run(["git", "-C", str(self.repo), "hash-object", "-w", "--stdin"], input=b"x\n",
                              check=True, capture_output=True).stdout.strip()
        # Index entries only: a file system such as APFS cannot hold the Latin-1 name.
        entries = b"".join(b"100644 " + blob + b"\t" + name + b"\0" for name in (b"caf\xe9.py", b"caf\xc3\xa9.py"))
        subprocess.run(["git", "-C", str(self.repo), "update-index", "-z", "--index-info"], input=entries,
                       check=True, capture_output=True)

    def tearDown(self):
        self.tmp.cleanup()

    def test_a_name_that_is_not_utf8_keeps_its_bytes(self):
        code, out = common.git(self.repo, "ls-files", "-z")
        self.assertEqual(code, 0)
        self.assertEqual(sorted(out.split("\0")[:-1]), sorted(["caf\udce9.py", "café.py"]))
        self.assertNotIn("�", out)
        # UTF-8 output and the output of text mode stay as before.
        self.assertEqual(common.decode("café\r\n".encode("utf-8"), exact=True), "café\r\n")
        self.assertEqual(common.decode(b"caf\xe9\r\n"), "caf�\n")
        self.assertEqual(run_group([sys.executable, "-c", "import sys; sys.stdout.write(sys.stdin.read())"],
                                   timeout=30, stdin="café\n"), (0, "café\n", ""))

    def test_names_from_ls_files_go_back_to_checkout_index(self):
        # As write_commit does it. --temp writes files with plain names, so each file system can run it.
        _, names = common.git(self.repo, "ls-files", "-z")
        code, out = common.git(self.repo, "checkout-index", "--temp", "-z", "--stdin", stdin=names)
        self.assertEqual(code, 0, out)
        self.assertNotIn("not in the cache", out)


# A name from git with the Latin-1 byte 0xE9, as git() gives it.
LATIN1_NAME = "pkg/caf\udce9.py"


class EscapedNameUsersTest(unittest.TestCase):
    """The code after git() takes a name with a surrogate escape and keeps its bytes."""

    def test_digest_of_an_escaped_name(self):
        import hashlib
        from hpflow.commands import make_target
        fn = {"function": "add", "nth": 1, "of": 1, "start": 1, "end": 2}
        target = make_target(LATIN1_NAME, fn, "changed")
        h = hashlib.sha256(b"target|pkg/caf\xe9.py|add").hexdigest()
        self.assertEqual(target["id"], str(int(h[:16], 16)).zfill(20))
        # The id of a UTF-8 name stays as before.
        h = hashlib.sha256("target|pkg/café.py|add".encode("utf-8")).hexdigest()
        self.assertEqual(common.digest("target", "pkg/café.py", "add"), str(int(h[:16], 16)).zfill(20))

    @unittest.skipIf(os.name == "nt", "the command tool is POSIX true")
    def test_a_task_that_names_an_escaped_file_is_written(self):
        import tempfile
        from hpflow import adapters
        from hpflow.direct import DirectRunner
        from hpflow.runner import agent_graph
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "work").mkdir()
            graph = agent_graph("f", f"Read {LATIN1_NAME}.", [], "command", "m",
                                adapters.payload("command", agent_cmd="true"))
            DirectRunner(root / "graphs").run(graph, root / "work")
            prompts = [p.read_bytes() for p in root.rglob("*.prompt.txt")]
            self.assertTrue(prompts)
            self.assertTrue(all(b"pkg/caf\xe9.py" in p for p in prompts), prompts)


TESTS = Path(__file__).resolve().parent
if str(TESTS) not in sys.path:
    sys.path.insert(0, str(TESTS))

from test_change_review import ChangeCase  # noqa: E402
from test_hpflow import FlowCase  # noqa: E402


class ChangeDiffBytesTest(ChangeCase):
    def setUp(self) -> None:
        super().setUp()
        # Content, not a name: each file system can hold it.
        (self.repo / "pkg" / "notes.txt").write_bytes(b"caf\xe9\n")
        common.git(self.repo, "add", "-A")
        # A runner can have no git identity, and then the commit fails.
        code, out = common.git(self.repo, "-c", "user.name=t", "-c", "user.email=t@localhost", "commit", "-q", "--amend",
                               "--no-edit")
        self.assertEqual(code, 0, out)

    def test_a_diff_that_is_not_utf8_keeps_its_bytes(self):
        self.init()
        code, r = self.change()
        self.assertEqual(code, 0, r)
        survey = self.runner.parts("survey")[0]
        self.assertIn(b"+caf\xe9\n", (Path(survey["folder"]) / "change.diff").read_bytes())


class ReportBytesTest(FlowCase):
    def test_a_report_with_an_escaped_name_is_written(self):
        from unittest import mock
        from hpflow import commands
        real = commands.report_md
        with mock.patch.object(commands, "report_md", lambda *a: real(*a) + f"\n{LATIN1_NAME}\n"):
            self.through_verify()
        self.assertIn(b"pkg/caf\xe9.py", (self.out / "REPORT.md").read_bytes())


if __name__ == "__main__":
    unittest.main()
