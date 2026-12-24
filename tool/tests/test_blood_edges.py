"""Edges of the Blood support that the audit of hpflow found in its own change. No compiler and no model call."""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import adapters, blood, briefs, direct, lang  # noqa: E402
from hpflow.common import WORKER_TRY, CommitTree, StepError  # noqa: E402
from hpflow.ledger import commit_reader  # noqa: E402


class Folder(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-be-")
        self.top = Path(self._tmp.name).resolve()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def put(self, rel: str, text: str = "") -> Path:
        p = self.top / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(text.encode("utf-8"))
        return p

    def link(self) -> Path:
        link = self.top / "link"
        try:
            link.symlink_to(self.top / "tree", target_is_directory=True)
        except OSError:
            self.skipTest("no symbolic links here")
        return link


class Packages(Folder):
    def test_a_path_that_leaves_the_tree_has_no_package(self) -> None:
        self.put("package.blood")
        self.put("tree/package.blood")
        for file in ("../x.blood", "a/../../x.blood"):
            self.assertIsNone(blood.package_dir(self.top / "tree", file))
            self.assertIn("no Blood package", str(blood.no_package(self.top / "tree", file)))
        self.assertEqual(blood.package_dir(self.top / "tree", "a/../x.blood"), self.top / "tree")

    def test_a_tree_through_a_link_ends_at_the_tree(self) -> None:
        self.put("package.blood")
        self.put("tree/package.blood")
        link = self.link()
        self.assertEqual(blood.project_dir(link, link), self.top / "tree")

    def test_a_package_that_leaves_the_tree_is_its_own_project(self) -> None:
        self.put("package.blood")
        self.put("other/package.blood")
        self.put("tree/package.blood")
        self.assertEqual(blood.project_dir(self.top / "tree", self.top / "tree" / ".." / "other"), self.top / "other")

    def test_a_c_file_with_two_mentions(self) -> None:
        self.put("package.blood", 'c_sources: ["a.c", "./a.c"]')
        self.assertEqual(blood.missing_inputs(self.top, self.top), [self.top / "a.c"])

    def test_a_missing_c_file_through_a_link(self) -> None:
        self.put("tree/package.blood", 'c_sources: ["native/a.c"]')
        link = self.link()
        self.assertEqual(blood.missing_inputs(link, link), [self.top / "tree" / "native" / "a.c"])

    def test_the_compiler_has_a_full_path(self) -> None:
        with mock.patch.object(blood.shutil, "which", return_value=os.path.join("bin", "blood")):
            self.assertTrue(os.path.isabs(blood.on_path()))


class Text(unittest.TestCase):
    def test_the_c_files_of_a_manifest(self) -> None:
        text = 'name: "a \\" b",\n// c_sources: ["old.c"]\nurl: "http://x/y",\nc_sources: ["new.c"], // "gone.c"\n'
        for end in ("\n", "\r\n", "\r"):
            self.assertEqual(blood.manifest_files(text.replace("\n", end)), ["new.c"])

    def test_a_header_name_in_small_letters(self) -> None:
        self.assertEqual(list(blood.messages(b'content-length: 8\r\n\r\n{"id":1}')), [{"id": 1}])
        self.assertEqual(list(blood.messages(b'X-Content-Length: 9\r\nContent-Length: 8\r\n\r\n{"id":1}')), [{"id": 1}])

    def test_an_answer_that_is_not_json(self) -> None:
        for body in (b"{x", b"\xff\xfe"):
            with self.assertRaises(blood.NotLoaded):
                list(blood.messages(b"Content-Length: %d\r\n\r\n" % len(body) + body))

    def test_only_one_byte_order_mark(self) -> None:
        self.assertEqual(blood.lines_of("\ufeff\ufeffa"), ["\ufeffa"])

    def test_an_offset_after_the_end_of_a_line(self) -> None:
        for end in ("\n", "\r\n", "\r"):
            self.assertEqual(blood.index_of(f"ab{end}cd{end}")({"line": 0, "character": 10}), 2)

    def test_only_a_line_end_ends_a_comment(self) -> None:
        for c in "\u2028\u2029\x0b\x0c\x1c\x85":
            self.assertFalse(blood.has_definitions(f"namespace a\n// one{c}fn two()\n"))
        self.assertTrue(blood.has_definitions("namespace a\rfn two() {}\r"))
        self.assertEqual(blood.namespace_of("// a\u2028namespace no\nnamespace yes\n"), "yes")

    def test_the_numbers_of_a_range(self) -> None:
        words = lambda text: [t for t, _, _ in blood.lex(text, 0, len(text))]  # noqa: E731
        self.assertEqual(words("0..10"), ["0", "..", "10"])
        self.assertEqual(words("1..=n"), ["1", "..=", "n"])
        self.assertEqual(words("1.5 0xff 1_000 2.0f32 x.0"), ["1.5", "0xff", "1_000", "2.0f32", "x", ".", "0"])

    def test_the_source_of_a_function_has_plain_line_ends(self) -> None:
        text = "fn a() {\r  1\r\n}"
        with mock.patch.object(blood, "find", return_value={"at": 0, "to": len(text)}):
            self.assertEqual(blood.function_source(Path("."), "a.blood", text, "a"), "fn a() {\n  1\n}\n")


class Errors(Folder):
    def read(self, errors: dict) -> blood.NotLoaded:
        def ask(exe, folder, path, text):
            root = path.parent
            return [], {root / k: v for k, v in errors.items()}
        with mock.patch.object(blood, "ask", ask), self.assertRaises(blood.NotLoaded) as e:
            blood.read("blood", {"a.blood": b"", "b.blood": b""}, Path("."), "a.blood", "namespace a\n")
        return e.exception

    def test_an_error_of_another_file_is_not_the_fault_of_this_one(self) -> None:
        both = self.read({"a.blood": ["line 1: unbound name x"], "b.blood": ["line 2: syntax"]})
        self.assertFalse(both.own)
        self.assertIn("b.blood, line 2: syntax", str(both))
        self.assertTrue(self.read({"a.blood": ["line 1: syntax"]}).own)


class Limits(Folder):
    def test_the_limit_of_one_test_reaches_the_compiler(self) -> None:
        self.put("package.blood")
        seen = {}

        def run(tree, repo, package, args, db, timeout, env, limit):
            seen.update(timeout=timeout, limit=limit)
            return 0, {"picked": 1, "passed": 1}, ""
        for given, limit in (([], 300), (["--timeout", "5000"], 5000)):
            with mock.patch.object(blood, "run_tests", run), mock.patch.object(blood.Path, "cwd", return_value=self.top), \
                    mock.patch("sys.stdout"):
                self.assertEqual(blood.main(["test", *given, "a.blood"]), 0)
            self.assertEqual(seen["limit"], limit)
            self.assertGreaterEqual(seen["timeout"], limit + blood.BUILD_TIMEOUT)

    def test_a_test_that_did_not_compile_is_a_test(self) -> None:
        self.put("package.blood")
        for why, code in (([], blood.BUILD_FAILED), ([{"why": "no matching tests"}], blood.NO_TESTS)):
            report = {"picked": 0, "refused": 1, "refusals": why}
            with mock.patch.object(blood, "run_tests", return_value=(1, report, "")), mock.patch("sys.stdout"):
                self.assertEqual(blood.test(self.top, None, "a.blood", ["a.blood"], False, False, 300), code)

    def test_the_tests_of_each_package_with_a_changed_file(self) -> None:
        for f in ("a/package.blood", "a/x.blood", "b/package.blood", "b/y.blood", "b/z.blood"):
            self.put(f)
        ran = []
        with mock.patch("hpflow.common.run_group", lambda command, *a, **k: (ran.append(command), (0, "", ""))[1]):
            got = lang.named("blood").suite_problems({"blood_test": "T", "file": "a/x.blood"}, self.top,
                                                     ["a/x.blood", "b/y.blood", "b/z.blood"], "", None)
        self.assertEqual(got, ([], []))
        self.assertEqual(ran, ["T --related a/x.blood a/x.blood", "T --related b/y.blood b/y.blood b/z.blood"])
        ran.clear()  # A deleted file reaches no test, so each test of each package runs.
        with mock.patch("hpflow.common.run_group", lambda command, *a, **k: (ran.append(command), (0, "", ""))[1]):
            lang.named("blood").suite_problems({"blood_test": "T", "file": "a/x.blood"}, self.top, ["a/x.blood", "b/gone.blood"], "", None)
        self.assertEqual(ran, ["T --all a/x.blood", "T --all b/gone.blood"])


class Worker(unittest.TestCase):
    def test_a_worker_can_run_blood(self) -> None:
        """The briefs of a Blood file tell a worker to run `blood`, and a shell command with no rule is refused."""
        for commands in (adapters.SHELL_COMMANDS, adapters.FIX_COMMANDS):
            allowed = adapters.payload("claude-code", commands=commands)["allowed_tools"]
            self.assertIn("Bash(blood:*)", allowed)

    def test_each_brief_of_a_blood_file_names_the_script(self) -> None:
        language = lang.named("blood")
        for text in (briefs.REVIEW_ARM["shell"], briefs.VERIFY):
            self.assertIn(f"python3 {briefs.BLOOD_RUN} FILE ", language.brief(text))
        language.brief(briefs.VERIFY).format(repo="r", head="h", imp=".")

    def test_the_build_of_a_worker_goes_away(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            runner, folder = direct.DirectRunner(Path(tmp) / "graphs"), Path(tmp) / "run"
            (folder / WORKER_TRY / "project").mkdir(parents=True)
            with mock.patch.object(runner, "_run", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
                runner.run({}, folder)
            self.assertEqual(list(folder.iterdir()), [])


class Commits(Folder):
    def setUp(self) -> None:
        super().setUp()
        self.put("src/a.blood", "namespace a\n")
        self.put("big/B.BLOOD", "namespace b\n")
        self.links = hasattr(os, "symlink") and sys.platform != "win32"
        if self.links:
            (self.top / "one.blood").symlink_to("src/two.blood")
            (self.top / "src" / "two.blood").symlink_to("a.blood")
            (self.top / "way").symlink_to("src")
            (self.top / "round").symlink_to("again")
            (self.top / "again").symlink_to("round")
        for args in (["init", "-q", "-b", "main"], ["add", "."],
                     ["-c", "user.name=t", "-c", "user.email=t@localhost", "commit", "-q", "-m", "one"]):
            subprocess.run(["git", "-C", str(self.top), *args], check=True, capture_output=True)

    def test_a_folder_is_not_a_file(self) -> None:
        read = commit_reader(self.top, "HEAD")
        self.assertEqual(read("src/a.blood"), "namespace a\n")
        self.assertIsNone(read("src"))
        self.assertIsNone(read(""))
        if self.links:
            self.assertEqual(read("one.blood"), "namespace a\n")
            self.assertEqual(read("way/a.blood"), "namespace a\n")
            self.assertIsNone(read("round"))

    def test_a_suffix_in_capitals(self) -> None:
        tree = CommitTree(self.top, "HEAD")
        self.assertTrue((tree.path() / "big" / "B.BLOOD").is_file())
        tree.close()

    def test_an_unknown_commit_is_an_error(self) -> None:
        tree = CommitTree(self.top, "nothing")
        for _ in range(2):
            with self.assertRaises(StepError):
                tree.path()
        tree.close()

    def test_a_failed_write_leaves_no_tree(self) -> None:
        tree = CommitTree(self.top, "HEAD")
        with mock.patch("hpflow.common.write_commit", return_value=(1, "full")), self.assertRaises(StepError):
            tree.path()
        self.assertTrue((tree.path() / "src" / "a.blood").is_file())
        tree.close()


class Names(unittest.TestCase):
    def test_a_test_file_in_each_case(self) -> None:
        for path in ("pkg/a_test.PY", "Tests/a.blood", "src/Test/a.ts"):
            self.assertTrue(lang.is_test_path(path), path)
        self.assertFalse(lang.is_test_path("src/contests/a.blood"))


if __name__ == "__main__":
    unittest.main()
