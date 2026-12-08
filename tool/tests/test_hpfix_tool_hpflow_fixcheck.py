"""Regression tests of the related-test search in hpflow.fixcheck."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Optional

TOOL = Path(__file__).resolve().parent.parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))

from hpflow import fixcheck  # noqa: E402

OK_TEST = ("import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n"
           "    def test_add(self):\n        self.assertEqual(add(1, 2), 3)\n")


def make_tree(tmp: Path, other_test: str) -> tuple:
    tree, info = tmp / "tree", tmp / "info"
    (tree / "pkg").mkdir(parents=True)
    (tree / "tests").mkdir()
    info.mkdir()
    (tree / "pkg" / "__init__.py").write_text("")
    (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a + b\n")
    (tree / "pkg" / "module.py").write_text("def add(a, b):\n    return a + b\n")
    (tree / "tests" / "test_new.py").write_text(OK_TEST)
    (tree / "tests" / "test_other.py").write_text(other_test)
    (info / "spec.json").write_text(json.dumps({"file": "pkg/mod.py", "test_file": "tests/test_new.py",
                                                "python": sys.executable,
                                                "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
    return info, tree


class RelatedTestSearch(unittest.TestCase):
    def test_a_dotted_import_at_line_end_is_related(self):
        bad = ("import unittest\nimport pkg.mod\n\n\nclass T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(pkg.mod.add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), bad)
            result = fixcheck.check(info, tree)
        self.assertEqual(result["verdict"], "reject")
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_a_dotted_import_of_another_module_is_not_related(self):
        # The stem `mod` is a prefix of `module`. That test does not name the changed module.
        bad = ("import unittest\nimport pkg.module\n\n\nclass T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(pkg.module.add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), bad)
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "accept")

    def test_a_name_list_import_is_related(self):
        bad = ("import unittest\nfrom pkg import __name__ as pkg_name, mod\n\n\nclass T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(mod.add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), bad)
            result = fixcheck.check(info, tree)
        self.assertEqual(result["verdict"], "reject")
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_a_parenthesized_name_list_import_is_related(self):
        bad = ("import unittest\nfrom pkg import (\n    module,\n    mod,\n)\n\n\nclass T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(mod.add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), bad)
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "reject")

    def test_a_name_list_import_of_another_module_is_not_related(self):
        # The stem `mod` is a prefix of `module`. That test does not name the changed module.
        bad = ("import unittest\nfrom pkg import (\n    __name__ as pkg_name,\n    module,\n)\n\n\n"
               "class T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(module.add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), bad)
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "accept")

    def test_a_related_test_named_with_test_suffix_is_run(self):
        bad = ("import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), OK_TEST)
            (tree / "tests" / "mod_test.py").write_text(bad)
            result = fixcheck.check(info, tree)
        self.assertEqual(result["verdict"], "reject")
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_an_unrelated_test_named_with_test_suffix_is_not_run(self):
        bad = ("import unittest\nfrom pkg.module import add\n\n\nclass T(unittest.TestCase):\n"
               "    def test_add(self):\n        self.assertEqual(add(1, 2), 4)\n")
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = make_tree(Path(tmp), OK_TEST)
            (tree / "tests" / "other_test.py").write_text(bad)
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "accept")


HEAD = "import unittest\n"
CASE = "\n\nclass T(unittest.TestCase):\n    def test_x(self):\n        self.assertEqual(1, %d)\n"
# Python accepts a UTF-8 byte order mark at the start of a source file.
BOM = chr(0xFEFF)


def flat_tree(tmp: Path, file: str, tests: dict, src: str = "") -> tuple:
    tree, info = tmp / "tree", tmp / "info"
    (tree / "tests").mkdir(parents=True)
    info.mkdir()
    for name in (file, "module.py"):
        (tree / name).write_text("")
    (tree / "tests" / "test_new.py").write_text(HEAD + CASE % 1)
    for name, text in tests.items():
        (tree / "tests" / name).write_bytes(text.encode("utf-8"))
    (info / "spec.json").write_text(json.dumps({"file": file, "test_file": "tests/test_new.py",
                                                "python": sys.executable,
                                                "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
    return info, tree


class StemInTestName(unittest.TestCase):
    def test_a_test_whose_name_only_contains_the_stem_is_not_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = flat_tree(Path(tmp), "mod.py", {"test_module.py": HEAD + "import module\n" + CASE % 2})
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "accept")

    def test_a_private_module_still_matches_its_test_name(self):
        # `_utils` was a part of `test_utils` before the fix too.
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = flat_tree(Path(tmp), "_utils.py", {"test_utils.py": HEAD + CASE % 2})
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "reject")


class ByteOrderMark(unittest.TestCase):
    def test_a_failing_test_with_a_byte_order_mark_that_imports_the_module_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = flat_tree(Path(tmp), "mod.py", {"test_other.py": BOM + HEAD + "import mod\n" + CASE % 2})
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "reject")

    def test_a_test_with_a_byte_order_mark_that_imports_another_module_is_not_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            info, tree = flat_tree(Path(tmp), "mod.py", {"test_other.py": BOM + HEAD + "import module\n" + CASE % 2})
            self.assertEqual(fixcheck.check(info, tree)["verdict"], "accept")


class SnapshotPath(unittest.TestCase):
    def check_path(self, body: str, with_src: bool = True) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            src, tree, info = base / "src", base / "tree", base / "info"
            for d in (src, tree, info, tree / "tests"):
                d.mkdir()
            (src / "mod.py").write_text("def where():\n    return __file__\n")
            (tree / "mod.py").write_text(body)
            (tree / "tests" / "test_new.py").write_text(HEAD + CASE % 1)
            (info / "repro.py").write_text("def run():\n    import mod\n    return repr(mod.where())\n")
            # `result_now` was recorded in the snapshot `src`, and `fix` writes that folder into spec.json.
            bugs = [{"id": "b1", "repros": [{"file": "repro.py", "result_now": repr(str(src / "mod.py"))}]}]
            (info / "spec.json").write_text(json.dumps({"file": "mod.py", "test_file": "tests/test_new.py",
                                                        "python": sys.executable, "bugs": bugs,
                                                        "test_cmd": "{python} -m unittest {tests}"}
                                                       | ({"src": str(src)} if with_src else {})))
            return fixcheck.check(info, tree)

    def test_an_unchanged_path_result_rejects_the_fix(self):
        result = self.check_path("def where():\n    return __file__\n")
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_a_path_result_with_no_snapshot_path_rejects_the_fix(self):
        # A spec.json with no `src` gives no way to compare a worktree path with the old result.
        result = self.check_path("def where():\n    return __file__\n", with_src=False)
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("no snapshot path", "\n".join(result["problems"]))

    def test_a_changed_path_result_accepts_the_fix(self):
        result = self.check_path("import os\n\n\ndef where():\n    return os.path.dirname(__file__)\n")
        self.assertEqual(result["verdict"], "accept", result)


PASSING = "import unittest\n\n\nclass T(unittest.TestCase):\n    def test_x(self):\n        pass\n"


class HomeOfTheRepros(unittest.TestCase):
    """The repros run with the home of the audit, the home that `result_now` was recorded with."""

    def check_home(self, body: str) -> dict:
        from hpflow.common import run_snippet
        with tempfile.TemporaryDirectory() as tmp:
            # The layout of an audit folder: <audit>/src, <audit>/home and <audit>/fixinfo/<slug>.
            audit = Path(tmp).resolve()
            src, tree, info = audit / "src", audit / "fix" / "mod", audit / "fixinfo" / "mod"
            for d in (src, tree / "tests", info):
                d.mkdir(parents=True)
            (tree / "tests" / "test_new.py").write_text(PASSING)
            (src / "mod.py").write_text("import os\n\n\ndef where():\n    return os.path.expanduser('~/cfg')\n")
            (tree / "mod.py").write_text(body)
            repro = info / "repro.py"
            repro.write_text("def run():\n    import mod\n    return repr(mod.where())\n")
            before = run_snippet(src, repro, audit / "home", sys.executable)["result"]
            bugs = [{"id": "b1", "repros": [{"file": "repro.py", "result_now": before}]}]
            (info / "spec.json").write_text(json.dumps({"file": "mod.py", "test_file": "tests/test_new.py",
                                                        "python": sys.executable, "bugs": bugs, "src": str(src),
                                                        "test_cmd": "{python} -m unittest {tests}"}))
            return fixcheck.check(info, tree)

    def test_an_unchanged_home_result_rejects_the_fix(self):
        result = self.check_home("import os\n\n\ndef where():\n    return os.path.expanduser('~/cfg')\n")
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_a_changed_home_result_accepts_the_fix(self):
        result = self.check_home("import os\n\n\ndef where():\n    return os.path.expanduser('~/other')\n")
        self.assertEqual(result["verdict"], "accept", result)


class TestsOfAPackage(unittest.TestCase):
    """A package can keep its tests in its own folder, such as pkg/tests."""

    def check_pkg(self, package_test: str) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            for d in (tree / "tests", tree / "pkg" / "tests", info):
                d.mkdir(parents=True)
            (tree / "tests" / "test_new.py").write_text(PASSING)
            (tree / "pkg" / "__init__.py").write_text("")
            (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a - b\n")
            (tree / "pkg" / "tests" / "__init__.py").write_text("")
            (tree / "pkg" / "tests" / "test_mod.py").write_text(package_test)
            (info / "spec.json").write_text(json.dumps({"file": "pkg/mod.py", "test_file": "tests/test_new.py",
                                                        "tests_dir": "tests", "python": sys.executable,
                                                        "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
            return fixcheck.check(info, tree)

    def test_a_failing_test_in_the_package_rejects_the_fix(self):
        result = self.check_pkg("import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n"
                                "    def test_add(self):\n        self.assertEqual(add(1, 2), 3)\n")
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_test_files_of_one_name_in_two_folders_run_in_separate_commands(self):
        # pytest stops with "import file mismatch" when one command gets tests/test_mod.py and pkg/tests/test_mod.py
        # and the folders have no __init__.py. This runner fails the same way.
        runner = ("import sys, unittest\nfrom pathlib import Path\n"
                  "names = [Path(a).name for a in sys.argv[1:]]\n"
                  "if len(names) != len(set(names)):\n    sys.exit(2)\n"
                  "prog = unittest.main(module=None, argv=['run'] + sys.argv[1:], exit=False)\n"
                  "sys.exit(0 if prog.result.wasSuccessful() else 1)\n")
        good = ("import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n"
                "    def test_add(self):\n        self.assertEqual(add(1, 2), 3)\n")
        with tempfile.TemporaryDirectory() as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            for d in (tree / "tests", tree / "pkg" / "tests", info):
                d.mkdir(parents=True)
            (tree / "run_tests.py").write_text(runner)
            (tree / "tests" / "test_new.py").write_text(PASSING)
            (tree / "pkg" / "__init__.py").write_text("")
            (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a + b\n")
            (tree / "pkg" / "tests" / "test_mod.py").write_text(good)
            (tree / "tests" / "test_mod.py").write_text(good)
            (info / "spec.json").write_text(json.dumps({"file": "pkg/mod.py", "test_file": "tests/test_new.py",
                                                        "tests_dir": "tests", "python": sys.executable,
                                                        "test_cmd": "{python} run_tests.py {tests}", "bugs": []}))
            result = fixcheck.check(info, tree)
        self.assertEqual(result["verdict"], "accept", result)

    def test_the_root_tests_folder_is_not_searched_for_another_tests_dir(self):
        # The tests of the audit are in lib/tests. A root test of another module of the same name is not related.
        bad = ("import unittest\n\n\nclass T(unittest.TestCase):\n"
               "    def test_x(self):\n        self.fail('not related')\n")
        with tempfile.TemporaryDirectory() as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            for d in (tree / "tests", tree / "lib" / "tests", info):
                d.mkdir(parents=True)
            (tree / "lib" / "mod.py").write_text("X = 1\n")
            (tree / "lib" / "tests" / "test_new.py").write_text(PASSING)
            (tree / "tests" / "test_mod.py").write_text(bad)
            (info / "spec.json").write_text(json.dumps({"file": "lib/mod.py", "test_file": "lib/tests/test_new.py",
                                                        "tests_dir": "lib/tests", "python": sys.executable,
                                                        "test_cmd": "{python} -m unittest {tests}", "bugs": []}))
            result = fixcheck.check(info, tree)
        self.assertEqual(result["verdict"], "accept", result)

    def test_a_passing_test_in_the_package_accepts_the_fix(self):
        result = self.check_pkg("import unittest\nfrom pkg.mod import add\n\n\nclass T(unittest.TestCase):\n"
                                "    def test_add(self):\n        self.assertEqual(add(1, 2), -1)\n")
        self.assertEqual(result["verdict"], "accept", result)


# A test runner that exits with code 5 when no test ran, as pytest does (and unittest on Python 3.12+).
RUNNER = ("import sys, unittest\n"
          "prog = unittest.main(module=None, argv=['run'] + sys.argv[1:], exit=False)\n"
          "sys.exit(5 if prog.result.testsRun == 0 else 0 if prog.result.wasSuccessful() else 1)\n")


class NoTestRan(unittest.TestCase):
    """Exit code 5 (no test ran) is no failure for a related file, but it is for the new test file."""

    def check_no_test(self, new_test: str, helper: str) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            for d in (tree / "tests", info):
                d.mkdir(parents=True)
            (tree / "run_tests.py").write_text(RUNNER)
            (tree / "mod.py").write_text("X = 1\n")
            (tree / "tests" / "test_new.py").write_text(new_test)
            (tree / "tests" / "test_mod_helpers.py").write_text(helper)
            (info / "spec.json").write_text(json.dumps({"file": "mod.py", "test_file": "tests/test_new.py",
                                                        "python": sys.executable, "bugs": [],
                                                        "test_cmd": "{python} run_tests.py {tests}"}))
            return fixcheck.check(info, tree)

    def test_a_related_file_with_no_test_accepts_the_fix(self):
        result = self.check_no_test(PASSING, "import mod\n\n\ndef make():\n    return mod.X\n")
        self.assertEqual(result["verdict"], "accept", result)

    def test_a_related_failing_test_still_rejects_the_fix(self):
        bad = ("import unittest\nimport mod\n\n\nclass T(unittest.TestCase):\n"
               "    def test_x(self):\n        self.assertEqual(mod.X, 2)\n")
        result = self.check_no_test(PASSING, bad)
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_a_new_test_file_with_no_test_still_rejects_the_fix(self):
        result = self.check_no_test("X = 1\n", "import mod\n\n\ndef make():\n    return mod.X\n")
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("the new test file fails", "\n".join(result["problems"]))


DATA_CODE = ("import os\n\n\ndef has_data():\n"
             "    return os.path.exists(os.path.join(os.path.dirname(__file__), '..', 'data.txt'))\n")


class ReprosOnTheAuditPaths(unittest.TestCase):
    """The repros run on the audit paths of the worktree, as the snapshot holds only those paths."""

    def check_paths(self, body: str, scope: list, extra: dict) -> dict:
        from hpflow.common import run_snippet
        with tempfile.TemporaryDirectory() as tmp:
            audit = Path(tmp).resolve()
            src, tree, info = audit / "src", audit / "fix" / "mod", audit / "fixinfo" / "mod"
            for d in (src / "pkg", tree / "pkg", tree / "tests", info):
                d.mkdir(parents=True)
            (src / "pkg" / "mod.py").write_text(DATA_CODE)
            (tree / "pkg" / "mod.py").write_text(body)
            # A file of the commit outside the audit path `pkg`.
            (tree / "data.txt").write_text("x\n")
            if scope:
                # The check of the scope reads the status of the worktree, so the commit holds the files above.
                for args in (["init", "-q"], ["add", "-A"], ["-c", "user.name=t", "-c", "user.email=t@localhost",
                                                           "commit", "-q", "-m", "c"]):
                    subprocess.run(["git", *args], cwd=tree, check=True, capture_output=True)
            for name, text in extra.items():
                (tree / name).write_text(text)
            (tree / "tests" / "test_new.py").write_text(PASSING)
            (info / "repro.py").write_text("def run():\n    from pkg import mod\n    return repr(mod.has_data())\n")
            before = run_snippet(src, info / "repro.py", audit / "home", sys.executable)["result"]
            bugs = [{"id": "b1", "repros": [{"file": "repro.py", "result_now": before}]}]
            spec = {"file": "pkg/mod.py", "test_file": "tests/test_new.py", "python": sys.executable, "bugs": bugs,
                    "test_cmd": "{python} -m unittest {tests}", "src": str(src)}
            if scope:
                spec["scope"] = scope
            (info / "spec.json").write_text(json.dumps(spec))
            return fixcheck.check(info, tree)

    def test_unchanged_code_that_reads_a_file_outside_the_audit_paths_rejects_the_fix(self):
        result = self.check_paths(DATA_CODE, [], {})
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_with_a_scope_a_file_outside_the_audit_paths_is_not_seen(self):
        # `tests/**` is in the scope of each fix, but the snapshot does not hold it, so it is no audit path.
        result = self.check_paths(DATA_CODE, ["pkg/**", "tests/**"], {})
        self.assertEqual(result["verdict"], "reject", result)

    def test_a_real_fix_still_accepts(self):
        result = self.check_paths("def has_data():\n    return True\n", [], {})
        self.assertEqual(result["verdict"], "accept", result)

    def test_a_new_file_of_the_worktree_in_an_audit_path_is_seen(self):
        body = ("import os\n\n\ndef has_data():\n"
                "    return os.path.exists(os.path.join(os.path.dirname(__file__), 'data.txt'))\n")
        result = self.check_paths(body, ["pkg/**", "tests/**"], {"pkg/data.txt": "x\n"})
        self.assertEqual(result["verdict"], "accept", result)


class TestsBesideTheModule(unittest.TestCase):
    """A repository can keep the test of a module beside it (pkg/test_mod.py)."""

    def check_beside(self, name: str, test: str) -> dict:
        with tempfile.TemporaryDirectory() as tmp:
            tree, info = Path(tmp) / "tree", Path(tmp) / "info"
            for d in (tree / "tests", (tree / "pkg" / name).parent, info):
                d.mkdir(parents=True, exist_ok=True)
            (tree / "tests" / "test_new.py").write_text(PASSING)
            (tree / "pkg" / "__init__.py").write_text("")
            (tree / "pkg" / "mod.py").write_text("def add(a, b):\n    return a - b\n")
            (tree / "pkg" / "other.py").write_text("def add(a, b):\n    return a - b\n")
            (tree / "pkg" / name).write_text(test)
            (info / "spec.json").write_text(json.dumps({"file": "pkg/mod.py", "test_file": "tests/test_new.py",
                                                        "python": sys.executable, "bugs": [],
                                                        "test_cmd": "{python} -m unittest {tests}"}))
            return fixcheck.check(info, tree)

    def failing(self, module: str) -> str:
        return (f"import unittest\nfrom pkg.{module} import add\n\n\nclass T(unittest.TestCase):\n"
                "    def test_add(self):\n        self.assertEqual(add(1, 2), 3)\n")

    def test_a_failing_test_beside_the_module_rejects_the_fix(self):
        result = self.check_beside("test_mod.py", self.failing("mod"))
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_a_failing_test_with_test_suffix_beside_the_module_rejects_the_fix(self):
        result = self.check_beside("mod_test.py", self.failing("mod"))
        self.assertEqual(result["verdict"], "reject", result)

    def test_a_failing_test_of_another_module_beside_it_is_not_run(self):
        result = self.check_beside("test_other.py", self.failing("other"))
        self.assertEqual(result["verdict"], "accept", result)


# As pytest without __init__.py: two test files of one name in one command stop the run.
ONE_NAME_RUNNER = ("import sys, unittest\nfrom pathlib import Path\n"
                   "names = [Path(a).name for a in sys.argv[1:]]\n"
                   "if len(names) != len(set(names)):\n    print('import file mismatch')\n    sys.exit(2)\n"
                   "sys.path.insert(0, '.')\n"
                   "prog = unittest.main(module=None, argv=['run'] + sys.argv[1:], exit=False)\n"
                   "sys.exit(0 if prog.result.wasSuccessful() else 1)\n")
GOOD_MOD_TEST = ("import unittest\nimport mod\n\n\nclass T(unittest.TestCase):\n"
                 "    def test_x(self):\n        self.assertEqual(mod.X, 1)\n")
BAD_MOD_TEST = ("import unittest\nimport mod\n\n\nclass T(unittest.TestCase):\n"
                "    def test_x(self):\n        self.assertEqual(mod.X, 2)\n")


def flat_check(files: dict) -> dict:
    """The check of a fix of the root module mod.py, with the related tests in `files`."""
    with tempfile.TemporaryDirectory() as tmp:
        tree, info = Path(tmp) / "tree", Path(tmp) / "info"
        info.mkdir()
        files = dict(files, **{"mod.py": "X = 1\n", "tests/test_new.py": PASSING, "run_tests.py": ONE_NAME_RUNNER})
        for name, text in files.items():
            (tree / name).parent.mkdir(parents=True, exist_ok=True)
            (tree / name).write_text(text)
        (info / "spec.json").write_text(json.dumps({"file": "mod.py", "test_file": "tests/test_new.py",
                                                    "python": sys.executable, "bugs": [],
                                                    "test_cmd": "{python} run_tests.py {tests}"}))
        return fixcheck.check(info, tree)


class SubfoldersOfOneTestsFolder(unittest.TestCase):
    """Test files of one name in two subfolders of one tests folder run in separate commands."""

    def test_two_test_files_of_one_name_in_two_subfolders_accept_a_good_fix(self):
        result = flat_check({"tests/unit/test_mod.py": GOOD_MOD_TEST, "tests/integration/test_mod.py": GOOD_MOD_TEST})
        self.assertEqual(result["verdict"], "accept", result)

    def test_a_failing_test_in_one_subfolder_still_rejects_the_fix(self):
        result = flat_check({"tests/unit/test_mod.py": GOOD_MOD_TEST, "tests/integration/test_mod.py": BAD_MOD_TEST})
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))
        self.assertNotIn("import file mismatch", "\n".join(result["problems"]))


class ARootTestFolder(unittest.TestCase):
    """A repository can keep its tests in a root `test` folder."""

    def test_a_failing_test_in_a_root_test_folder_rejects_the_fix(self):
        result = flat_check({"test/test_mod.py": BAD_MOD_TEST})
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("tests of the repository fail", "\n".join(result["problems"]))

    def test_a_failing_test_in_a_root_testing_folder_rejects_the_fix(self):
        result = flat_check({"testing/test_api.py": BAD_MOD_TEST})
        self.assertEqual(result["verdict"], "reject", result)

    def test_a_failing_test_of_another_module_in_a_root_test_folder_is_not_run(self):
        bad = BAD_MOD_TEST.replace("import mod", "import other as mod")
        result = flat_check({"test/test_other.py": bad, "other.py": "X = 1\n"})
        self.assertEqual(result["verdict"], "accept", result)


class AnAuditPathBelowTests(unittest.TestCase):
    """With an audit path below tests (tests/data), the repros see only that part of tests."""

    SCOPE = ["mod.py", "tests/data/**", "tests/**"]

    def check_data(self, extra: dict, paths: Optional[list] = None, tests_audited: bool = False) -> dict:
        """The check of unchanged code plus the files `extra`. A spec.json of an older hpflow has no `paths`."""
        tests_audited = tests_audited or "tests" in (paths or [])
        from hpflow.common import run_snippet
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            src, tree, info = root / "audit" / "src", root / "tree", root / "info"
            info.mkdir()
            files = {"mod.py": "X = 1\n", "tests/data/a.txt": "a\n", "tests/other.txt": "other\n"}
            for name, text in files.items():
                for base in (src, tree):
                    # tests/other.txt is in the snapshot only when the whole tests folder is an audit path.
                    if base == tree or name != "tests/other.txt" or tests_audited:
                        (base / name).parent.mkdir(parents=True, exist_ok=True)
                        (base / name).write_text(text)
            (tree / "tests" / "test_new.py").write_text(PASSING)
            for args in (["init", "-q"], ["add", "-A"],
                         ["-c", "user.name=t", "-c", "user.email=t@localhost", "commit", "-q", "-m", "c"]):
                subprocess.run(["git", *args], cwd=tree, check=True, capture_output=True)
            for name, text in extra.items():
                (tree / name).write_text(text)
            (info / "r.py").write_text("import os\n\n\ndef run():\n    return repr((sorted(os.listdir('tests/data')), "
                                       "os.path.exists('tests/other.txt')))\n")
            before = run_snippet(src, info / "r.py", root / "audit" / "home", sys.executable)["result"]
            spec = {"file": "mod.py", "test_file": "tests/test_new.py", "python": sys.executable,
                    "bugs": [{"id": "b1", "repros": [{"file": "r.py", "result_now": before}]}],
                    "test_cmd": "{python} -m unittest {tests}", "src": str(src), "scope": self.SCOPE}
            if paths is not None:
                spec["paths"] = paths
            (info / "spec.json").write_text(json.dumps(spec))
            return fixcheck.check(info, tree)

    def test_a_file_of_the_commit_in_tests_outside_the_audit_path_is_not_seen(self):
        result = self.check_data({})
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_with_the_audit_paths_in_the_spec_a_file_outside_them_is_not_seen(self):
        result = self.check_data({}, ["mod.py", "tests/data"])
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_an_audited_tests_folder_with_an_audit_path_below_it_is_seen_whole(self):
        result = self.check_data({}, ["mod.py", "tests", "tests/data"])
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_an_older_spec_with_an_audited_tests_folder_sees_it_whole(self):
        # `--paths mod.py tests tests/data` gives the same scope as `--paths mod.py tests/data`, but its snapshot
        # holds all of tests.
        result = self.check_data({}, None, tests_audited=True)
        self.assertEqual(result["verdict"], "reject", result)
        self.assertIn("still gives the old result", "\n".join(result["problems"]))

    def test_a_new_file_in_the_audit_path_below_tests_is_seen(self):
        result = self.check_data({"tests/data/b.txt": "b\n"}, ["mod.py", "tests/data"])
        self.assertEqual(result["verdict"], "accept", result)


if __name__ == "__main__":
    unittest.main()
