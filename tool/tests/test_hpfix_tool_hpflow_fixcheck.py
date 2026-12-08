"""Regression tests of the related-test search in hpflow.fixcheck."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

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


if __name__ == "__main__":
    unittest.main()
