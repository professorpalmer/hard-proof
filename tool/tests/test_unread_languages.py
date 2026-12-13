"""A changed file in a programming language that hpflow does not read is code with no review: the gate must fail on it.

hpflow 0.9.0 skipped each changed file whose name does not end in `.py`. A range that changed only Rust or TypeScript
gave 0 targets, and `hpf gate` passed with nothing reviewed. hpflow now reads Rust (see test_rust.py), so these tests
use TypeScript and Go. No model call in these tests.
"""
from __future__ import annotations

import io
import json
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import commands, lang  # noqa: E402
from hpflow.cli import main  # noqa: E402


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout


class UnreadLanguageTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo = root / "repo"
        self.out = root / "out"
        self.repo.mkdir()
        git(self.repo, "init", "-q", "-b", "main")
        self.write("pkg/__init__.py", "")
        self.write("pkg/m.py", "def f(x):\n    return x\n")
        self.write("web/app.ts", "export function g(x: number): number {\n  return x;\n}\n")
        self.write("web/app.test.ts", "test('g', () => {});\n")
        self.write("web/old.ts", "export const k = 1;\n")
        self.write("web/data.json", "{}\n")
        self.write("web/README.md", "# web\n")
        self.write("svc/main.go", "package main\n\nfunc h(x int) int {\n\treturn x\n}\n")
        self.write("crate/Cargo.lock", "# lock\n")
        self.commit("base")
        self.base = git(self.repo, "rev-parse", "HEAD").strip()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write(self, rel: str, text: str) -> None:
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")

    def commit(self, message: str) -> None:
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", message)

    def ctx(self) -> commands.Context:
        return commands.Context(self.out, None)

    def audit(self, paths=("pkg", "web", "svc", "crate")) -> dict:
        commands.cmd_init(self.ctx(), str(self.repo), "HEAD", list(paths), sys.executable, None)
        return commands.cmd_targets(self.ctx(), f"{self.base}..HEAD", None, None, 150, None)

    def gate(self, allow_partial: bool = False) -> dict:
        # A review with no runs: the targets of these ranges are not Python, so nothing is left to review.
        (self.out / "review.json").write_text(json.dumps({"runs": [], "findings": []}), encoding="utf-8")
        return commands.cmd_gate(self.ctx(), None, 60, allow_partial)

    def test_a_range_that_changes_only_typescript_and_go_fails_the_gate(self):
        self.write("web/app.ts", "export function g(x: number): number {\n  return x + 1;\n}\n")
        self.write("svc/main.go", "package main\n\nfunc h(x int) int {\n\treturn x + 1\n}\n")
        self.commit("change")
        targets = self.audit()
        self.assertEqual(targets["targets"], [])
        rows = {x["file"]: x for x in targets["skipped"]}
        self.assertEqual(sorted(rows), ["svc/main.go", "web/app.ts"])
        self.assertIn("Go", rows["svc/main.go"]["reason"])
        self.assertIn("TypeScript", rows["web/app.ts"]["reason"])
        self.assertEqual(rows["web/app.ts"]["lines"], [[2, 2]])
        r = self.gate()
        self.assertEqual((r["verdict"], r["coverage"]["not_reviewed"]), ("fail", 2))

    def test_data_docs_lock_files_tests_and_deleted_files_leave_no_row(self):
        self.write("web/data.json", "{\"a\": 1}\n")
        self.write("web/README.md", "# web app\n")
        self.write("crate/Cargo.lock", "# lock 2\n")
        self.write("web/app.test.ts", "test('g', () => { expect(1).toBe(1); });\n")
        self.write("web/types.d.ts", "export type T = number;\n")
        (self.repo / "web/old.ts").unlink()
        self.commit("change")
        targets = self.audit()
        self.assertEqual(targets["skipped"], [])
        self.assertEqual(self.gate()["verdict"], "pass")

    def test_a_file_outside_the_audit_paths_leaves_no_row(self):
        self.write("web/app.ts", "export function g(x: number): number {\n  return x * 2;\n}\n")
        self.commit("change")
        self.assertEqual(self.audit(paths=("pkg",))["skipped"], [])

    def test_a_waiver_of_the_owner_accepts_one_file_and_not_the_others(self):
        self.write("web/app.ts", "export function g(x: number): number {\n  return x + 1;\n}\n")
        self.write("svc/main.go", "package main\n\nfunc h(x int) int {\n\treturn x + 1\n}\n")
        self.commit("change")
        self.audit()
        with redirect_stdout(io.StringIO()) as buf:
            code = main(["waive", "--out", str(self.out), "--skipped", "web/app.ts", "--reason", "UI only", "--by", "owner"])
        self.assertEqual(code, 0, buf.getvalue())
        r = self.gate()
        self.assertEqual((r["verdict"], [x["file"] for x in r["not_reviewed"]]), ("fail", ["svc/main.go"]))
        self.assertEqual([(x["file"], x["waiver"]) for x in r["waived_not_reviewed"]], [("web/app.ts", "UI only")])
        commands.cmd_waive_skipped(self.ctx(), "svc/main.go", "checked by hand", "owner")
        self.assertEqual(self.gate()["verdict"], "pass")

    def test_a_waiver_needs_a_row_and_a_reason(self):
        self.write("web/app.ts", "export function g(x: number): number {\n  return 0;\n}\n")
        self.commit("change")
        self.audit()
        with self.assertRaises(commands.UsageError):
            commands.cmd_waive_skipped(self.ctx(), "web/other.ts", "x", None)
        with self.assertRaises(commands.UsageError):
            commands.cmd_waive_skipped(self.ctx(), "web/app.ts", "  ", None)

    def test_a_python_change_beside_the_typescript_change_is_a_target(self):
        self.write("pkg/m.py", "def f(x):\n    return x + 1\n")
        self.write("web/app.ts", "export function g(x: number): number {\n  return x - 1;\n}\n")
        self.commit("change")
        targets = self.audit()
        self.assertEqual(targets["targets"], ["pkg/m.py:f"])
        self.assertEqual([x["file"] for x in targets["skipped"]], ["web/app.ts"])


class LanguageTableTest(unittest.TestCase):
    def test_source_extensions(self):
        for path in ("a.ts", "a.tsx", "a.js", "a.go", "src/A.java", "x.c", "x.hpp", "run.sh"):
            self.assertIsNotNone(lang.unread_language(path), path)
        for path in ("a.py", "a.rs", "a.md", "a.json", "a.png", "Cargo.lock", "package-lock.json", "a.toml", "a.yaml",
                     "a.d.ts", "a.svg", "a.txt", "a.css"):
            self.assertIsNone(lang.unread_language(path), path)

    def test_test_paths(self):
        for path in ("web/a.test.ts", "web/a.spec.tsx", "go/a_test.go", "web/__tests__/a.ts", "crate/tests/it.rs",
                     "crate/benches/b.rs", "tests/test_a.py", "pkg/test_a.py", "conftest.py"):
            self.assertTrue(lang.is_test_path(path), path)
        for path in ("web/a.ts", "crate/src/lib.rs", "pkg/m.py", "web/latest.ts", "src/contest.rs"):
            self.assertFalse(lang.is_test_path(path), path)


class SpecTest(unittest.TestCase):
    def test_split_spec(self):
        self.assertEqual(commands.split_spec("pkg/m.py:Cls.f"), ("pkg/m.py", "Cls.f"))
        self.assertEqual(commands.split_spec("src/a.rs:Shell::act"), ("src/a.rs", "Shell::act"))
        self.assertEqual(commands.split_spec("src/a.rs:<Foo as fmt::Display>::fmt"),
                         ("src/a.rs", "<Foo as fmt::Display>::fmt"))
        self.assertEqual(commands.split_spec("a:b.py:f"), ("a:b.py", "f"))
        self.assertIsNone(commands.split_spec("pkg/m.py"))
        self.assertIsNone(commands.split_spec("pkg/m.py:"))


if __name__ == "__main__":
    unittest.main()
