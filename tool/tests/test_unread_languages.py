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
from hpflow.common import shell_quote  # noqa: E402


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
        # The repository has no `typescript` package, so hpflow cannot read the TypeScript file on this machine.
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

    def test_a_script_in_the_docs_folder_leaves_no_row(self):
        # Each Marionette release changes the version in `docs/assets/site.js`. `init` adds `docs` as an extra path
        # (context of the audit, not code under audit), so a release gate must not fail on that file.
        self.write("docs/assets/site.js", "const v = '1';\n")
        self.commit("site")
        self.base = git(self.repo, "rev-parse", "HEAD").strip()
        self.write("docs/assets/site.js", "const v = '2';\n")
        self.commit("change")
        commands.cmd_init(self.ctx(), str(self.repo), "HEAD", None, sys.executable, None)
        self.assertIn("docs", commands.review_paths(json.loads((self.out / "audit.json").read_text())))
        targets = commands.cmd_targets(self.ctx(), f"{self.base}..HEAD", None, None, 150, None)
        self.assertEqual(targets["skipped"], [])
        self.assertEqual(self.gate()["verdict"], "pass")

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
        for path in ("a.go", "src/A.java", "x.c", "x.hpp", "run.sh", "App.vue"):
            self.assertIsNotNone(lang.unread_language(path), path)
        for path in ("a.ts", "a.tsx", "a.mts", "a.js", "a.jsx", "a.mjs", "a.cjs"):
            self.assertEqual(lang.language_of(path), "typescript", path)
        for path in ("a.py", "a.rs", "a.ts", "a.js", "a.md", "a.json", "a.png", "Cargo.lock", "package-lock.json", "a.toml", "a.yaml",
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


class OtherAuditFindingsTest(unittest.TestCase):
    """Bugs that the self-audit of this change confirmed outside the Rust reader."""

    def test_an_upper_case_suffix_is_its_language(self):
        self.assertEqual(lang.language_of("src/App.PY"), "python")
        self.assertEqual(lang.language_of("src/lib.RS"), "rust")
        self.assertIsNone(lang.unread_language("src/lib.RS"))
        self.assertEqual(lang.language_of("a.TS"), "typescript")
        self.assertIsNone(lang.unread_language("a.TS"))

    def test_a_later_verifier_that_left_a_claim_out_makes_it_mixed(self):
        from hpflow.common import write_json
        from hpflow.runner import Runner

        class Verifiers(Runner):
            n = 0

            def run(self, graph, folder):
                self.n += 1
                # The first verifier says `real` for claim 1 and `intended` for claim 2. The second leaves 2 out.
                v = [{"k": 1, "verdict": "real"}] + ([{"k": 2, "verdict": "intended"}] if self.n == 1 else [])
                (folder / "verdicts.json").write_text(json.dumps(v))
                return {"status": "done"}

        with tempfile.TemporaryDirectory() as d:
            out = Path(d).resolve()
            write_json(out / "audit.json", {"commit": "c0", "repo": str(out / "repo"), "python": sys.executable})
            (out / "src").mkdir()
            (out / "r.py").write_text("def run():\n    return '1'\n", encoding="utf-8")
            findings = [{"id": f"100-{n}", "run": "100", "n": n, "target": "t", "file": "a.py", "function": "f",
                         "claim": text, "expected": "2", "result": "'1'", "grade": 1, "repro": str(out / "r.py")}
                        for n, text in enumerate(["claim a", "claim b"], 1)]
            write_json(out / "review.json", {"group": "function", "findings": findings})
            commands.cmd_verify(commands.Context(out, Verifiers()), None)
            v = json.loads((out / "verify.json").read_text())
            self.assertEqual([(c["k"], c["class"]) for c in v["claims"]], [(1, "confirmed"), (2, "mixed")])

    def test_an_extra_path_that_holds_a_crate_is_one_path(self):
        with tempfile.TemporaryDirectory() as d:
            repo = Path(d) / "r"
            (repo / "pkg").mkdir(parents=True)
            (repo / "tests" / "sub").mkdir(parents=True)
            (repo / "pkg" / "__init__.py").write_text("")
            (repo / "tests" / "sub" / "Cargo.toml").write_text("")
            git(repo, "init", "-q")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "i")
            r = commands.cmd_init(commands.Context(Path(d) / "out", None), str(repo), "HEAD", None, sys.executable, None)
            self.assertEqual(r["audit"]["paths"], ["pkg", "tests"])

    def test_the_mutation_check_keeps_a_declared_encoding(self):
        from hpflow import mutation
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            raw = "# -*- coding: latin-1 -*-\ndef f(x):\n    # caf\xe9\n    return x + 1\n".encode("latin-1")
            (tree / "m.py").write_bytes(raw)
            r = mutation.kill_check(tree, "m.py", "f", "true", limit=3)
            self.assertEqual((r.get("error"), r["mutants"]), (None, 3))
            self.assertEqual((tree / "m.py").read_bytes(), raw)


class FixAuditFindingsTest(unittest.TestCase):
    """Bugs that the audit of the fixes of the self-audit confirmed outside the Rust reader."""

    def test_a_boolean_k_names_no_claim(self):
        self.assertEqual(commands.given_verdicts({"verdicts": [{"k": True, "verdict": "real"}]}), {})
        got = commands.given_verdicts({"verdicts": [{"k": 1.0, "verdict": "real"}, {"k": 2.5, "verdict": "real"}]})
        self.assertEqual(got, {1: {"k": 1.0, "verdict": "real"}})

    def test_a_mutant_keeps_lone_cr_and_mixed_line_ends(self):
        from hpflow import mutation
        self.assertEqual(mutation.in_the_form_of(b"a = 1\rb = 2\r", "a = 2\nb = 2\n"), b"a = 2\rb = 2\r")
        self.assertEqual(mutation.in_the_form_of(b"a = 1\r\nb = 2\nc\r", "a = 2\nb = 2\nc\n"),
                         b"a = 2\r\nb = 2\nc\r")
        raw = b"def f(a):\r\n    return (a +\r\n        1)\r\n\r\nx = 1\nprint(x)\n"
        mutant = mutation.mutant_files(mutation.source_text(raw), "f", 5, 1)[0][0]["source"]
        self.assertTrue(mutation.in_the_form_of(raw, mutant).endswith(b"\r\n\r\nx = 1\nprint(x)\n"))
        rust_mutant = "fn f() {\r\n    1\r\n}\r\n"
        self.assertEqual(mutation.in_the_form_of(b"fn f() {\r\n    0\r\n}\r\n", rust_mutant), rust_mutant.encode())
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            (tree / "m.py").write_bytes(b"def f(a):\r    return a + 1\r")
            (tree / "chk.py").write_text(
                "import sys\nd = open('m.py', 'rb').read()\nsys.exit(0 if b'\\r' in d and b'\\n' not in d else 1)\n")
            r = mutation.kill_check(tree, "m.py", "f", shell_quote(sys.executable) + " chk.py", limit=10, seed=1, timeout=30)
            self.assertEqual((r["mutants"], r["killed"], r["survived"]), (4, 0, 4))

    def test_a_mutant_keeps_the_mark_and_the_line_ends(self):
        from hpflow import mutation
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            (tree / "m.py").write_bytes(b"\xef\xbb\xbfX = 1\r\ndef f(x):\r\n    return x + 1\r\n")
            # A test that reads the bytes of the file: it passes only while the mark and the CRLF line ends stay.
            (tree / "chk.py").write_text("import sys\nd = open('m.py', 'rb').read()\n"
                                         "sys.exit(0 if d.startswith(b'\\xef\\xbb\\xbf') and b'X = 1\\r\\n' in d else 1)\n")
            cmd = shell_quote(sys.executable) + " chk.py"
            r = mutation.kill_check(tree, "m.py", "f", cmd, limit=10, seed=1, timeout=30)
            self.assertEqual((r["killed"], r["survived"]), (0, 4))


if __name__ == "__main__":
    unittest.main()
