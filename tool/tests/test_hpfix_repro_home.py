"""A changed file in which no repro can run is code with no review: the gate must fail on it.

hpflow 0.11.0 made a target of each function of a Rust file also when no crate held the file. Each repro of such a
target fails before run(), so no claim can reach grade 1, and the gate counted the function as reviewed. (A
TypeScript file in no package now runs with the vitest of hpflow: see test_scratch_runner.py.) No model call.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import commands, rust  # noqa: E402

DEPS = os.environ.get("HPFLOW_TEST_NODE_MODULES")
HAVE_TS = bool(DEPS and shutil.which("node") and (Path(DEPS) / "typescript" / "package.json").is_file())


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout


class ReproHomeTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo = root / "repo"
        self.out = root / "out"
        self.repo.mkdir()
        git(self.repo, "init", "-q", "-b", "main")
        self.write("pkg/__init__.py", "")
        self.write("pkg/m.py", "def f(x):\n    return x\n")
        self.write("loose/a.rs", "fn a(x: i32) -> i32 {\n    x\n}\n")
        self.write("crate/Cargo.toml", '[package]\nname = "c"\nversion = "0.1.0"\n')
        self.write("crate/src/lib.rs", "pub fn b(x: i32) -> i32 {\n    x\n}\n")
        self.write("tool/helper.cjs", "function h(x) {\n  return x;\n}\n")
        self.write("web/package.json", "{}\n")
        self.write("web/app.ts", "export function g(x: number): number {\n  return x;\n}\n")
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

    def init(self, paths) -> None:
        commands.cmd_init(self.ctx(), str(self.repo), "HEAD", list(paths), sys.executable, None)

    def gate(self) -> dict:
        (self.out / "review.json").write_text(json.dumps({"runs": [], "findings": []}), encoding="utf-8")
        return commands.cmd_gate(self.ctx(), None, 60, False)

    def test_a_rust_file_in_no_crate_is_not_reviewed(self):
        self.write("loose/a.rs", "fn a(x: i32) -> i32 {\n    x + 1\n}\n")
        self.write("crate/src/lib.rs", "pub fn b(x: i32) -> i32 {\n    x + 1\n}\n")
        self.commit("change")
        self.init(["loose", "crate"])
        got = commands.cmd_targets(self.ctx(), f"{self.base}..HEAD", None, None, 150, None)
        self.assertEqual(got["targets"], ["crate/src/lib.rs:b"])
        self.assertEqual([(x["file"], x["reason"]) for x in got["skipped"]],
                         [("loose/a.rs", "no repro can run for this file: no crate (Cargo.toml with [package]) "
                                         "holds loose/a.rs")])
        gate = self.gate()
        self.assertEqual(gate["verdict"], "fail")
        self.assertEqual([x["file"] for x in gate["not_reviewed"]], ["loose/a.rs"])

    def test_the_owner_can_waive_the_row(self):
        self.write("loose/a.rs", "fn a(x: i32) -> i32 {\n    x + 1\n}\n")
        self.commit("change")
        self.init(["loose"])
        commands.cmd_targets(self.ctx(), f"{self.base}..HEAD", None, None, 150, None)
        commands.cmd_waive_skipped(self.ctx(), "loose/a.rs", "tested through its callers", "owner")
        gate = self.gate()
        self.assertEqual((gate["verdict"], len(gate["waived_not_reviewed"])), ("pass", 1))

    def test_a_named_function_in_no_crate_is_refused(self):
        self.init(["loose"])
        with self.assertRaises(commands.UsageError) as e:
            commands.cmd_targets(self.ctx(), None, ["loose/a.rs:a"], None, 150, None)
        self.assertIn("no repro can run for loose/a.rs: no crate", str(e.exception))

    def test_a_deleted_file_in_no_crate_gives_no_row(self):
        (self.repo / "loose" / "a.rs").unlink()
        self.write("loose/README.md", "# loose\n")
        self.commit("delete")
        self.init(["loose", "pkg"])
        got = commands.cmd_targets(self.ctx(), f"{self.base}..HEAD", None, None, 150, None)
        self.assertEqual([x["reason"] for x in got["skipped"]], ["removed"])

    @unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript is not set")
    def test_a_javascript_file_in_no_package_is_a_target(self):
        # The repros of a file in no package run with the vitest of hpflow (see test_scratch_runner.py).
        self.write("tool/helper.cjs", "function h(x) {\n  return x + 1;\n}\n")
        self.write("web/app.ts", "export function g(x: number): number {\n  return x + 1;\n}\n")
        self.commit("change")
        with mock.patch.dict(os.environ, {"HPFLOW_TYPESCRIPT": str(Path(DEPS) / "typescript")}):
            self.init(["tool", "web"])
            got = commands.cmd_targets(self.ctx(), f"{self.base}..HEAD", None, None, 150, None)
        self.assertEqual(sorted(got["targets"]), ["tool/helper.cjs:h", "web/app.ts:g"])
        self.assertEqual(got["skipped"], [])

class PackageNameTest(unittest.TestCase):
    """The answer of `no_crate` rests on `rust.package_name`, which read Cargo.toml line by line (self-audit)."""

    def test_each_form_of_the_package_name(self):
        cases = {
            "package.name = 'demo'\n": "demo",
            '[package]\n"name" = "demo"\n': "demo",
            'package = { version = "1", name = "demo" }\n': "demo",
            '[ "package" ]\nname = "demo" # c\n': "demo",
            '[package]\ndescription = """\nname = "z"\n"""\nname = "real"\n': "real",
            "[package]\nnotes = '''\n[x]\nname = 'q'\n'''\nname = 'real'\n": "real",
            '[package]\nname = "a#b"\n': "a#b",
            '[[bin]]\nname = "b"\n[package]\nname = "p"\n': "p",
            '[package.metadata]\nname = "x"\n': None,
            '[workspace]\nmembers = ["a"]\n': None,
            '\ufeff[package]\nname = "bom"\n': "bom",
            'package = { publish = false, version.workspace = true, name = "demo" }\n': "demo",
            '[package]\nkeywords = [\n  "a",\n]\nmatrix = [\n["x"],\n]\nname = "real"\n': "real",
            '[package]\nname = "a\\U0001F600\\tb"\n': "a\U0001F600\tb",
            '[package]\nname = """demo"""\n': "demo",
            "[package]\nname = '''\ndemo'''\n": "demo",
            '[package]\nname = """\\\n   demo"""\n': "demo",
            'package = {\r\n name = "crlf" }\r\n': "crlf",
        }
        for text, name in cases.items():
            self.assertEqual(rust.package_name(text), name, text)

    @unittest.skipUnless(sys.version_info >= (3, 11), "tomllib is in Python 3.11 and later")
    def test_the_name_is_the_name_that_a_toml_parser_reads(self):
        import random
        import tomllib
        rng = random.Random(7)
        pieces = ['[package]', '[dependencies]', '[[bin]]', '[package.metadata]', '[workspace]', '["package"]',
                  'description = """\nname = "fake"\n"""', "notes = '''\n[package]\nname = 'fake2'\n'''",
                  'version = "1" # name = "c"', 'x = "#"', 'package.name = "dotted"',
                  'package = { publish = false, name = "inl", v = ["a", {b = 1}] }', 'other.name = "o"',
                  'arr = [\n  ["x"],\n  "[package]",\n]', 'flag = true', 'd = 1979-05-27', 'm = [ 1, [2, 3], ]']
        keys = ["name", '"name"', "'name'"]
        values = ['"n1"', "'n2'", '"a\\"b"', '"""ml"""', '"""\nml2"""', "'''\nlit\n'''", '"""a\\\n   b"""']
        checked = 0
        for _ in range(3000):
            lines = [rng.choice(keys) + " = " + rng.choice(values) if rng.random() < 0.35 else rng.choice(pieces)
                     for _ in range(rng.randint(1, 6))]
            text = ("\n" if rng.random() < 0.7 else "\r\n").join(lines) + "\n"
            try:
                table = tomllib.loads(text).get("package")
            except tomllib.TOMLDecodeError:
                continue
            want = table.get("name") if isinstance(table, dict) else None
            self.assertEqual(rust.package_name(text), want, text)
            checked += 1
        self.assertGreater(checked, 1000)

if __name__ == "__main__":
    unittest.main()
