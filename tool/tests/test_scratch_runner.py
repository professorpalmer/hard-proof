"""A repro runs for each TypeScript or JavaScript file that hpflow reads, also with no vitest of the repository.

hpflow 0.11.0 ran a repro only with the vitest of the package of the file. A file in no package (a `.cjs` helper of
a Python project, a loose script) and a file of a package with another test tool (jest) got no repro that ran. Now
such a file runs with the vitest of hpflow: HPFLOW_VITEST, or the vitest beside the `typescript` package of hpflow.
Only when there is no vitest at all is the file a not-reviewed row. No model call.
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

from hpflow import commands, lang, ts  # noqa: E402
from hpflow.common import shell_quote  # noqa: E402

DEPS = os.environ.get("HPFLOW_TEST_NODE_MODULES")
HAVE_TS = bool(DEPS and shutil.which("node") and (Path(DEPS) / "typescript" / "package.json").is_file()
               and (Path(DEPS) / "vitest" / "vitest.mjs").is_file())
HELPER = Path(__file__).resolve().parents[1] / "hpflow" / "ts_helper.cjs"


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout


@unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript and vitest is not set")
class ScratchRunnerTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()
        self.tree = self.root / "tree"
        self.home = self.root / "home"
        self.tree.mkdir()
        env = {"HPFLOW_TYPESCRIPT": str(Path(DEPS) / "typescript")}
        self._env = mock.patch.dict(os.environ, env)
        self._env.start()
        os.environ.pop("HPFLOW_VITEST", None)

    def tearDown(self) -> None:
        self._env.stop()
        self._tmp.cleanup()

    def write(self, rel: str, text: str) -> Path:
        p = self.tree / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        return p

    def repro(self, file: str, text: str) -> dict:
        snippet = self.write("repros/finding_1.ts", text)
        return ts.run_repro(self.tree, snippet, file, self.home, 60, None)

    def test_a_typescript_file_in_no_package(self):
        self.write("scripts/calc.ts", "function twice(x: number): number {\n  return x * 2;\n}\n")
        got = self.repro("scripts/calc.ts", 'import { __hpflow_twice } from "./calc";\n'
                                            "export function run() { return __hpflow_twice(21); }\n")
        self.assertEqual(got, {"ok": True, "result": "42"})
        # The run puts the tree back as it was.
        self.assertEqual(sorted(p.name for p in (self.tree / "scripts").iterdir()), ["calc.ts"])

    def test_a_commonjs_file_in_no_package(self):
        self.write("tool/lib/h.cjs", "function add(a, b) {\n  return a + b;\n}\nmodule.exports = { add };\n")
        got = self.repro("tool/lib/h.cjs", 'import { add } from "./h.cjs";\n'
                                           "export function run() { return add(2, 3); }\n")
        self.assertEqual(got, {"ok": True, "result": "5"})

    def test_a_package_with_no_vitest_and_its_own_vite_config(self):
        # A jest package: no vitest of its own. Its vite config (a define) still applies.
        self.write("app/package.json", json.dumps({"name": "app", "devDependencies": {"jest": "*"}}))
        self.write("app/vite.config.mjs", 'export default { define: { __LIMIT__: "7" } };\n')
        self.write("app/src/m.ts", "declare const __LIMIT__: number;\n"
                                   "export function cap(x: number): number {\n  return Math.min(x, __LIMIT__);\n}\n")
        got = self.repro("app/src/m.ts", 'import { cap } from "./m";\nexport function run() { return cap(99); }\n')
        self.assertEqual(got, {"ok": True, "result": "7"})

    def test_the_helper_of_hpflow_runs_in_a_repro(self):
        # tool/hpflow/ts_helper.cjs of this repository: no package.json holds it.
        shutil.copy(HELPER, self.write("tool/hpflow/ts_helper.cjs", ""))
        got = self.repro("tool/hpflow/ts_helper.cjs",
                         'import { __hpflow_kindOf } from "./ts_helper.cjs";\n'
                         'export function run() { return __hpflow_kindOf("a.tsx"); }\n')
        # ts.ScriptKind.TSX: the helper loaded its typescript package from HPFLOW_TS_MODULE.
        self.assertEqual(got, {"ok": True, "result": "4"})

    def test_the_test_command_runs_for_a_file_in_no_package(self):
        self.write("scripts/calc.ts", "export function twice(x: number): number {\n  return x * 2;\n}\n")
        self.write("scripts/calc.ts.hpfix.test.ts", 'import { test, expect } from "vitest";\n'
                                                    'import { twice } from "./calc";\n'
                                                    'test("t", () => { expect(twice(2)).toBe(4); });\n')
        code = ts.test(self.tree, None, "scripts/calc.ts", ["scripts/calc.ts.hpfix.test.ts"], False, 300)
        self.assertEqual(code, 0)

    def test_a_test_outside_the_package_is_a_usage_error(self):
        self.write("a/package.json", "{}")
        self.write("a/x.ts", "export const x = 1;\n")
        self.write("b/y.test.ts", "")
        self.assertEqual(ts.test(self.tree, None, "a/x.ts", ["b/y.test.ts"], True, 300), 2)

    def test_the_related_tests_of_each_package_run(self):
        # The changed files of a fix in two packages: before, one test command got both and failed with a ValueError.
        for pkg, value in (("a", 1), ("b", 2)):
            self.write(f"{pkg}/package.json", "{}")
            self.write(f"{pkg}/m.ts", f"export const v = {value};\n")
            self.write(f"{pkg}/m.test.ts", 'import { test, expect } from "vitest";\nimport { v } from "./m";\n'
                                           f'test("v", () => {{ expect(v).toBe({value}); }});\n')
        tool = Path(__file__).resolve().parents[1]
        spec = {"ts_test": shell_quote(sys.executable) + " -m hpflow.ts test", "file": "a/m.ts"}
        language = lang.named("typescript")
        with mock.patch.dict(os.environ, {"PYTHONPATH": str(tool)}):
            self.assertEqual(language.suite_problems(spec, self.tree, ["a/m.ts", "b/m.ts"], None, True), ([], []))
            self.write("b/m.ts", "export const v = 3;\n")
            problems, _ = language.suite_problems(spec, self.tree, ["a/m.ts", "b/m.ts"], None, True)
        self.assertEqual(len(problems), 1)
        self.assertIn("expected 3 to be 2", problems[0])

    def test_hpflow_vitest_names_the_vitest(self):
        with mock.patch.dict(os.environ, {"HPFLOW_VITEST": str(self.root / "none")}):
            self.assertIn("HPFLOW_VITEST is", ts.no_runner(self.tree, None, "a.ts"))
        with mock.patch.dict(os.environ, {"HPFLOW_VITEST": str(Path(DEPS) / "vitest")}):
            self.assertIsNone(ts.no_runner(self.tree, None, "a.ts"))


@unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript and vitest is not set")
class NoVitestTest(unittest.TestCase):
    """With no vitest at all, no repro can run: the file is a not-reviewed row, and the gate fails on it."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo, self.out = root / "repo", root / "out"
        # A node_modules with typescript and no vitest.
        lone = root / "lone" / "node_modules"
        lone.mkdir(parents=True)
        os.symlink(Path(DEPS) / "typescript", lone / "typescript", target_is_directory=True)
        self._env = mock.patch.dict(os.environ, {"HPFLOW_TYPESCRIPT": str(lone / "typescript")})
        self._env.start()
        os.environ.pop("HPFLOW_VITEST", None)
        self.repo.mkdir()
        git(self.repo, "init", "-q", "-b", "main")
        (self.repo / "scripts").mkdir()
        (self.repo / "scripts" / "a.ts").write_text("export function f(x: number) {\n  return x;\n}\n")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "base")
        self.base = git(self.repo, "rev-parse", "HEAD").strip()
        (self.repo / "scripts" / "a.ts").write_text("export function f(x: number) {\n  return x + 1;\n}\n")
        git(self.repo, "commit", "-q", "-am", "change")

    def tearDown(self) -> None:
        self._env.stop()
        self._tmp.cleanup()

    def test_the_file_is_not_reviewed(self):
        ctx = commands.Context(self.out, None)
        commands.cmd_init(ctx, str(self.repo), "HEAD", ["scripts"], sys.executable, None)
        got = commands.cmd_targets(ctx, f"{self.base}..HEAD", None, None, 150, None)
        self.assertEqual(got["targets"], [])
        self.assertEqual([x["reason"] for x in got["skipped"]],
                         ["no repro can run for this file: no vitest for scripts/a.ts: add vitest to its package, "
                          "or set HPFLOW_VITEST to the folder of a vitest package"])
        (self.out / "review.json").write_text(json.dumps({"runs": [], "findings": []}), encoding="utf-8")
        self.assertEqual(commands.cmd_gate(ctx, None, 60, False)["verdict"], "fail")


if __name__ == "__main__":
    unittest.main()
