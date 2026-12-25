"""TypeScript and JavaScript support: the function finder, the targets of a TypeScript range, and the whole ladder
on a small real package.

The parse needs node and the `typescript` package, and the ladder needs vitest too. They come from the folder that
HPFLOW_TEST_NODE_MODULES names (a `node_modules` folder with `typescript` and `vitest`). The tests are skipped when
it is not set. No model call: a fake runner writes the files of the reviewer, the verifiers and the fix worker.
"""
from __future__ import annotations

import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any, Dict, List

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import lang, mutation, ts  # noqa: E402
from hpflow.cli import main  # noqa: E402
from hpflow.runner import Runner  # noqa: E402

DEPS = os.environ.get("HPFLOW_TEST_NODE_MODULES")
HAVE_TS = bool(DEPS and shutil.which("node") and (Path(DEPS) / "typescript" / "package.json").is_file())
HAVE_VITEST = HAVE_TS and (Path(DEPS or ".") / "vitest" / "vitest.mjs").is_file()

SOURCE = r'''/** A doc comment with a brace { that is no code. */
import { memo } from "react";

export function free(a: number): number {
  function inner(b: number): number { return b; }
  const s = `a } template ${a > 1 ? "}" : "{"}`;
  const r = /}/.test(s) ? 1 : 0;
  return inner(a) + s.length + r;
}

export function over(a: string): string;
export function over(a: number): number;
export function over(a: any): any { return a; }

export class Shell {
  private n = 0;
  act(): number { this.n += 1; return this.n; }
  get value(): number { return this.n; }
  set value(v: number) { this.n = v; }
  handler = (e: string) => e.length;
}

const helper = <T,>(x: T): T => x;

export const Card = memo(function Card(props: { title: string }) {
  return <div className="it's">{props.title} {"}"}</div>;
});

const api = {
  get(path: string) { return path; },
  post: (path: string) => path + "\u{1F600}",
};

export default function () { return helper(1); }

namespace Inner {
  export function deep(): number { return 1; }
}
'''


@unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript is not set")
class FinderTest(unittest.TestCase):
    def setUp(self) -> None:
        os.environ["HPFLOW_TYPESCRIPT"] = str(Path(DEPS) / "typescript")

    def tearDown(self) -> None:
        os.environ.pop("HPFLOW_TYPESCRIPT", None)

    def test_names_lines_and_nested_functions(self):
        fns = lang.functions_of("src/a.tsx", SOURCE)
        names = [(f["function"], f["start"], f["end"], f["nth"], f["of"]) for f in fns]
        self.assertEqual(names, [
            ("free", 4, 9, 1, 1),
            ("over", 13, 13, 1, 1),
            ("Shell.act", 17, 17, 1, 1),
            ("Shell.value", 18, 18, 1, 2),
            ("Shell.value", 19, 19, 2, 2),
            ("Shell.handler", 20, 20, 1, 1),
            ("helper", 23, 23, 1, 1),
            ("Card", 25, 27, 1, 1),
            ("api.get", 30, 30, 1, 1),
            ("api.post", 31, 31, 1, 1),
            ("default", 34, 34, 1, 1),
            ("Inner.deep", 37, 37, 1, 1),
        ])

    def test_function_source_and_offsets_past_a_wide_character(self):
        self.assertEqual(lang.function_source("src/a.tsx", SOURCE, "api.post"),
                         'post: (path: string) => path + "\\u{1F600}"\n')
        text = 'const e = "\U0001F600";\nexport function f(x: number) { return x === 1; }\n'
        self.assertEqual(lang.function_source("a.ts", text, "f"), "export function f(x: number) { return x === 1; }\n")
        mutants, sites = ts.mutant_files(text, "a.ts", "f", 10, 0, 1, Path(os.environ["HPFLOW_TYPESCRIPT"]))
        self.assertEqual([m["desc"] for m in mutants], ["line 2: === -> !==", "line 2: 1 -> 0"])
        self.assertIn("return x !== 1;", mutants[0]["source"])
        self.assertTrue(mutants[0]["source"].startswith('const e = "\U0001F600";'))

    def test_a_type_argument_is_no_mutation_site(self):
        text = "export function f(a: Array<number>): boolean { return a.length < 2; }\n"
        mutants, _ = ts.mutant_files(text, "a.ts", "f", 10, 0, 1, Path(os.environ["HPFLOW_TYPESCRIPT"]))
        self.assertEqual([m["desc"] for m in mutants], ["line 1: < -> <=", "line 1: < -> >=", "line 1: 2 -> 0"])

    def test_parse_and_languages(self):
        self.assertTrue(lang.parses("a.ts", "export const a = 1;\n"))
        self.assertFalse(lang.parses("a.ts", "export function f( {\n"))
        self.assertEqual(lang.language_of("src/a.tsx"), "typescript")
        self.assertEqual(lang.language_of("src/a.mjs"), "typescript")
        self.assertIsNone(lang.language_of("src/types.d.ts"))
        self.assertIsNone(lang.unread_language("src/types.d.ts"))
        self.assertEqual(lang.unread_language("src/App.vue"), "Vue")
        self.assertTrue(lang.is_test_path("src/a.test.ts"))
        self.assertTrue(lang.is_test_path("src/__tests__/a.tsx"))

    def test_no_typescript_is_unavailable(self):
        os.environ.pop("HPFLOW_TYPESCRIPT", None)
        with tempfile.TemporaryDirectory() as d:
            reason = lang.of("src/a.ts").unavailable("src/a.ts", Path(d))
        self.assertIn("typescript", reason)


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout.strip()


CALC_GOOD = '''/** Clamp `x` to `lo..hi`. */
export function clamp(x: number, lo: number, hi: number): number {
  if (x < lo) return lo;
  return x > hi ? hi : x;
}

function twice(x: number): number {
  return x * 2;
}

export function quad(x: number): number {
  return twice(twice(x));
}
'''
CALC_BAD = CALC_GOOD.replace("x > hi ? hi : x", "x > hi ? lo : x")
REPRO = 'import { clamp } from "./calc";\n\nexport function run(): string {\n  return String(clamp(50, 0, 10));\n}\n'
NEW_TEST = '''import { describe, expect, it } from "vitest";
import { clamp } from "./calc";

describe("clamp", () => {
  it("gives hi above the range", () => {
    expect(clamp(50, 0, 10)).toBe(10);
  });
  it("gives x inside the range", () => {
    expect(clamp(5, 0, 10)).toBe(5);
  });
});
'''
OLD_TEST = '''import { expect, it } from "vitest";
import { quad } from "../src/calc";

it("quad", () => {
  expect(quad(1)).toBe(4);
});
'''


class TsRunner(Runner):
    """Writes the files of a TypeScript reviewer, verifier and fix worker."""

    def __init__(self) -> None:
        self.calls: List[Dict[str, Any]] = []
        self.lock = threading.Lock()

    def run(self, graph: Dict[str, Any], folder: Path) -> Dict[str, Any]:
        if graph["entry"] == "build":
            kind = "fix"
            calc = folder / "src" / "calc.ts"
            calc.write_text(calc.read_text().replace("x > hi ? lo : x", "x > hi ? hi : x"))
            (folder / "src" / "calc.ts.hpfix.test.ts").write_text(NEW_TEST)
            steps = [{"node": "build", "ok": True, "verdict": "PASS"}, {"node": "check", "ok": True},
                     {"node": "review", "ok": True, "verdict": "PASS"}]
        elif (folder / "claims.json").exists():
            kind = "verify"
            claims = json.loads((folder / "claims.json").read_text())
            assert (folder / "claim_1.ts").exists(), sorted(p.name for p in folder.iterdir())
            (folder / "verdicts.json").write_text(json.dumps([
                {"k": c["k"], "verdict": "real", "duplicate_of": None, "what_goes_wrong": "clamp gives lo above hi",
                 "caller": "src/calc.ts:2", "fix_idea": "return hi"} for c in claims]))
            steps = [{"node": "work", "ok": True, "verdict": "PASS"}]
        else:
            kind = "review"
            (folder / "findings.json").write_text(json.dumps([
                {"n": 1, "claim": "clamp gives lo for a value above hi", "expected": "10", "confidence": "high"}]))
            (folder / "finding_1.ts").write_text(REPRO)
            steps = [{"node": "work", "ok": True, "verdict": "PASS"}]
        with self.lock:
            self.calls.append({"kind": kind, "graph": graph, "folder": str(folder)})
        return {"status": "done", "steps": steps, "jobs": ["j"], "cost_usd": 0.0, "seconds": 1}


def make_package(repo: Path) -> None:
    """A small package with its tests in `tests/` only: the vitest config does not include `src/*.test.ts`."""
    (repo / "src").mkdir(parents=True)
    (repo / "tests").mkdir()
    (repo / "package.json").write_text('{"name": "tiny", "private": true, "type": "module"}\n')
    (repo / "vitest.config.ts").write_text('import { defineConfig } from "vitest/config";\n\n'
                                           'export default defineConfig({ test: { include: ["tests/**/*.test.ts"] } });\n')
    (repo / ".gitignore").write_text("node_modules\n")
    (repo / "src" / "calc.ts").write_text(CALC_GOOD)
    (repo / "tests" / "calc.test.ts").write_text(OLD_TEST)
    (repo / "README.md").write_text("# tiny\n")
    os.symlink(DEPS, repo / "node_modules", target_is_directory=True)


class TsCase(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-ts-")
        root = Path(self._tmp.name).resolve()
        self.repo = root / "repo"
        make_package(self.repo)
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "a")
        (self.repo / "src" / "calc.ts").write_text(CALC_BAD)
        git(self.repo, "commit", "-q", "-am", "b")
        self.out = root / "audit"
        self.home = root / "home"
        self.runner = TsRunner()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def hpf(self, *args: str) -> tuple:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main([*args, "--out", str(self.out)], runner=self.runner)
        return code, json.loads(buf.getvalue())


@unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript is not set")
class TsTargetsTest(TsCase):
    def test_init_finds_the_package_and_targets_name_the_function(self):
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--python", sys.executable)
        self.assertEqual(code, 0, r)
        self.assertIn("src", r["audit"]["review_paths"])
        self.assertIn("package.json", r["audit"]["paths"])
        code, r = self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual(code, 0, r)
        self.assertEqual(r["targets"], ["src/calc.ts:clamp"])


@unittest.skipUnless(HAVE_VITEST, "HPFLOW_TEST_NODE_MODULES with typescript and vitest is not set")
class TsRunTest(unittest.TestCase):
    """The repro runner and the test command on a package whose tree has no node_modules (as the slot)."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-ts-")
        root = Path(self._tmp.name).resolve()
        self.repo = root / "repo"
        make_package(self.repo)
        self.tree = root / "tree"
        shutil.copytree(self.repo, self.tree, symlinks=True, ignore=shutil.ignore_patterns("node_modules"))
        self.home = root / "home"
        self.snippet = root / "finding_1.ts"

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def repro(self, text: str) -> Dict[str, Any]:
        self.snippet.write_text(text)
        return ts.run_repro(self.tree, self.snippet, "src/calc.ts", self.home, 60, self.repo)

    def test_a_repro_reaches_a_private_function_and_leaves_no_file(self):
        before = (self.tree / "src" / "calc.ts").read_bytes()
        r = self.repro('import { __hpflow_twice, quad } from "./calc";\n\n'
                       'export async function run() {\n  return JSON.stringify([__hpflow_twice(3), quad(1)]);\n}\n')
        self.assertEqual(r, {"ok": True, "result": "[6,4]"})
        self.assertEqual((self.tree / "src" / "calc.ts").read_bytes(), before)
        self.assertEqual(sorted(p.name for p in (self.tree / "src").iterdir()), ["calc.ts"])
        self.assertFalse(any(p.name.startswith("__hpflow_") for p in self.tree.iterdir()))
        # The tree got a real node_modules folder of links, so a cache stays in the tree.
        self.assertTrue((self.tree / "node_modules").is_dir() and not (self.tree / "node_modules").is_symlink())

    def test_a_throw_and_a_repro_that_does_not_load(self):
        r = self.repro('export function run() {\n  throw new RangeError("no");\n}\n')
        self.assertEqual((r["ok"], r["error"], r["message"]), (False, "RangeError", "no"))
        r = self.repro('import { nothing } from "./missing";\nexport function run() { return nothing; }\n')
        self.assertEqual((r["ok"], r.get("before_run"), r.get("not_imported")), (False, True, "./missing"), r)

    def electron_file(self, name: str, text: str, snippet: str, package: str) -> Dict[str, Any]:
        """The repro `snippet` of `src/<name>` in a project whose `electron` package has the main file `package`."""
        folder = self.tree / "src" / "node_modules" / "electron"
        folder.mkdir(parents=True)
        (folder / "package.json").write_text('{"name": "electron", "main": "index.js"}')
        (folder / "index.js").write_text(package)
        (self.tree / "src" / name).write_text(text)
        self.snippet.write_text(snippet)
        return ts.run_repro(self.tree, self.snippet, f"src/{name}", self.home, 60, self.repo)

    MAIN = ('const { app, BrowserWindow } = require("electron");\napp.name = "x";\nlet win = null;\n'
            'app.whenReady().then(() => { throw new Error("started"); });\napp.on("quit", () => {});\n'
            'function close() { if (win) win.close(); win = null; }\nfunction open() { win = new BrowserWindow({}); return win; }\n')
    CLOSE = ('import { __hpflow_close as close, __hpflow_open as open } from "./main.cjs";\n'
             'export function run() { let n = 0; open().close = () => { n++; }; close(); close(); return n; }\n')

    def test_the_main_file_of_an_electron_app_loads(self):
        # In plain Node the package gives the path of the program, so `app` was undefined and no repro could run.
        r = self.electron_file("main.cjs", self.MAIN, self.CLOSE, 'module.exports = "/x/Electron";\n')
        self.assertEqual(r, {"ok": True, "result": "1"}, r)

    def test_an_import_of_electron_gets_the_same_stand_in(self):
        r = self.electron_file("main.ts", 'import { app } from "electron";\nexport const quit = () => app.quit();\n',
                               'import { app } from "electron";\nimport { quit } from "./main";\n'
                               'export function run() { app.quit = () => 7; return quit(); }\n', 'module.exports = "/x/Electron";\n')
        self.assertEqual(r, {"ok": True, "result": "7"}, r)

    def test_a_project_keeps_its_own_electron(self):
        r = self.electron_file("main.cjs", 'const { app } = require("electron");\nmodule.exports = { v: () => app.v };\n',
                               'import m from "./main.cjs";\nexport function run() { return m.v(); }\n',
                               'module.exports = { app: { v: "own" } };\n')
        self.assertEqual(r, {"ok": True, "result": "own"}, r)

    def test_a_number_result_keeps_its_value(self):
        # JSON gives "null" for NaN and Infinity and "0" for -0.
        r = self.repro('export function run() { return [NaN, -Infinity, -0, 3n, { a: NaN }, null]; }\n')
        self.assertEqual(r, {"ok": True, "result": '["NaN","-Infinity","-0","3n",{"a":"NaN"},null]'}, r)
        for value, text in (("NaN", "NaN"), ("-0", "-0"), ("Infinity", "Infinity"), ("3n", "3n")):
            r = self.repro(f"export function run() {{ return {value}; }}\n")
            self.assertEqual(r, {"ok": True, "result": text}, r)

    def test_a_name_that_the_file_does_not_export_is_a_failed_import(self):
        # After a rename the transform gives `undefined` for the old name: that is no result of the code.
        r = self.repro('import { gone } from "./calc";\nexport function run() { return String(gone(1)); }\n')
        self.assertEqual((r["ok"], r.get("before_run"), r.get("not_imported")), (False, True, "./calc:gone"), r)
        r = self.repro('export const x = 1;\n')
        self.assertEqual((r["ok"], r["error"]), (False, "no run"), r)

    def test_the_test_command_runs_one_file_and_tells_no_tests(self):
        (self.tree / "src" / "calc.hpfix.test.ts").write_text(
            'import { expect, it } from "vitest";\nimport { quad } from "./calc";\nit("q", () => { expect(quad(1)).toBe(4); });\n')
        cwd = os.getcwd()
        os.chdir(self.tree)
        try:
            with redirect_stdout(io.StringIO()):
                ok = ts.main(["test", "--repo", str(self.repo), "src/calc.ts", "src/calc.hpfix.test.ts"])
                none = ts.main(["test", "--repo", str(self.repo), "src/calc.ts", "src/nothing.test.ts"])
                related = ts.main(["test", "--repo", str(self.repo), "--related", "src/calc.ts"])
        finally:
            os.chdir(cwd)
        self.assertEqual((ok, none, related), (0, ts.NO_TESTS, 0))

    def test_a_test_kills_a_mutant(self):
        (self.tree / "src" / "calc.hpfix.test.ts").write_text(NEW_TEST)
        spec = {"ts_test": f"{sys.executable} -m hpflow.ts test --repo {self.repo}", "file": "src/calc.ts"}
        command = lang.named("typescript").test_command(spec, "src/calc.ts", ["src/calc.hpfix.test.ts"])
        env_path = str(Path(__file__).resolve().parents[1])
        old = os.environ.get("PYTHONPATH")
        os.environ["PYTHONPATH"] = env_path
        try:
            k = mutation.kill_check(self.tree, "src/calc.ts", "clamp", command, limit=4, seed=0, timeout=120,
                                    repo=self.repo)
        finally:
            if old is None:
                os.environ.pop("PYTHONPATH", None)
            else:
                os.environ["PYTHONPATH"] = old
        self.assertGreaterEqual(k["killed"], 1, k)
        self.assertEqual(k["invalid"], 0, k)

    def test_the_ledger_command_runs_the_regression_test_in_the_repository(self):
        # The ledger runs the command in the repository: here the tree has the packages through its links.
        (self.tree / "src" / "calc.hpfix.test.ts").write_text(NEW_TEST)
        command = ts.ledger_command("src/calc.ts", "src/calc.hpfix.test.ts").replace("{hpflow_python}", sys.executable)
        command = command.replace("--repo .", "--repo " + str(self.repo))
        env = dict(os.environ, PYTHONPATH=str(Path(__file__).resolve().parents[1]))
        p = subprocess.run(command, shell=True, cwd=self.tree, capture_output=True, text=True, env=env, timeout=600)
        self.assertEqual(p.returncode, 0, p.stdout[-2000:] + p.stderr[-2000:])


@unittest.skipUnless(HAVE_VITEST, "HPFLOW_TEST_NODE_MODULES with typescript and vitest is not set")
class TsLadderTest(TsCase):
    def test_review_verify_fix_and_gate_on_a_real_package(self):
        self.assertEqual(self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--python", sys.executable)[0], 0)
        self.assertEqual(self.hpf("targets", "--changed", "HEAD~1..HEAD")[0], 0)
        code, r = self.hpf("review", "--repro-timeout", "60")
        self.assertEqual(code, 0, r)
        review = json.loads((self.out / "review.json").read_text())
        f = review["findings"][0]
        # The repro ran with vitest: `clamp(50, 0, 10)` gives 0 on the code under audit.
        self.assertEqual((f["grade"], f["result"], Path(f["repro"]).suffix), (1, "0", ".ts"), f)
        task = next(c["graph"] for c in self.runner.calls if c["kind"] == "review")["nodes"][0]["task"]
        self.assertIn("finding_<n>.ts", task)
        self.assertNotIn("finding_<n>.py", task)
        code, r = self.hpf("verify")
        self.assertEqual(code, 0, r)
        confirmed = json.loads((self.out / "confirmed.json").read_text())
        self.assertEqual([b["function"] for b in confirmed], ["clamp"])
        code, r = self.hpf("gate")
        self.assertEqual((code, r["verdict"], len(r["open"])), (1, "fail", 1), r)
        code, r = self.hpf("fix", "--mutants", "4")
        self.assertEqual(code, 0, r)
        w = r["worktrees"][0]
        self.assertEqual((w["check"], w["judge"]), ("accept", "PASS"), w)
        strength = w["test_strength"]
        self.assertNotEqual(strength["red_exit_code"], 0)
        self.assertGreaterEqual(strength["functions"][0]["killed"], 1, strength)
        spec = json.loads((self.out / "fixinfo" / Path(w["worktree"]).name / "spec.json").read_text())
        self.assertEqual((spec["language"], spec["test_file"]), ("typescript", "src/calc.ts.hpfix.test.ts"))
        ledger = json.loads((Path(w["worktree"]) / ".hpflow" / "ledger.json").read_text())
        self.assertEqual(ledger["rows"][0]["test_command"],
                         "{hpflow_python} -m hpflow.ts test --repo . src/calc.ts src/calc.ts.hpfix.test.ts")
        tree = Path(w["worktree"])
        git(tree, "add", "-A")
        git(tree, "commit", "-q", "-m", "fix clamp")
        code, r = self.hpf("gate", "--ref", git(tree, "rev-parse", "HEAD"), "--repro-timeout", "60")
        self.assertEqual((code, r["verdict"], r["closed"]), (0, "pass", 1), r)


if __name__ == "__main__":
    unittest.main()
