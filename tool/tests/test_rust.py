"""Rust support: the function finder, the targets of a Rust range, and the whole ladder on a small real crate.

The ladder test builds with cargo and runs the tests of the crate. It is skipped when cargo is not on PATH. No model
call: a fake runner writes the files of the reviewer, the verifiers and the fix worker.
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
import time
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import Any, Dict, List

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import commands, rust  # noqa: E402
from hpflow.cli import main  # noqa: E402
from hpflow.runner import Runner  # noqa: E402

CARGO = shutil.which("cargo")

SOURCE = r'''//! A module with each kind of function.
use std::fmt;

pub struct Shell { n: u32 }

/// A doc comment with a brace { that is no code.
pub fn free(a: u32) -> u32 {
    fn inner(b: u32) -> u32 { b }
    let s = "a } string";
    let r = r#"raw "} string"#;
    let c = '}';
    let q = '\'';
    let l: &'static str = "x";
    inner(a) + s.len() as u32 + r.len() as u32 + c as u32 + q as u32 + l.len() as u32
}

impl Shell {
    pub fn act(&mut self) -> u32 { self.n += 1; self.n }
    fn new() -> Self { Shell { n: 0 } }
}

impl fmt::Display for Shell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}", self.n) }
}

pub trait Named {
    fn name(&self) -> String;
    fn shout(&self) -> String { self.name().to_uppercase() }
}

mod inner_mod {
    pub(crate) fn helper<T: Into<u32>>(x: T) -> u32 where T: Copy { x.into() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn free_works() { assert_eq!(free(1), 1 + 10 + 13 + 125 + 39 + 1); }

    fn helper_of_tests() {}
}

#[tokio::test]
async fn an_async_test() {}
'''


class FinderTest(unittest.TestCase):
    def test_names_lines_and_test_code(self):
        fns = {fn["function"]: fn for fn in rust.functions_of(SOURCE)}
        self.assertEqual(sorted(fns), sorted([
            "free", "Shell::act", "Shell::new", "<Shell as fmt::Display>::fmt", "Named::shout", "inner_mod::helper",
            "tests::free_works", "tests::helper_of_tests", "an_async_test"]))
        # A nested function is a part of its outer function. A trait function with no body is no target.
        self.assertNotIn("inner", fns)
        self.assertNotIn("Named::name", fns)
        lines = SOURCE.split("\n")
        self.assertTrue(lines[fns["free"]["start"] - 1].startswith("/// A doc comment"))
        self.assertEqual(lines[fns["free"]["end"] - 1], "}")
        tests = sorted(n for n, fn in fns.items() if fn.get("test"))
        self.assertEqual(tests, ["an_async_test", "tests::free_works", "tests::helper_of_tests"])

    def test_function_source_and_mutants(self):
        text = rust.function_source(SOURCE, "Shell::act")
        self.assertIn("self.n += 1", text)
        mutants, sites = rust.mutant_files(SOURCE, "Shell::act", 8, 1)
        self.assertEqual(sites, 2)
        self.assertEqual([m["desc"] for m in mutants], ["line 18: += -> -=", "line 18: 1 -> 0"])
        self.assertIn("self.n -= 1", mutants[0]["source"])
        self.assertIn("self.n += 0", mutants[1]["source"])
        self.assertIsNone(rust.find(SOURCE, "missing"))

    def test_a_file_that_does_not_lex_does_not_parse(self):
        self.assertTrue(rust.parses(SOURCE))
        self.assertFalse(rust.parses("fn f() { let s = \"open string; }\n"))


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout.strip()


CALC_GOOD = '''/// Clamp `x` to `lo..=hi`.
pub fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn twice(x: i32) -> i32 {
    x * 2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn twice_works() {
        assert_eq!(twice(2), 4);
    }
}
'''
CALC_BAD = CALC_GOOD.replace("x > hi { hi }", "x > hi { lo }").replace("assert_eq!(twice(2), 4);",
                                                                       "assert_eq!(twice(3), 6);")
REPRO = 'fn run() -> String {\n    format!("{}", clamp(50, 0, 10))\n}\n'
NEW_TEST = '''use super::*;

#[test]
fn clamp_above_the_range_gives_hi() {
    assert_eq!(clamp(50, 0, 10), 10);
}

#[test]
fn clamp_inside_the_range_gives_x() {
    assert_eq!(clamp(5, 0, 10), 5);
}
'''


class RustRunner(Runner):
    """Writes the files of a Rust reviewer, verifier and fix worker."""

    def __init__(self) -> None:
        self.calls: List[Dict[str, Any]] = []
        self.lock = threading.Lock()

    def run(self, graph: Dict[str, Any], folder: Path) -> Dict[str, Any]:
        if graph["entry"] == "build":
            kind = "fix"
            calc = folder / "src" / "calc.rs"
            text = calc.read_text().replace("x > hi { lo }", "x > hi { hi }")
            calc.write_text(text.rstrip("\n") + "\n\n" + rust.module_line("src/calc.rs"))
            (folder / "src" / "calc_hpfix_test.rs").write_text(NEW_TEST)
            steps = [{"node": "build", "ok": True, "verdict": "PASS"}, {"node": "check", "ok": True},
                     {"node": "review", "ok": True, "verdict": "PASS"}]
        elif (folder / "claims.json").exists():
            kind = "verify"
            claims = json.loads((folder / "claims.json").read_text())
            assert (folder / "claim_1.rs").exists(), sorted(p.name for p in folder.iterdir())
            (folder / "verdicts.json").write_text(json.dumps([
                {"k": c["k"], "verdict": "real", "duplicate_of": None, "what_goes_wrong": "clamp gives lo above hi",
                 "caller": "src/calc.rs:2", "fix_idea": "return hi"} for c in claims]))
            steps = [{"node": "work", "ok": True, "verdict": "PASS"}]
        else:
            kind = "review"
            (folder / "findings.json").write_text(json.dumps([
                {"n": 1, "claim": "clamp gives lo for a value above hi", "expected": "10", "confidence": "high"}]))
            (folder / "finding_1.rs").write_text(REPRO)
            steps = [{"node": "work", "ok": True, "verdict": "PASS"}]
        with self.lock:
            self.calls.append({"kind": kind, "graph": graph, "folder": str(folder)})
        return {"status": "done", "steps": steps, "jobs": ["j"], "cost_usd": 0.0, "seconds": 1}


class RustCase(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-rs-")
        root = Path(self._tmp.name).resolve()
        self.repo = root / "repo"
        (self.repo / "src").mkdir(parents=True)
        (self.repo / "Cargo.toml").write_text('[package]\nname = "tiny"\nversion = "0.1.0"\nedition = "2021"\n')
        (self.repo / "src" / "lib.rs").write_text("pub mod calc;\n")
        (self.repo / "src" / "calc.rs").write_text(CALC_GOOD)
        (self.repo / "README.md").write_text("# tiny\n")
        # A Cargo.lock of a crate with no dependency. Each build uses --locked.
        (self.repo / "Cargo.lock").write_text('# This file is automatically @generated by Cargo.\n'
                                              '# It is not intended for manual editing.\nversion = 4\n\n'
                                              '[[package]]\nname = "tiny"\nversion = "0.1.0"\n')
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "a")
        (self.repo / "src" / "calc.rs").write_text(CALC_BAD)
        git(self.repo, "commit", "-q", "-am", "b")
        self.out = root / "audit"
        self.runner = RustRunner()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def hpf(self, *args: str) -> tuple:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = main([*args, "--out", str(self.out)], runner=self.runner)
        return code, json.loads(buf.getvalue())


class RustTargetsTest(RustCase):
    def test_init_holds_the_cargo_files_and_targets_skip_test_code(self):
        code, r = self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--python", sys.executable)
        self.assertEqual(code, 0, r)
        # README.md is an extra path of each audit. The cargo files are in the snapshot, and they are no targets.
        self.assertEqual(r["audit"]["paths"], ["src", "README.md", "Cargo.toml", "Cargo.lock"])
        self.assertEqual(r["audit"]["review_paths"], ["src", "README.md"])
        code, r = self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual(code, 0, r)
        self.assertEqual(r["targets"], ["src/calc.rs:clamp"])
        self.assertEqual([(x["function"], x["reason"]) for x in r["skipped"]], [("tests::twice_works", "test code")])
        code, r = self.hpf("targets", "--function", "src/calc.rs:twice", "--redo")
        self.assertEqual((code, r["targets"]), (0, ["src/calc.rs:twice"]), r)


@unittest.skipIf(CARGO is None, "cargo is not on PATH")
class RustLadderTest(RustCase):
    def test_review_verify_fix_and_gate_on_a_real_crate(self):
        self.assertEqual(self.hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--python", sys.executable)[0], 0)
        self.assertEqual(self.hpf("targets", "--changed", "HEAD~1..HEAD")[0], 0)
        code, r = self.hpf("review", "--repro-timeout", "60")
        self.assertEqual(code, 0, r)
        review = json.loads((self.out / "review.json").read_text())
        f = review["findings"][0]
        # The repro ran in the crate: `clamp(50, 0, 10)` gives 0 on the code under audit.
        self.assertEqual((f["grade"], f["result"], Path(f["repro"]).suffix), (1, "0", ".rs"), f)
        graph = next(c["graph"] for c in self.runner.calls if c["kind"] == "review")
        task = graph["nodes"][0]["task"]
        self.assertIn("finding_<n>.rs", task)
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
        self.assertEqual((spec["language"], spec["test_file"]), ("rust", "src/calc_hpfix_test.rs"))
        build = next(c["graph"] for c in self.runner.calls if c["kind"] == "fix")
        self.assertIn('#[path = "calc_hpfix_test.rs"]', build["nodes"][0]["task"])
        # The ledger row runs the regression test with plain cargo.
        ledger = json.loads((Path(w["worktree"]) / ".hpflow" / "ledger.json").read_text())
        self.assertEqual(ledger["rows"][0]["test_command"], "cargo test -p tiny --lib -- calc::calc_hpfix_test::")
        # The gate closes the bug on the commit of the fix: the repro gives a new result there.
        tree = Path(w["worktree"])
        git(tree, "add", "-A")
        git(tree, "commit", "-q", "-m", "fix clamp")
        code, r = self.hpf("gate", "--ref", git(tree, "rev-parse", "HEAD"), "--repro-timeout", "60")
        self.assertEqual((code, r["verdict"], r["closed"]), (0, "pass", 1), r)

    def test_a_tree_with_other_bytes_and_an_old_time_builds_again(self):
        # The slot holds many trees at one path and keeps the old file times. The build must still see the bytes.
        tree = self.out / "t"
        shutil.copytree(self.repo, tree, ignore=shutil.ignore_patterns(".git"))
        repro = self.out / "r.rs"
        repro.write_text(REPRO)
        target, home = self.out / "cargo", self.out / "home"
        got = rust.run_repro(tree, repro, "src/calc.rs", home, 60, target)
        self.assertEqual(got, {"ok": True, "result": "0"})
        calc = tree / "src" / "calc.rs"
        old = calc.stat().st_mtime - 3600
        calc.write_text(CALC_GOOD)
        os.utime(calc, (old, old))
        got = rust.run_repro(tree, repro, "src/calc.rs", home, 60, target)
        self.assertEqual(got, {"ok": True, "result": "10"})
        # The file is as it was: hpflow takes its repro module out after the run.
        self.assertEqual(calc.read_text(), CALC_GOOD)

    def test_a_panic_and_a_repro_that_does_not_build(self):
        tree = self.out / "t"
        shutil.copytree(self.repo, tree, ignore=shutil.ignore_patterns(".git"))
        target, home = self.out / "cargo", self.out / "home"
        panic = self.out / "p.rs"
        panic.write_text('fn run() -> String { panic!("no \\"value\\" here") }\n')
        self.assertEqual(rust.run_repro(tree, panic, "src/calc.rs", home, 60, target),
                         {"ok": False, "error": "panic", "message": 'no "value" here'})
        broken = self.out / "b.rs"
        broken.write_text("fn run() -> String { missing_function() }\n")
        got = rust.run_repro(tree, broken, "src/calc.rs", home, 60, target)
        self.assertEqual((got["ok"], got["error"], got["before_run"]), (False, "no build", True))
        self.assertIn("missing_function", got["message"])


    def test_a_crate_with_no_lock_file_builds(self):
        tree = self.out / "t"
        shutil.copytree(self.repo, tree, ignore=shutil.ignore_patterns(".git", "Cargo.lock"))
        repro = self.out / "r.rs"
        repro.write_text(REPRO)
        got = rust.run_repro(tree, repro, "src/calc.rs", self.out / "home", 60, self.out / "cargo")
        self.assertEqual(got, {"ok": True, "result": "0"})


class AuditFindingsTest(unittest.TestCase):
    """The bugs that the self-audit of this change confirmed. Each test failed on the first version of rust.py."""

    def test_cfg_predicates_that_hold_only_in_tests(self):
        for attr, want in (("#[cfg(test)]", True), ("#[cfg(all(unix, test))]", True), ("#[cfg(any(test, test))]", True),
                           ("#[cfg(testing)]", False), ("#[cfg(test_utils)]", False), ("#[cfg(not(test))]", False),
                           ("#[cfg(any(test, feature = \"x\"))]", False), ("#[tokio::test(flavor = \"x\")]", True)):
            self.assertEqual(rust._test_attr(attr), want, attr)
        fns = rust.functions_of("#[cfg(testnet)]\nfn connect() {}\n#[cfg(all(unix, test))]\nfn t() {}\n")
        self.assertEqual([(f["function"], f["test"]) for f in fns], [("connect", False), ("t", True)])

    def test_two_items_on_one_line(self):
        src = "fn g() { 1 } fn f(x: i32) -> bool { x < 5 }\n"
        self.assertEqual(rust.function_source(src, "f"), "fn f(x: i32) -> bool { x < 5 }\n")
        mutants, sites = rust.mutant_files(src, "g", 10, 1)
        self.assertEqual((sites, [m["desc"] for m in mutants]), (1, ["line 1: 1 -> 0"]))

    def test_a_stray_closing_bracket_does_not_parse(self):
        self.assertFalse(rust.parses("fn f() {}\n}\n"))
        self.assertEqual(rust.functions_of("fn f() {}\n}\n"), [])

    def test_impl_headers(self):
        def name(text):
            t = rust.lex(text)
            return rust._impl_name(t, 0, len(t) - 2)
        self.assertEqual(name("impl Foo for dyn A + Send {}"), "<A + Send as Foo>")
        self.assertEqual(name("impl X for dyn for<'a> Fn(&'a u8) {}"), "<Fn(u8) as X>")
        fns = rust.functions_of("impl A for B<{ N }> {\n    fn y() {}\n}\nfn z() {}\n")
        self.assertEqual([f["function"] for f in fns], ["<B as A>::y", "z"])

    def test_literals_and_names(self):
        self.assertIn(("lit", "1e+5"), [t[:2] for t in rust.lex("let x = 1e+5 - 2.5E-3;")])
        self.assertIn(("lit", "0x1e"), [t[:2] for t in rust.lex("let x = 0x1e+5;")])
        decomposed = "café"
        self.assertEqual([f["function"] for f in rust.functions_of(f"fn {decomposed}() {{}}\n")], [decomposed])

    def test_toml_literal_names_and_bin_folders(self):
        self.assertEqual(rust.package_name("[package]\nname = 'demo'\n"), "demo")
        with tempfile.TemporaryDirectory() as d:
            crate = Path(d)
            (crate / "src" / "bin" / "my.tool").mkdir(parents=True)
            (crate / "Cargo.toml").write_text("[package]\nname = 'x'\n")
            self.assertEqual(rust.crate_of(crate, "src/bin/my.tool/main.rs"), ("x", crate))
            self.assertEqual(rust.target_args(crate, "src/bin/my.tool/main.rs", crate), ["--bin", "my.tool"])
            self.assertEqual(rust.target_args(crate, "src/bin/one.rs", crate), ["--bin", "one"])

    def test_the_user_environment_and_the_include_path(self):
        env = rust.cargo_env(Path("/t"), {"CARGO_INCREMENTAL": "0"})
        self.assertEqual((env["CARGO_INCREMENTAL"], env["CARGO_TARGET_DIR"]), ("0", str(Path("/t"))))
        self.assertEqual(rust.rust_string('/a/café/"q"\\\n'), '"/a/café/\\"q\\"\\\\\\u{a}"')

    def test_a_module_folder_named_target_is_synced(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d) / "tree"
            (tree / "src" / "target").mkdir(parents=True)
            (tree / "target").mkdir()
            f = tree / "src" / "target" / "mod.rs"
            f.write_text("pub fn a() {}\n")
            (tree / "target" / "out.bin").write_text("x")
            self.assertEqual(rust.sync_times(tree, Path(d) / "cargo"), 1)
            f.write_text("pub fn b() {}\n")
            os.utime(f, (1000, 1000))
            self.assertEqual(rust.sync_times(tree, Path(d) / "cargo"), 1)
            self.assertGreater(f.stat().st_mtime, 1000)

    def test_the_test_filter_names_the_module_path(self):
        for file, want in (("src/calc_hpfix_test.rs", "calc::calc_hpfix_test::"),
                           ("src/lib_hpfix_test.rs", "lib_hpfix_test::"),
                           ("crates/x/src/a/b_hpfix_test.rs", "a::b::b_hpfix_test::"),
                           ("src/a/mod_hpfix_test.rs", "a::mod_hpfix_test::"),
                           ("src/bin/tool_hpfix_test.rs", "tool_hpfix_test::"),
                           ("src/bin/tool/x_hpfix_test.rs", "x::x_hpfix_test::"),
                           ("src/bin/tool/main_hpfix_test.rs", "main_hpfix_test::")):
            self.assertEqual(rust.test_filter(file), want, file)

    def test_the_crate_of_a_deleted_file_runs_its_tests(self):
        from hpflow import fixcheck
        with tempfile.TemporaryDirectory() as d:
            t = Path(d)
            (t / "Cargo.toml").write_text('[package]\nname = "a"\n')
            (t / "src").mkdir()
            problems: List[str] = []
            fixcheck.rust_crate_tests({"rust_test": "false"}, t, ["src/old.rs"], problems)
            self.assertEqual(len(problems), 1)


class FixAuditFindingsTest(unittest.TestCase):
    """The bugs that the audit of the fixes of the self-audit confirmed."""

    def test_names_and_literals(self):
        self.assertTrue(rust._ident_char("·"))
        self.assertEqual([t[1] for t in rust.lex("n - 1usize-1")], ["n", "-", "1usize", "-", "1"])
        self.assertIn("1e+5", [t[1] for t in rust.lex("1e+5")])

    def test_impl_names_of_arrays_and_lifetime_bounds(self):
        self.assertEqual(rust._type_name(rust.lex("[u8; 4]")), "[u8;4]")
        fns = rust.functions_of("impl dyn Tr + 'static {\n    fn f() {}\n}\nimpl Tr for [u8; 8] {\n    fn g() {}\n}\n")
        self.assertEqual([f["function"] for f in fns], ["Tr::f", "<[u8;8] as Tr>::g"])

    def test_a_lib_file_below_src_is_a_module(self):
        self.assertEqual(rust.test_filter("src/a/lib_hpfix_test.rs"), "a::lib::lib_hpfix_test::")

    def test_a_lib_header_with_spaces(self):
        with tempfile.TemporaryDirectory() as d:
            c = Path(d)
            (c / "src").mkdir()
            (c / "Cargo.toml").write_text('[package]\nname = "x"\n\n[ lib ]\npath = "src/core.rs"\n')
            self.assertEqual(rust.target_args(c, "src/core.rs", c), ["--lib"])


if __name__ == "__main__":
    unittest.main()
