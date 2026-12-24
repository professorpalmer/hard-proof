"""Blood support: the function finder, the targets of a Blood range, the runner of the repros, and the whole ladder on a
small real package.

The tests need the Blood compiler (`blood` on PATH) and are skipped when it is not there. The tests of the files that
hpflow cannot read need no compiler. No model call: a fake runner writes the files of the reviewer, the verifiers and
the fix worker.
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
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import blood, briefs, commands, lang, ledger, mutation  # noqa: E402
from hpflow.cli import main  # noqa: E402
from hpflow.common import UsageError  # noqa: E402
from hpflow.runner import Runner  # noqa: E402

BLOOD = shutil.which("blood")
NO_BLOOD = "the Blood compiler (`blood`) is not on PATH"
FIXTURE = Path(__file__).resolve().parent / "fixtures" / "blood_pkg"
SHAPES = "src/shapes.blood"


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout.strip()


class BloodCase(unittest.TestCase):
    """A git repository with the fixture package, and an audit folder."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="hpflow-bl-")
        root = Path(self._tmp.name).resolve()
        self.repo, self.out = root / "repo", root / "audit"
        shutil.copytree(FIXTURE, self.repo)
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "config", "core.autocrlf", "false")
        self.commit()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write(self, rel: str, text: str) -> None:
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(text.encode("utf-8"))

    def edit(self, rel: str, *pairs: tuple) -> None:
        text = (self.repo / rel).read_bytes().decode("utf-8")
        for old, new in pairs:
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        self.write(rel, text)

    def commit(self) -> str:
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "--allow-empty", "-m", "c")
        return git(self.repo, "rev-parse", "HEAD")

    def ctx(self) -> commands.Context:
        return commands.Context(self.out, None)

    def init(self, paths: Any = None) -> Dict[str, Any]:
        return commands.cmd_init(self.ctx(), str(self.repo), "HEAD", paths, sys.executable, None)

    def changed(self, base: str = "HEAD~1", paths: Any = None) -> Dict[str, Any]:
        self.init(paths)
        return commands.cmd_targets(self.ctx(), f"{base}..HEAD", None, None, 150, None)

    def functions(self, rel: str, text: Any = None) -> List[tuple]:
        if text is None:
            text = (self.repo / rel).read_bytes().decode("utf-8")
        return [(f["function"], f["start"], f["end"]) for f in lang.functions_of(rel, text, self.repo)]

    def repro(self, text: str, rel: str = SHAPES, timeout: float = 60) -> Dict[str, Any]:
        snippet = self.repo.parent / "finding_1.blood"
        snippet.write_text(text, encoding="utf-8")
        return blood.run_repro(self.repo, snippet, rel, self.repo.parent / "home", timeout, self.repo)


class NoCompilerTest(BloodCase):
    """These tests need no Blood compiler."""

    def test_the_names_of_the_files(self):
        self.assertEqual(lang.language_of("src/a.blood"), "blood")
        for path in ("package.blood", "sub/workspace.blood"):
            self.assertIsNone(lang.language_of(path), path)
            self.assertIsNone(lang.unread_language(path), path)
        for path in ("src/a_tests.blood", "src/tests.blood", "src/a_spec.blood", "tests/a.blood"):
            self.assertTrue(lang.is_test_path(path), path)
        for path in ("src/a.blood", "src/contests.blood", "src/spec_reader.blood"):
            self.assertFalse(lang.is_test_path(path), path)
        self.assertEqual(blood.test_file_for("src/a.blood"), "src/a_hpfix_tests.blood")
        self.assertEqual(commands.numbered_test_file("src/a_hpfix_tests.blood", 2), "src/a_hpfix_2_tests.blood")
        self.assertTrue(lang.is_test_path("src/a_hpfix_2_tests.blood"))

    def test_the_first_namespace(self):
        for text, want in (("namespace a.b\n", "a.b"), ("\ufeff// namespace x\n\n/// y\nnamespace a.b;\r\nfn f() {}\n", "a.b"),
                           ("namespace a; fn f() {}\n", "a"), ("fn f() {}\nnamespace a\n", None), ("", None)):
            self.assertEqual(blood.namespace_of(text), want, text)

    def test_no_compiler_is_a_row_and_the_gate_fails(self):
        self.edit(SHAPES, ("b.w * b.h", "b.h * b.w"))
        self.write("src/shapes_tests.blood", 'namespace fx.shapes\ntest "t" { assert true }\n')
        self.commit()
        with mock.patch.object(blood, "on_path", side_effect=blood.Unavailable("no `blood` on PATH: install it")):
            got = self.changed()
            self.assertEqual(got["targets"], [])
            [row] = got["skipped"]
            self.assertEqual((row["file"], row["lines"]), (SHAPES, [[12, 12]]))
            self.assertIn("on this machine (Blood): no `blood` on PATH", row["reason"])
            (self.out / "review.json").write_text(json.dumps({"runs": [], "findings": []}), encoding="utf-8")
            self.assertEqual(commands.cmd_gate(self.ctx(), None, 60, False)["verdict"], "fail")
            with self.assertRaises(UsageError) as e:
                commands.cmd_targets(self.ctx(), None, [f"{SHAPES}:clamp"], None, 150, None)
            self.assertIn("no `blood` on PATH", str(e.exception))

    def test_no_compiler_on_the_path(self):
        with mock.patch.dict(os.environ, {"PATH": "/nowhere"}), self.assertRaises(blood.Unavailable) as e:
            blood.on_path()
        self.assertIn("no `blood` on PATH", str(e.exception))

    def test_the_brief_has_no_python_part(self):
        from hpflow import briefs
        for name in ("REVIEW", "REVIEW_FILE", "IMPORT", "VERIFY", "BUILD", "JUDGE"):
            text = lang.of("a.blood").brief(getattr(briefs, name))
            for word in ("Python", ".py`", "docstring", "sys.path"):
                self.assertNotIn(word, text, name)
        for name in ("REVIEW", "VERIFY"):
            self.assertIn("control", lang.of("a.blood").brief(getattr(briefs, name)), name)
        for old, _ in briefs.BLOOD_PARTS:
            texts = [v for v in vars(briefs).values() if isinstance(v, str)] + list(briefs.REVIEW_ARM.values())
            self.assertTrue(any(old in t for t in texts), old)

    def test_the_tokens_of_a_mutant(self):
        text = 'a < b // c < d\n"x < ${f("}", 1 + 2)} $${" r#"y " < z"# \'"\' r#match -> 1.5 0'
        self.assertEqual([t for t, _, _ in blood.lex(text, 0, len(text))],
                         ["a", "<", "b", "r#match", "->", "1.5", "0"])
        with self.assertRaises(ValueError):
            blood.lex('"open', 0, 5)


@unittest.skipIf(BLOOD is None, NO_BLOOD)
class FinderTest(BloodCase):
    def test_names_and_lines(self):
        got = lang.functions_of(SHAPES, (self.repo / SHAPES).read_text(encoding="utf-8"), self.repo)
        self.assertEqual([(f["function"], f["start"], f["end"], f["nth"], f["of"], f["test"]) for f in got], [
            # Two types with one method name. The doc comment and its text `fn area()` belong to the first one.
            ("Box.area", 10, 12, 1, 1, False),
            ("Line.area", 17, 17, 1, 1, False),
            # One name in two namespaces of the file.
            ("hidden", 19, 19, 1, 2, False),
            # The strings of this function hold `fn fake(` and `fn raw(`.
            ("fx.shapes.deep.total", 21, 25, 1, 1, False),
            ("twice", 27, 27, 1, 1, False),
            # The closures are parts of the function.
            ("nest", 29, 35, 1, 1, False),
            # The attribute and the contract are parts of the function.
            ("half", 37, 43, 1, 1, False),
            ("Named", 45, 47, 1, 1, False),
            ("Named_for_Box", 49, 51, 1, 1, False),
            ("clamp", 53, 55, 1, 1, False),
            ("fn in the name of a test", 57, 57, 1, 1, True),
            ("hidden", 61, 61, 2, 2, False)])
        # The read left nothing in the tree.
        self.assertEqual(sorted(p.name for p in self.repo.iterdir()), [".git", "package.blood", "src"])

    def test_two_functions_with_one_name_do_not_parse(self):
        # Blood has no overloads by parameter types: the compiler refuses the second one.
        text = "namespace fx.two\nfn f(x: u64) -> u64 { x }\nfn f(x: str) -> u64 { x.len() }\n"
        self.write("src/two.blood", text)
        self.assertFalse(lang.parses("src/two.blood", text, self.repo))

    def test_other_forms_of_a_name(self):
        text = ("namespace fx.names\nfn r#match(x: u64) -> u64 { x }\nfn   wide  (x: u64) -> u64 { x }\n"
                "pub fn fx.names . far(x: u64) -> u64 { x }\nservice Clock2 {\n    fn at(x: u64) -> u64 { x + 1 }\n}\n"
                "layer Clock2.Test: Clock2 {\n    fn at(x: u64) -> u64 { 5 }\n}\n")
        self.write("src/names.blood", text)
        self.assertEqual(self.functions("src/names.blood"), [
            ("match", 2, 2), ("wide", 3, 3), ("fx.names.far", 4, 4), ("Clock2", 5, 7), ("Clock2.Test", 8, 10)])

    def test_crlf_a_wide_character_and_a_lone_cr(self):
        text = ("namespace fx.crlf\r\n\r\n/// doc \U0001F600\r\nfn a(x: u64) -> u64 {\r\n    // \u00e9 \U0001F600\r\n    x\r\n}\r\n"
                'fn b() -> str { "\U0001F600" } fn c() -> u64 { 1 }\r\n')
        self.write("src/crlf.blood", text)
        self.assertEqual(self.functions("src/crlf.blood"), [("a", 3, 7), ("b", 8, 8), ("c", 8, 8)])
        self.assertEqual(lang.function_source("src/crlf.blood", text, "c", 1, self.repo), "fn c() -> u64 { 1 }\n")
        self.assertEqual(lang.function_source("src/crlf.blood", text, "a", 1, self.repo),
                         "/// doc \U0001F600\nfn a(x: u64) -> u64 {\n    // \u00e9 \U0001F600\n    x\n}\n")
        # git ends no line at a lone carriage return, and the compiler does.
        text = "\ufeffnamespace fx.cr\n// x\r\nfn a(x: u64) -> u64 {\r    x\n}\n"
        self.write("src/cr.blood", text)
        self.assertEqual(self.functions("src/cr.blood"), [("a", 3, 4)])

    def test_an_error_in_the_file_is_no_short_list(self):
        for bad in ("fn broken( {\n", 'fn wrong() -> u64 { "text" }\n', "fn lost() -> u64 { no_such_name(1) }\n"):
            text = "namespace fx.bad\nfn good(x: u64) -> u64 { x }\n" + bad
            self.write("src/bad.blood", text)
            # The compiler leaves a function with a type error out of its list, and gives the others.
            self.assertFalse(lang.parses("src/bad.blood", text, self.repo), bad)
            self.assertEqual(self.functions("src/bad.blood"), [], bad)
            self.assertIsNone(blood.not_loaded(self.repo, "src/bad.blood"), bad)

    def test_the_text_counts_and_not_the_file(self):
        text = "namespace fx.shapes\nfn only() -> u64 { 1 }\n"
        self.assertEqual(self.functions(SHAPES, text), [("only", 2, 2)])


@unittest.skipIf(BLOOD is None, NO_BLOOD)
class TargetsTest(BloodCase):
    def reasons(self, got: Dict[str, Any]) -> Dict[str, str]:
        return {x["file"]: x["reason"] for x in got["skipped"]}

    def test_the_changed_functions(self):
        self.edit(SHAPES, ("l.len * 0", "l.len * 1"), ("zs.len()\n", "zs.len() + 0\n"), ("LIMIT: u64 = 10", "LIMIT: u64 = 11"),
                  ("hidden(1) == 2", "hidden(2) == 3"), ("x + 2", "x + 3"))
        self.write("src/new.blood", "namespace fx.fresh\nfn added() -> u64 { 1 }\n")
        self.write("src/shapes_tests.blood", 'namespace fx.shapes\ntest "t" { assert clamp(1) == 1 }\n')
        self.edit("package.blood", ('name: "fx"', 'name: "fx"\n    version: "0.0.2"'))
        self.commit()
        got = self.changed()
        self.assertEqual(got["targets"], ["src/new.blood:added", f"{SHAPES}:Line.area", f"{SHAPES}:nest", f"{SHAPES}:hidden"])
        self.assertEqual([(x["file"], x["function"], x["reason"]) for x in got["skipped"]], [
            (SHAPES, "fn in the name of a test", "test code"), ("src/shapes_tests.blood", "t", "test file")])
        t = json.loads((self.out / "targets.json").read_text())["targets"][-1]
        self.assertEqual((t["nth"], t["of"], t["lines"]), (2, 2, [61, 61]))

    def test_a_removed_line_a_removed_function_and_a_rename(self):
        self.edit(SHAPES, ("    x / 2\n", "    // half\n    x / 2\n"))
        self.commit()
        self.edit(SHAPES, ("    // half\n", ""), ("pub fn Line.area(l: Line) -> u64 { l.len * 0 }\n", ""), ("fn clamp", "fn limit"))
        self.commit()
        got = self.changed()
        self.assertEqual(got["targets"], [f"{SHAPES}:half", f"{SHAPES}:limit"])
        self.assertEqual([(x["function"], x["reason"]) for x in got["skipped"]], [("Line.area", "removed"), ("clamp", "removed")])

    def test_an_old_package_that_does_not_load_makes_each_function_a_target(self):
        self.write("src/bad.blood", "namespace fx.bad\nfn lost() -> u64 { no_such_name(1) }\n")
        self.write("src/ok.blood", "namespace fx.ok\nfn a() -> u64 {\n    // gone\n    1\n}\nfn b() -> u64 { 2 }\n")
        self.commit()
        (self.repo / "src/bad.blood").unlink()
        self.edit("src/ok.blood", ("    // gone\n", ""))
        self.commit()
        got = self.changed()
        self.assertEqual(got["targets"], ["src/ok.blood:a", "src/ok.blood:b"])
        t = json.loads((self.out / "targets.json").read_text())["targets"][0]
        self.assertIn("before the change does not load", t["source"])

    def test_a_syntax_error_is_a_row(self):
        self.write("src/bad.blood", "namespace fx.bad\nfn broken( {\n")
        self.commit()
        got = self.changed()
        self.assertEqual((got["targets"], self.reasons(got)),
                         ([], {"src/bad.blood": "the file does not parse at the end of the range"}))

    def test_a_package_that_does_not_load_is_a_row(self):
        self.write("src/bad.blood", "namespace fx.bad\nfn lost() -> u64 { no_such_name(1) }\n")
        self.edit(SHAPES, ("l.len * 0", "l.len * 1"))
        self.commit()
        got = self.changed()
        self.assertEqual(got["targets"], [])
        self.assertIn("the Blood package does not load: src/bad.blood, line 2", self.reasons(got)[SHAPES])

    def test_a_file_in_no_package_is_a_row(self):
        self.write("loose/a.blood", "namespace loose\nfn a() -> u64 { 1 }\n")
        git(self.repo, "rm", "-q", "--cached", "package.blood")
        (self.repo / "package.blood").rename(self.repo / "src" / "package.blood")
        self.commit()
        got = self.changed(paths=["src", "loose"])
        self.assertIn("no Blood package (package.blood) holds loose/a.blood", self.reasons(got)["loose/a.blood"])
        with self.assertRaises(UsageError) as e:
            commands.cmd_targets(self.ctx(), None, ["loose/a.blood:a"], None, 150, None)
        self.assertIn("no Blood package", str(e.exception))

    def test_a_compiler_version_that_is_not_installed_is_a_row(self):
        self.edit(SHAPES, ("l.len * 0", "l.len * 1"))
        self.edit("package.blood", ('name: "fx"', 'name: "fx"\n    toolchain: "0.0.999"'))
        self.commit()
        got = self.changed()
        self.assertEqual(got["targets"], [])
        self.assertIn("toolchain 0.0.999 is not installed", self.reasons(got)[SHAPES])

    def test_the_pinned_compiler_runs_when_it_is_installed(self):
        self.edit("package.blood", ('name: "fx"', 'name: "fx"\n    toolchain: "0.0.999"'))
        home = self.repo.parent / "user"
        pinned = home / ".blood" / "toolchains" / "v0.0.999" / "blood"
        pinned.parent.mkdir(parents=True)
        pinned.write_text("#!/bin/sh\nexit 0\n")
        with mock.patch.dict(os.environ, {"HOME": str(home)}):
            self.assertEqual(blood.compiler(self.repo), str(pinned))
        # A pin that the compiler refuses is no reason to use another version.
        self.edit("package.blood", ("0.0.999", "0.0.1"))
        with self.assertRaises(blood.NotLoaded) as e:
            blood.compiler(self.repo)
        self.assertIn("older than the minimum", str(e.exception))

    def test_named_functions_and_files(self):
        self.init()
        got = commands.cmd_targets(self.ctx(), None, [f"{SHAPES}:Box.area", f"{SHAPES}:fx.shapes.deep.total"], None, 150, None)
        self.assertEqual(got["targets"], [f"{SHAPES}:Box.area", f"{SHAPES}:fx.shapes.deep.total"])
        got = commands.cmd_targets(self.ctx(), None, None, [SHAPES], 150, None)
        self.assertEqual(len(got["targets"]), 11)
        with self.assertRaises(UsageError):
            commands.cmd_targets(self.ctx(), None, [f"{SHAPES}:fake"], None, 150, None)
        # The probe ran in the slot. The snapshot has only the files of the commit.
        self.assertEqual(sorted(p.name for p in (self.out / "snapshot").iterdir()), ["package.blood", "src"])

    def test_the_paths_of_a_workspace(self):
        self.write("workspace.blood", 'Workspace { members: [".", "lib"] }\n')
        self.write("lib/package.blood", 'Package {\n    name: "lib"\n    src: "."\n}\n')
        self.write("lib/lib.blood", "namespace lib\npub fn one() -> u64 { 1 }\n")
        self.write("web/index.html", "x\n")
        self.commit()
        audit = self.init(["src"])["audit"]
        self.assertEqual((audit["review_paths"], audit["paths"]),
                         (["src"], ["src", "lib", "package.blood", "workspace.blood"]))
        got = commands.cmd_targets(self.ctx(), None, ["src/shapes.blood:clamp"], None, 150, None)
        self.assertEqual(got["targets"], [f"{SHAPES}:clamp"])


@unittest.skipIf(BLOOD is None, NO_BLOOD)
class ReproTest(BloodCase):
    def test_a_repro_calls_a_private_function(self):
        before = {p: p.read_bytes() for p in self.repo.rglob("*") if p.is_file() and ".git" not in p.parts}
        self.assertEqual(self.repro('fn hpf_run() -> str { "${hidden(1)} \\"q\\"\\n\u00e9" }\n'), {"ok": True, "result": '2 "q"\n\u00e9'})
        # A namespace line of the repro selects the other namespace of the file.
        self.assertEqual(self.repro('// c\nnamespace fx.other\nfn hpf_run() -> str { "${hidden(1)}" }\n'),
                         {"ok": True, "result": "3"})
        self.assertEqual({p: p.read_bytes() for p in self.repo.rglob("*") if p.is_file() and ".git" not in p.parts}, before)
        self.assertFalse((self.repo / ".blood").exists())

    def test_other_ends_of_a_repro(self):
        got = self.repro('fn hpf_run() -> str {\n    let v: Vec<u64> = []\n    "${v[3]}"\n}\n')
        # Blood cannot catch a trap, so it is a result. The text has no line and no address, which other edits change.
        self.assertEqual((got["ok"], got["result"]), (True, "trap: bounds_check"))
        got = self.repro("fn hpf_run() -> str { gone(1) }\n")
        self.assertEqual((got["ok"], got["error"], got["before_run"]), (False, "no build", True))
        self.assertIn("gone", got["message"])
        got = self.repro('fn hpf_run() -> str {\n    let i: u64 = 0\n    while i < 1000000000000 { i = i + hidden(0) }\n    "$i"\n}\n',
                         timeout=2)
        self.assertEqual(got["error"], "time limit")
        # A test file with an error of its own does not stop a repro.
        self.write("src/shapes_tests.blood", 'namespace fx.shapes\ntest "bad" { let x: u64 = "a" }\n')
        self.assertEqual(self.repro(lang.of(SHAPES).probe_snippet(SHAPES, "")), {"ok": True, "result": "loaded"})

    def test_a_worker_runs_a_repro_with_the_script_of_its_folder(self):
        self.init()
        folder = self.out / "runs" / "1"
        commands.prepare_folder(self.ctx(), folder)
        (folder / "finding_1.blood").write_text('fn hpf_run() -> str { "${hidden(1)}" }\n', encoding="utf-8")
        (folder / "finding_2.blood").write_text("fn hpf_run() -> str { gone(1) }\n", encoding="utf-8")
        before = sorted((folder / "project").rglob("*"))
        run = [sys.executable, str(folder / briefs.BLOOD_RUN)]
        for file in (SHAPES, "project/" + SHAPES):  # From each current folder.
            got = subprocess.run([*run, file, "finding_1.blood"], cwd=self.repo, capture_output=True, text=True)
            self.assertEqual((got.returncode, got.stdout.strip()), (0, "2"), got.stderr)
        got = subprocess.run([*run, SHAPES, "finding_2.blood"], cwd=folder, capture_output=True, text=True)
        self.assertEqual(got.returncode, 1)
        self.assertIn("gone", got.stdout)
        self.assertEqual(sorted((folder / "project").rglob("*")), before)

    def test_a_repro_has_the_home_of_the_audit_and_services(self):
        home = str(self.repo.parent / "home")
        got = self.repro('fn hpf_run() -> str needs { std.sys.Env } { std.sys.Env.var("HOME") ?? "none" }\n')
        self.assertEqual(got, {"ok": True, "result": home})
        # A package that declares no capabilities: the runner itself needs none.
        self.edit("package.blood", ('name: "fx"', 'name: "fx"\n    caps: []'))
        self.assertEqual(self.repro('fn hpf_run() -> str { "${hidden(1)}" }\n'), {"ok": True, "result": "2"})

    def test_other_bytes_with_the_old_time_build_again(self):
        path = self.repo / SHAPES
        run = 'fn hpf_run() -> str { "${hidden(1)}" }\n'
        self.assertEqual(self.repro(run)["result"], "2")
        old = path.stat()
        self.edit(SHAPES, ("x + 1", "x + 7"))
        os.utime(path, ns=(old.st_atime_ns, old.st_mtime_ns))
        self.assertEqual(self.repro(run)["result"], "8")

    def test_c_files_that_git_does_not_track_come_from_the_repository(self):
        self.write("package.blood", 'Package {\n    name: "fx"\n    ffi: Ffi {\n        symbols: ["fx_two"]\n'
                                    '        common: Link { c_sources: ["vendor/two.c"] }\n    }\n}\n')
        self.write("src/c.blood", 'namespace fx.c\npub extern service Native {\n    fn two() -> i32 = "fx_two"\n}\n'
                                  "fn two() -> i32 needs { Native } { Native.two() }\n")
        self.write(".gitignore", "/vendor/\n")
        self.commit()
        self.edit("src/c.blood", ("{ Native.two() }", "{ Native.two() + 0 }"))
        self.commit()
        got = self.changed()
        self.assertEqual(got["targets"], [])
        self.assertIn("the repository does not have vendor/two.c", self.reasons_of(got))
        self.write("vendor/two.h", "int fx_two(void);\n")
        self.write("vendor/two.c", '#include "two.h"\nint fx_two(void) { return 2; }\n')
        got = commands.cmd_targets(self.ctx(), "HEAD~1..HEAD", None, None, 150, None)
        self.assertEqual((got["targets"], got["skipped"]), (["src/c.blood:two"], []))
        self.assertFalse((self.out / "src" / "vendor").exists())

    def reasons_of(self, got: Dict[str, Any]) -> str:
        return " ".join(x["reason"] for x in got["skipped"])


REPRO = 'fn hpf_run() -> str { "${clamp(50)}" }\n'
BAD = ("if x > LIMIT { LIMIT } else { x }", "if x > LIMIT { 0 } else { x }")
NEW_TEST = '''namespace fx.shapes

test "clamp above the limit gives the limit" {
    assert clamp(50) == 10
    assert clamp(11) == 10
}

test "clamp below the limit gives the value" {
    assert clamp(5) == 5
}
'''


class BloodRunner(Runner):
    """Writes the files of a Blood reviewer, verifier and fix worker."""

    def __init__(self) -> None:
        self.calls: List[Dict[str, Any]] = []
        self.lock = threading.Lock()

    def run(self, graph: Dict[str, Any], folder: Path) -> Dict[str, Any]:
        steps = [{"node": "work", "ok": True, "verdict": "PASS"}]
        if graph["entry"] == "build":
            kind = "fix"
            path = folder / SHAPES
            path.write_text(path.read_text().replace(BAD[1], BAD[0]))
            (folder / "src" / "shapes_hpfix_tests.blood").write_text(NEW_TEST)
            steps = [{"node": "build", "ok": True, "verdict": "PASS"}, {"node": "check", "ok": True},
                     {"node": "review", "ok": True, "verdict": "PASS"}]
        elif (folder / "claims.json").exists():
            kind = "verify"
            claims = json.loads((folder / "claims.json").read_text())
            assert (folder / "claim_1.blood").exists(), sorted(p.name for p in folder.iterdir())
            (folder / "verdicts.json").write_text(json.dumps([
                {"k": c["k"], "verdict": "real", "duplicate_of": None, "what_goes_wrong": "clamp gives 0 above the limit",
                 "caller": f"{SHAPES}:54", "fix_idea": "return LIMIT"} for c in claims]))
        else:
            kind = "review"
            (folder / "findings.json").write_text(json.dumps([
                {"n": 1, "claim": "clamp gives 0 for a value above the limit", "expected": "10", "confidence": "high"}]))
            (folder / "finding_1.blood").write_text(REPRO)
        with self.lock:
            self.calls.append({"kind": kind, "graph": graph, "folder": str(folder)})
        return {"status": "done", "steps": steps, "jobs": ["j"], "cost_usd": 0.0, "seconds": 1}


@unittest.skipIf(BLOOD is None, NO_BLOOD)
class LadderTest(BloodCase):
    def test_mutants(self):
        text = (self.repo / SHAPES).read_text(encoding="utf-8")
        mutants, sites = blood.mutant_files(self.repo, SHAPES, text, "clamp", 8, 1)
        self.assertEqual((sites, [m["desc"] for m in mutants]), (2, ["line 54: > -> <=", "line 54: > -> >="]))
        # The number in the attribute is before the name, and no site.
        mutants, _ = blood.mutant_files(self.repo, SHAPES, text, "half", 8, 1)
        self.assertEqual({m["desc"].split(":")[0] for m in mutants}, {"line 39", "line 40", "line 42"})
        with self.assertRaises(ValueError):
            blood.mutant_files(self.repo, SHAPES, text, "gone", 8, 1)

    def test_review_verify_fix_and_gate(self):
        self.edit(SHAPES, BAD)
        self.commit()
        runner = BloodRunner()

        def hpf(*args: str) -> tuple:
            buf = io.StringIO()
            with redirect_stdout(buf):
                code = main([*args, "--out", str(self.out)], runner=runner)
            return code, json.loads(buf.getvalue())

        self.assertEqual(hpf("init", "--repo", str(self.repo), "--ref", "HEAD", "--python", sys.executable)[0], 0)
        self.assertEqual(hpf("targets", "--changed", "HEAD~1..HEAD")[1]["targets"], [f"{SHAPES}:clamp"])
        code, r = hpf("review", "--repro-timeout", "60")
        self.assertEqual(code, 0, r)
        f = json.loads((self.out / "review.json").read_text())["findings"][0]
        self.assertEqual((f["grade"], f["result"], Path(f["repro"]).suffix), (1, "0", ".blood"), f)
        task = next(c["graph"] for c in runner.calls if c["kind"] == "review")["nodes"][0]["task"]
        self.assertIn("finding_<n>.blood", task)
        self.assertNotIn("finding_<n>.py", task)
        code, r = hpf("verify")
        self.assertEqual(code, 0, r)
        code, r = hpf("gate")
        self.assertEqual((code, r["verdict"], len(r["open"])), (1, "fail", 1), r)
        code, r = hpf("fix", "--mutants", "4")
        self.assertEqual(code, 0, r)
        w = r["worktrees"][0]
        self.assertEqual((w["check"], w["judge"]), ("accept", "PASS"), w)
        self.assertNotEqual(w["test_strength"]["red_exit_code"], 0)
        self.assertGreaterEqual(w["test_strength"]["functions"][0]["killed"], 1, w["test_strength"])
        tree = Path(w["worktree"])
        row = json.loads((tree / ".hpflow" / "ledger.json").read_text())["rows"][0]
        self.assertIn("-m hpflow.blood test --repo . src/shapes.blood src/shapes_hpfix_tests.blood", row["test_command"])
        git(tree, "add", "-A")
        git(tree, "commit", "-q", "-m", "fix clamp")
        head = git(tree, "rev-parse", "HEAD")
        # The ledger reads the function from the tree and from the commit, also when the repository has another state.
        self.assertTrue(ledger.cmd_status(tree)["ok"])
        self.write(SHAPES, "namespace fx.shapes\n")
        self.assertEqual(ledger.gate_check(ledger.commit_reader(self.repo, head))["failing"], [])
        code, r = hpf("gate", "--ref", head, "--repro-timeout", "60")
        self.assertEqual((code, r["verdict"], r["closed"]), (0, "pass", 1), r)

    def test_the_exit_codes_of_the_test_command(self):
        def run(*args: str) -> int:
            with redirect_stdout(io.StringIO()) as out:
                code = blood.test(self.repo, self.repo, SHAPES, args, False, False, 300)
            self.text = out.getvalue()
            return code

        path = "src/shapes_hpfix_tests.blood"
        self.write(path, NEW_TEST)
        self.assertEqual(run(path), 0, "")
        self.write(path, NEW_TEST.replace("== 5", "== 6"))
        self.assertEqual(run(path), 1)
        self.assertIn("below the limit", self.text)
        self.write(path, NEW_TEST.replace("clamp(5)", "gone(5)"))
        self.assertEqual(run(path), blood.BUILD_FAILED)
        self.write(path, "namespace fx.shapes\n")
        self.assertEqual(run(path), blood.NO_TESTS)

    def test_the_kill_check(self):
        self.write("src/shapes_hpfix_tests.blood", NEW_TEST)
        command = (f"{sys.executable} -c \"import sys; sys.path.insert(0, {str(Path(blood.__file__).parents[1])!r}); "
                   f"from hpflow.blood import main; sys.exit(main(['test', '{SHAPES}', 'src/shapes_hpfix_tests.blood']))\"")
        r = mutation.kill_check(self.repo, SHAPES, "clamp", command, limit=8, timeout=300, repo=Path("/nowhere"))
        # `x >= LIMIT` gives the same results, so one mutant survives.
        self.assertEqual((r.get("error"), r["mutants"], r["killed"], r["survivors"]), (None, 2, 1, ["line 54: > -> >="]))


if __name__ == "__main__":
    unittest.main()
