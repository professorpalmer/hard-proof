"""Regression tests for the faults that the self-audit of the Language interface and of TypeScript confirmed.

The TypeScript tests need node and the `typescript` package (HPFLOW_TEST_NODE_MODULES, as in test_typescript.py).
"""
from __future__ import annotations

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import briefs, commands, fixcheck, lang, ledger, rust, ts  # noqa: E402
from hpflow.common import shell_quote, write_json  # noqa: E402

DEPS = os.environ.get("HPFLOW_TEST_NODE_MODULES")
HAVE_TS = bool(DEPS and shutil.which("node") and (Path(DEPS) / "typescript" / "package.json").is_file())
TS_DIR = Path(DEPS or ".") / "typescript"


class TestFileNameTest(unittest.TestCase):
    def test_a_numbered_name_stays_a_test_file_of_its_language(self):
        self.assertEqual(commands.numbered_test_file("src/a.tsx.hpfix.test.tsx", 2), "src/a.tsx.hpfix_2.test.tsx")
        self.assertEqual(commands.numbered_test_file("src/a.ts.hpfix.test.ts", 3), "src/a.ts.hpfix_3.test.ts")
        self.assertEqual(commands.numbered_test_file("tests/test_hpfix_pkg_m.py", 2), "tests/test_hpfix_pkg_m_2.py")
        self.assertEqual(commands.numbered_test_file("src/a_hpfix_test.rs", 2), "src/a_hpfix_test_2.rs")

    def test_two_files_with_one_stem_get_two_test_files(self):
        self.assertEqual(ts.test_file_for("src/util.ts"), "src/util.ts.hpfix.test.ts")
        self.assertEqual(ts.test_file_for("src/util.js"), "src/util.js.hpfix.test.ts")
        self.assertEqual(ts.test_file_for("src/App.jsx"), "src/App.jsx.hpfix.test.tsx")


class StagedVerifyTest(unittest.TestCase):
    def test_a_stray_real_verdict_does_not_start_the_later_verifiers(self):
        class Runner:
            calls = 0

            def run(self, graph, folder):
                Runner.calls += 1
                # A stray entry for claim 2: the group has one claim only.
                v = [{"k": 1, "verdict": "intended"}, {"k": 2, "verdict": "real"}, {"k": True, "verdict": "real"}]
                (folder / "verdicts.json").write_text(json.dumps(v))
                return {"status": "done"}

        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            write_json(out / "audit.json", {"commit": "c0", "repo": str(out / "repo"), "python": sys.executable})
            (out / "snapshot").mkdir()
            (out / "r.py").write_text("def run():\n    return '1'\n", encoding="utf-8")
            write_json(out / "review.json", {"group": "function", "findings": [
                {"id": "100-1", "run": "100", "n": 1, "target": "t", "file": "a.py", "function": "f",
                 "claim": "c", "expected": "2", "result": "'1'", "grade": 1, "repro": str(out / "r.py")}]})
            r = commands.cmd_verify(commands.Context(out, Runner()), None)
        self.assertEqual((Runner.calls, r["classes"]), (1, {"by_design": 1}))


class LedgerTest(unittest.TestCase):
    def test_a_file_in_a_declared_encoding_gets_its_ledger_row(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            (tree / "m.py").write_bytes(b"# -*- coding: latin-1 -*-\ndef f():\n    return '\xe9'\n")
            audit = {"commit": "a" * 40, "repo": d, "test_cmd": "{python} -m pytest {tests}"}
            r = {"file": "m.py", "test_file": "tests/test_m.py", "base": "b" * 40, "finished": "2026-01-01T00:00:00Z"}
            rows = commands.ledger_rows(audit, r, [{"id": "b1", "file": "m.py", "function": "f"}], tree)
        self.assertEqual([x["id"] for x in rows], [f"{'a' * 12}-b1"])
        self.assertIsNotNone(rows[0]["source_hash"])

    def test_the_typescript_ledger_command_runs_with_the_include_of_hpflow(self):
        command = ts.ledger_command("src/calc.ts", "src/calc.ts.hpfix.test.ts")
        self.assertEqual(command, "{hpflow_python} -m hpflow.ts test --repo . src/calc.ts src/calc.ts.hpfix.test.ts")

    def test_the_ledger_puts_its_own_python_in_place_of_hpflow_python(self):
        with tempfile.TemporaryDirectory() as d:
            repo = Path(d)
            out = repo / "out.txt"
            row = {"id": "x", "function": "a.py:f", "test_command": "{hpflow_python} -c \"open('out.txt','w').write('ok')\"",
                   "status": "holds"}
            write_json(repo / ".hpflow" / "ledger.json", {"version": ledger.VERSION, "rows": [row]})
            ledger.cmd_run(repo, False, sys.executable, timeout=60)
            self.assertEqual(out.read_text(), "ok")


class UnreadFileTest(unittest.TestCase):
    def test_a_declaration_file_holds_no_code_and_is_no_parse_failure(self):
        self.assertTrue(lang.parses("types.d.ts", "export type T = number;\n"))
        self.assertEqual(lang.functions_of("types.d.ts", "export declare function f(): void;\n"), [])
        self.assertIsNone(lang.function_source("types.d.ts", "export declare function f(): void;\n", "f"))
        # A name with no suffix is still read as Python.
        self.assertFalse(lang.parses("bin/tool", "def (:\n"))
        self.assertIs(lang.reader("bin/tool"), lang.named("python"))
        self.assertIsNone(lang.reader("svc/main.go"))

    def test_an_upper_case_suffix_is_a_source_of_its_language(self):
        self.assertTrue(lang.named("python").is_source("pkg/Mod.PY"))
        self.assertTrue(lang.named("rust").is_source("src/Lib.RS"))
        self.assertTrue(lang.named("typescript").is_source("src/App.TSX"))
        self.assertFalse(lang.named("typescript").is_source("src/types.D.TS"))


class TypeScriptEnvTest(unittest.TestCase):
    def test_a_typescript_folder_with_no_package_is_unavailable(self):
        old = os.environ.get("HPFLOW_TYPESCRIPT")
        try:
            with tempfile.TemporaryDirectory() as d:
                os.environ["HPFLOW_TYPESCRIPT"] = str(Path(d) / "does-not-exist")
                with self.assertRaises(ts.Unavailable):
                    ts.find_typescript(Path(d), "src/a.ts")
        finally:
            if old is None:
                os.environ.pop("HPFLOW_TYPESCRIPT", None)
            else:
                os.environ["HPFLOW_TYPESCRIPT"] = old


class SuiteTest(unittest.TestCase):
    def test_a_deleted_typescript_file_runs_the_whole_package(self):
        # A command that records its arguments and fails, in each shell (sh and cmd.exe).
        record = "import sys; open('args.txt', 'w').write(' '.join(sys.argv[1:])); sys.exit(1)"
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            spec = {"ts_test": f'{shell_quote(sys.executable)} -c "{record}"', "file": "src/a.ts"}
            problems, _ = lang.named("typescript").suite_problems(spec, tree, ["src/a.ts"], None, None)
            args = (tree / "args.txt").read_text()
        self.assertEqual((len(problems), args), (1, "--all src/a.ts"))

    def test_a_helper_of_the_tests_folder_runs_the_tests_that_import_it(self):
        with tempfile.TemporaryDirectory() as d:
            t = Path(d)
            (t / "tests").mkdir()
            (t / "tests" / "helpers.py").write_text("")
            (t / "tests" / "test_x.py").write_text("import helpers\n")
            (t / "tests" / "test_helpers.py").write_text("")
            (t / "tests" / "test_other.py").write_text("import os\n")
            calls = []

            class Done:
                returncode, stdout, stderr = 0, "", ""

            def run_tests(spec, tree, batch, timeout):
                calls.append(list(batch))
                return Done()

            lang.named("python").suite_problems({}, t, ["tests/helpers.py"], None, run_tests)
        self.assertEqual(calls, [["tests/test_helpers.py", "tests/test_x.py"]])


class RustTest(unittest.TestCase):
    def test_a_crlf_file_that_declares_the_test_module_gets_no_second_line(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            (tree / "src").mkdir()
            line = rust.module_line("src/a.rs", "src/a_hpfix_test.rs")
            (tree / "src/a.rs").write_text("fn f() {}\n\n" + line, encoding="utf-8")
            old = {"src/a.rs": ("fn f() {}\n\n" + line).replace("\n", "\r\n")}
            lang.named("rust").keep_test_link({"file": "src/a.rs", "test_file": "src/a_hpfix_test.rs"}, tree, old)
        self.assertEqual(old["src/a.rs"].count("mod a_hpfix_test;"), 1)

    def test_a_file_that_ends_in_a_macro_name_does_not_hang(self):
        self.assertIsInstance(rust.parses("fn a() {}\nmacro_rules! name"), bool)
        self.assertEqual([f["function"] for f in rust.functions_of("fn a() {}\nmacro_rules! name")], ["a"])

    def test_an_operator_at_a_crlf_line_end_is_a_site(self):
        text = "fn f(a: bool, b: bool) -> bool {\n    a &&\n    b\n}\n"
        _, lf = rust.mutant_files(text, "f", 10, 1)
        _, crlf = rust.mutant_files(text.replace("\n", "\r\n"), "f", 10, 1)
        self.assertEqual((lf, crlf), (1, 1))


class Round2Test(unittest.TestCase):
    """The faults that the audit of the round 1 fixes confirmed."""

    def test_a_duplicate_of_true_is_no_claim_number(self):
        class Runner:
            def run(self, graph, folder):
                v = [{"k": 1, "verdict": "real"}, {"k": 2, "verdict": "real", "duplicate_of": True}]
                (folder / "verdicts.json").write_text(json.dumps(v))
                return {"status": "done"}

        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            write_json(out / "audit.json", {"commit": "c0", "repo": str(out / "repo"), "python": sys.executable})
            (out / "snapshot").mkdir()
            (out / "r.py").write_text("def run():\n    return '1'\n", encoding="utf-8")
            findings = [{"id": f"100-{k}", "run": "100", "n": k, "target": "t", "file": "a.py", "function": "f",
                         "claim": "c", "expected": "2", "result": "'1'", "grade": 1, "repro": str(out / "r.py")}
                        for k in (1, 2)]
            write_json(out / "review.json", {"group": "function", "findings": findings})
            commands.cmd_verify(commands.Context(out, Runner()), None)
            rows = json.loads((out / "verify.json").read_text())["claims"]
        self.assertEqual([r["duplicate_of"] for r in rows], [None, None])

    def test_the_ledger_row_of_a_file_in_a_declared_encoding_holds(self):
        with tempfile.TemporaryDirectory() as d:
            tree = Path(d)
            (tree / "m.py").write_bytes(b"# -*- coding: latin-1 -*-\ndef f():\n    return '\xe9'\n")
            audit = {"commit": "a" * 40, "repo": d, "test_cmd": "{python} -m pytest {tests}"}
            r = {"file": "m.py", "test_file": "tests/test_m.py", "base": "b" * 40, "finished": "2026-01-01T00:00:00Z"}
            row = commands.ledger_rows(audit, r, [{"id": "b1", "file": "m.py", "function": "f"}], tree)[0]
            self.assertEqual(ledger.current_hash(row, ledger.tree_reader(tree)), row["source_hash"])

    def test_a_test_beside_a_module_of_a_testing_folder_is_found(self):
        with tempfile.TemporaryDirectory() as d:
            t = Path(d)
            (t / "testing").mkdir()
            (t / "testing" / "util.py").write_text("")
            (t / "testing" / "test_util.py").write_text("def test_x():\n    pass\n")
            found = fixcheck.related_tests({}, t, "testing/util.py", t / "tests" / "test_new.py")
        self.assertEqual([p.relative_to(t).as_posix() for p in found], ["testing/test_util.py"])

    def test_a_const_argument_with_a_greater_than_keeps_the_type_name(self):
        src = ("struct Bar<const N: bool>;\nimpl Bar<{ A > B }> { fn m(&self) {} }\n"
               "trait Foo { fn m(&self); }\nimpl Foo for Bar<{ A > B }> { fn m(&self) {} }\n")
        self.assertEqual([f["function"] for f in rust.functions_of(src)], ["Bar::m", "<Bar as Foo>::m"])

    def test_a_braced_array_length_stays_in_the_type_name(self):
        src = "trait Tr { fn g(); }\nimpl Tr for [u8; {N}] { fn g() {} }\nimpl Tr for [u8; {M}] { fn g() {} }\n"
        self.assertEqual([f["function"] for f in rust.functions_of(src)], ["<[u8;{N}] as Tr>::g", "<[u8;{M}] as Tr>::g"])

    def test_each_array_length_gives_its_own_name(self):
        lengths = ["2 * 3", "23", "N - 1", "4 + 1", "{N}"]
        src = "trait Tr { fn g(); }\n" + "".join(f"impl Tr for [u8; {n}] {{ fn g() {{}} }}\n" for n in lengths)
        src += "impl Tr for [[u8; 2]; 3] { fn g() {} }\nimpl Tr for ([u8; 2], u8) { fn g() {} }\n"
        self.assertEqual([f["function"] for f in rust.functions_of(src)],
                         ["<[u8;2*3] as Tr>::g", "<[u8;23] as Tr>::g", "<[u8;N-1] as Tr>::g", "<[u8;4+1] as Tr>::g",
                          "<[u8;{N}] as Tr>::g", "<[[u8;2];3] as Tr>::g", "<([u8;2],u8) as Tr>::g"])

    def test_a_qualified_path_keeps_its_type_and_trait(self):
        src = ("trait Foo { fn f(); }\nimpl Foo for <A as Tr>::X { fn f() {} }\nimpl Foo for <B as Tr>::X { fn f() {} }\n"
               "impl Foo for <Vec<T> as Tr<u8>>::X { fn f() {} }\nimpl<T> Foo for Vec<T> { fn f() {} }\n")
        self.assertEqual([f["function"] for f in rust.functions_of(src)],
                         ["<<A as Tr>::X as Foo>::f", "<<B as Tr>::X as Foo>::f", "<<Vec<T> as Tr<u8>>::X as Foo>::f",
                          "<Vec as Foo>::f"])

    def test_a_turbofish_is_no_qualified_path_and_a_length_keeps_as(self):
        src = "impl Foo::<A> { fn m() {} }\ntrait Tr { fn g(); }\nimpl Tr for [u8; <A as B>::N] { fn g() {} }\n"
        self.assertEqual([f["function"] for f in rust.functions_of(src)], ["Foo::m", "<[u8;<A as B>::N] as Tr>::g"])

    def test_two_kept_words_keep_a_space(self):
        src = ("trait A { fn f(); }\nimpl A for <dyn Tr as Q>::X { fn f() {} }\nimpl A for <&mut T as Q>::X { fn f() {} }\n"
               "impl A for <&'a T as Q>::X { fn f() {} }\nimpl A for [u8; N as usize] { fn f() {} }\n")
        self.assertEqual([f["function"] for f in rust.functions_of(src)],
                         ["<<dyn Tr as Q>::X as A>::f", "<<&mut T as Q>::X as A>::f", "<<&'a T as Q>::X as A>::f",
                          "<[u8;N as usize] as A>::f"])

    def test_two_words_of_a_type_keep_a_space(self):
        src = 'trait Tr { fn m(); }\nimpl Tr for extern fn() { fn m() {} }\nimpl Tr for extern "C" fn() { fn m() {} }\n'
        self.assertEqual([f["function"] for f in rust.functions_of(src)],
                         ["<extern fn() as Tr>::m", '<extern "C" fn() as Tr>::m'])

    def test_a_qualified_path_after_mut_and_a_higher_ranked_bound(self):
        src = ("trait Tr { fn m(); }\nimpl Tr for &mut <A as Tr>::X { fn m() {} }\nimpl Tr for *const <B as Tr>::X { fn m() {} }\n"
               "impl dyn for<'a> Fn(&'a u8) { fn k() {} }\nimpl Tr for <A as Q>::X { fn m() {} }\n"
               "impl<T> Tr for dyn for<'a> Fn(&'a T) { fn m() {} }\n")
        self.assertEqual([f["function"] for f in rust.functions_of(src)],
                         ["<<A as Tr>::X as Tr>::m", "<<B as Tr>::X as Tr>::m", "Fn(u8)::k", "<<A as Q>::X as Tr>::m",
                          "<Fn(T) as Tr>::m"])

    def test_a_braced_greater_than_in_the_impl_generics(self):
        src = ("struct X<T>(T);\nimpl<T: Tr<{ N > 1 }>> X<T> { fn f() {} }\n"
               "trait Q { fn g(); }\nimpl<T> Q for Y<{ N > 1 }, T> { fn g() {} }\n")
        self.assertEqual([f["function"] for f in rust.functions_of(src)], ["X::f", "<Y as Q>::g"])

    def test_the_bars_of_a_closure_are_no_operator(self):
        text = "fn f(a: bool) -> i32 {\n    let c = || 1;\n    let d = move || 2;\n    if a || a { 0 } else { c() }\n}\n"
        descs = [m["desc"] for m in rust.mutant_files(text, "f", 20, 1)[0]]
        self.assertEqual([x for x in descs if "||" in x], ["line 4: || -> &&"])


class BriefTest(unittest.TestCase):
    def test_no_brief_of_rust_or_typescript_names_a_docstring(self):
        texts = [v for k, v in vars(briefs).items() if k.isupper() and isinstance(v, str)]
        for name in ("rust", "typescript"):
            for text in texts:
                self.assertNotIn("docstring", lang.named(name).brief(text), name)


class GradeReasonTest(unittest.TestCase):
    def test_a_repro_that_cannot_run_names_the_cause(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp).resolve()
            ctx = commands.Context(out, None)
            (ctx.src / "tool").mkdir(parents=True)
            (ctx.src / "tool" / "helper.cjs").write_text("function f() { return 1; }\n")
            snippet = out / "r.ts"
            snippet.write_text("export function run() { return 1; }\n")
            with mock.patch.dict(os.environ, {"HPFLOW_TYPESCRIPT": str(out / "none")}):
                got = commands.repro_grade(ctx, snippet, sys.executable, 60, "", file="tool/helper.cjs")
        self.assertEqual((got["grade"], got["reason"]),
                         (0, f"tool/helper.cjs: HPFLOW_TYPESCRIPT is {out / 'none'}, a folder with no typescript package"))


@unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript is not set")
class HelperTest(unittest.TestCase):
    def test_a_function_of_a_dotted_namespace_is_found(self):
        text = "namespace A.B {\n  export function deep(): number { return 1; }\n}\nnamespace C { function f() {} }\n"
        self.assertEqual([f["function"] for f in ts.functions_of(text, "a.ts", TS_DIR)], ["A.B.deep", "C.f"])
        self.assertIn("deep", ts.function_source(text, "a.ts", "A.B.deep", 1, TS_DIR))

    def test_a_renamed_export_leaves_the_local_name_private(self):
        line = ts.export_line("function a() {}\nfunction c() {}\nexport { a as b, c };\n", "m.ts", TS_DIR)
        self.assertEqual(line, "\nexport { a as __hpflow_a };\n")

    def test_each_mutant_parses(self):
        mutants, sites = ts.mutant_files("function f(a, b) {\n  return a-+b;\n}\n", "a.ts", "f", 10, 0, 1, TS_DIR)
        self.assertTrue(all(ts.parses(m["source"], "a.ts", TS_DIR) for m in mutants))
        self.assertEqual([(m["desc"], m["source"].splitlines()[1]) for m in mutants],
                         [("line 2: - -> +", "  return a+ +b;")])
        self.assertEqual(sites, 1)
        mutants, sites = ts.mutant_files("function f(a, b) {\n  return a - b;\n}\n", "a.ts", "f", 10, 0, 1, TS_DIR)
        self.assertEqual(sites, 1)

    def test_a_number_name_is_the_name_in_the_source(self):
        text = "class A {\n  0x10() { return 1; }\n}\n"
        self.assertEqual([f["function"] for f in ts.functions_of(text, "a.ts", TS_DIR)], ["A.0x10"])
        self.assertIn("return 1", ts.function_source(text, "a.ts", "A.0x10", 1, TS_DIR))

    def test_each_name_of_a_destructured_constant_gets_an_export(self):
        text = "const { a, b: [c, , d], ...r } = obj;\nconst [e = 1] = arr;\nexport function f() { return a; }\n"
        self.assertEqual(ts.export_line(text, "m.ts", TS_DIR),
                         "\nexport { a as __hpflow_a, c as __hpflow_c, d as __hpflow_d, r as __hpflow_r, "
                         "e as __hpflow_e };\n")

    def test_a_type_only_export_leaves_the_value_private(self):
        text = "class A {}\nclass B {}\nexport type { A };\nexport { type B };\n"
        self.assertEqual(ts.export_line(text, "m.ts", TS_DIR), "\nexport { A as __hpflow_A, B as __hpflow_B };\n")

    def test_a_not_after_a_keyword_keeps_the_keyword(self):
        mutants, _ = ts.mutant_files("export function f(x) {\n  return!x;\n}\n", "a.ts", "f", 10, 0, 1, TS_DIR)
        self.assertEqual([m["source"].splitlines()[1] for m in mutants], ["  return x;"])

    def test_a_swap_next_to_a_regular_expression_makes_no_comment(self):
        mutants, _ = ts.mutant_files("export function f(a) {\n  return a*/x/.lastIndex;\n}\n", "a.ts", "f", 10, 0, 1,
                                     TS_DIR)
        self.assertEqual([m["source"].splitlines()[1] for m in mutants], ["  return a/ /x/.lastIndex;"])

    def test_a_declared_name_gets_no_export(self):
        text = "declare const x: number;\ndeclare class K {}\nconst y = 1;\nexport function f() { return y; }\n"
        self.assertEqual(ts.export_line(text, "m.ts", TS_DIR), "\nexport { y as __hpflow_y };\n")

    def test_the_arguments_beside_a_wrapped_function_give_no_mutant(self):
        text = "const f = useCallback((a, b) => {\n  return a + b;\n}, [1 + 2]);\n"
        mutants, sites = ts.mutant_files(text, "a.ts", "f", 10, 0, 1, TS_DIR)
        self.assertEqual(([m["desc"] for m in mutants], sites), (["line 2: + -> -"], 1))

    def test_a_named_default_export_leaves_its_name_private(self):
        text = "export default function foo() { return 1; }\n"
        self.assertEqual(ts.export_line(text, "m.ts", TS_DIR), "\nexport { foo as __hpflow_foo };\n")

    def test_a_not_after_an_operator_keeps_the_operators_apart(self):
        mutants, _ = ts.mutant_files("export function f(a, b) {\n  return a-!--b;\n}\n", "a.ts", "f", 10, 0, 1, TS_DIR)
        self.assertEqual([m["source"].splitlines()[1] for m in mutants], ["  return a+ !--b;", "  return a- --b;"])

    def test_an_object_in_a_wrapper_is_read(self):
        text = ("export const api = { load() { return 1; } } as const;\n"
                "const o = ({ m() {}, inner: { n() {} } satisfies X });\n"
                "const C = (class { k() {} }) as any;\nexport default ({ d() {} }) as Y;\n")
        self.assertEqual([f["function"] for f in ts.functions_of(text, "a.ts", TS_DIR)],
                         ["api.load", "o.m", "o.inner.n", "C.k", "default.d"])

    def test_a_type_gives_no_mutant(self):
        text = "export function f(x: number) {\n  const y: 0 = 0;\n  const z = x as unknown as true;\n  return y > z;\n}\n"
        mutants, _ = ts.mutant_files(text, "a.ts", "f", 50, 0, 1, TS_DIR)
        self.assertEqual([m["desc"] for m in mutants],
                         ["line 2: 0 -> 1", "line 4: > -> <=", "line 4: > -> >="])


if __name__ == "__main__":
    unittest.main()
