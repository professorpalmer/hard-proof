"""Regression tests of the confirmed bugs in hpflow/commands.py. No test makes a model call or uses the network."""
from __future__ import annotations

import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace

TOOL = Path(__file__).resolve().parent.parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))

from hpflow import adapters, commands  # noqa: E402
from hpflow.cli import main  # noqa: E402
from hpflow.common import UsageError  # noqa: E402

ENV = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
           GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL=os.devnull)


def git(repo: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True, env=ENV)


def make_repo(root: Path, files: dict) -> Path:
    repo = root / "repo"
    for name, text in files.items():
        (repo / name).parent.mkdir(parents=True, exist_ok=True)
        (repo / name).write_text(text)
    git(repo, "init", "-q", "-b", "main")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "a")
    return repo


class SlugTest(unittest.TestCase):
    def test_a_path_that_is_not_a_module_path_does_not_take_the_slug_of_one(self):
        self.assertNotEqual(commands.slug_of("pkg/a-b.py"), commands.slug_of("pkg/a/b.py"))

    def test_unique_slugs_of_paths_with_the_same_plain_slug_differ(self):
        slugs = {commands.slug_of(f, unique=True) for f in ("pkg/a_b.py", "pkg/a-b.py", "pkg/a/b.py", "pkg/A/b.py")}
        self.assertEqual(len(slugs), 4)

    def test_a_module_path_keeps_its_old_slug(self):
        self.assertEqual(commands.slug_of("pkg/mod.py"), "pkg-mod")
        self.assertEqual(commands.slug_of("tool/hpflow/commands.py"), "tool-hpflow-commands")
        self.assertEqual(commands.slug_of("hpflow/fix_check.py"), "hpflow-fix-check")
        self.assertEqual(commands.slug_of("pkg/My_mod.py"), "pkg-my-mod")


class FixRunner:
    def run(self, graph, folder):
        return {"status": "pass", "steps": []}


class FixGroupTest(unittest.TestCase):
    def fix(self, files: list) -> list:
        with tempfile.TemporaryDirectory() as t:
            root = Path(t)
            repo = make_repo(root, {f: "def f():\n    return 1\n" for f in files})
            out = root / "out"
            out.mkdir()
            rep = root / "repro.py"
            rep.write_text("def run():\n    return 1\n")
            head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, capture_output=True, text=True).stdout.strip()
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": head, "paths": ["pkg"],
                                                        "python": sys.executable, "test_cmd": "{python} {tests}"}))
            bugs = [{"id": f"b{i}", "file": f, "function": "f", "claims": [1], "claim": "x", "result_now": "1",
                     "what_goes_wrong": "x", "caller": "x", "fix_idea": "x",
                     "repros": [{"finding": f"r{i}", "k": 1, "path": str(rep), "result_now": "1"}]}
                    for i, f in enumerate(files)]
            (out / "confirmed.json").write_text(json.dumps(bugs))
            rep_out = commands.cmd_fix(commands.Context(out, FixRunner()), None, None, None, None, None)
            return [(w["slug"], w["bugs"]) for w in rep_out["worktrees"]]

    def test_two_files_with_one_plain_slug_get_two_worktrees(self):
        rows = self.fix(["pkg/a_b.py", "pkg/a/b.py"])
        self.assertEqual(sorted(b for _, b in rows), [["b0"], ["b1"]])
        self.assertEqual(len({s for s, _ in rows}), 2)

    def test_a_file_with_no_twin_keeps_its_plain_slug(self):
        self.assertEqual(self.fix(["pkg/a_b.py"]), [("pkg-a-b", ["b0"])])


class DeletionTest(unittest.TestCase):
    def targets(self, old: str, new: str) -> list:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = make_repo(root, {"pkg/__init__.py": "", "pkg/m.py": old})
            (repo / "pkg" / "m.py").write_text(new)
            git(repo, "commit", "-q", "-am", "b")
            out = str((root / "audit").resolve())

            def hpf(*args: str) -> dict:
                buf = io.StringIO()
                with redirect_stdout(buf):
                    main([*args, "--out", out])
                return json.loads(buf.getvalue())
            hpf("init", "--repo", str(repo), "--ref", "HEAD", "--python", sys.executable)
            return hpf("targets", "--changed", "HEAD~1..HEAD")["targets"]

    def test_a_deleted_blank_line_between_functions_changes_no_function(self):
        old = "def f():\n    return 1\n\n\ndef g():\n    return 2\n"
        new = "def f():\n    return 1\n\ndef g():\n    return 2\n"
        self.assertEqual(self.targets(old, new), [])

    def test_a_deleted_line_in_a_function_still_changes_it(self):
        old = "def f():\n    x = 1\n    return 1\n\n\ndef g():\n    return 2\n"
        new = "def f():\n    return 1\n\n\ndef g():\n    return 2\n"
        self.assertEqual(self.targets(old, new), ["pkg/m.py:f"])

    def test_a_deleted_last_line_and_a_deleted_decorator_still_change_their_functions(self):
        old = "def f():\n    x = 1\n    return x\n\n\n@staticmethod\ndef g():\n    return 2\n"
        new = "def f():\n    x = 1\n\n\ndef g():\n    return 2\n"
        self.assertEqual(self.targets(old, new), ["pkg/m.py:f", "pkg/m.py:g"])


class AdapterKeyTest(unittest.TestCase):
    def test_the_effort_is_not_part_of_the_key_of_the_command_adapter(self):
        self.assertEqual(commands.adapter_key(adapters.COMMAND, "mytool run", "high"),
                         commands.adapter_key(adapters.COMMAND, "mytool run", "medium"))

    def test_the_effort_stays_in_the_key_of_the_other_adapters(self):
        self.assertEqual(commands.adapter_key(adapters.DEFAULT_ADAPTER, None, "high"), ["effort=high"])
        self.assertEqual(commands.adapter_key(adapters.DEFAULT_ADAPTER, None, adapters.DEFAULT_EFFORT), [])


class NoRunner:
    def run(self, graph, folder):
        return {"seconds": 0, "cost_usd": 0.0}


class VerifyKeyTest(unittest.TestCase):
    def ids(self, efforts: tuple) -> list:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "out"
            (out / "src").mkdir(parents=True)
            (out / "audit.json").write_text(json.dumps({"commit": "abc", "repo": "/r/repo", "python": sys.executable}))
            rep = Path(d) / "repro.py"
            rep.write_text("def run():\n    return 1\n")
            f = {"id": "1", "grade": 1, "file": "a.py", "target": "a.py::f", "function": "f", "run": "r", "n": 1,
                 "claim": "x", "expected": "y", "result": "z", "repro": str(rep)}
            (out / "review.json").write_text(json.dumps({"findings": [f]}))
            ids = []
            for effort in efforts:
                commands.cmd_verify(commands.Context(out, NoRunner(), effort=effort), ["sonnet", "opus"], staged=False)
                ids.append(sorted(json.loads((out / "verify.json").read_text())["runs"]))
            return ids

    def test_another_effort_gives_other_verify_records(self):
        low, high = self.ids(("low", "high"))
        self.assertFalse(set(low) & set(high))

    def test_the_same_effort_gives_the_same_verify_records(self):
        a, b = self.ids(("high", "high"))
        self.assertEqual(a, b)


GETTER_SETTER = ("class C:\n    @property\n    def x(self):\n        return 1\n\n"
                 "    @x.setter\n    def x(self, v):\n        pass\n")


class TargetIdTest(unittest.TestCase):
    """The identity of a function is its file, its qualified name and its number among the definitions of that name."""

    def test_the_parser_numbers_the_definitions_of_one_name(self):
        fns = commands.functions_of(GETTER_SETTER + "\n\ndef f():\n    pass\n")
        self.assertEqual([(f["function"], f["nth"], f["of"]) for f in fns], [("C.x", 1, 2), ("C.x", 2, 2), ("f", 1, 1)])

    def test_a_getter_and_a_setter_are_two_targets(self):
        getter, setter = (commands.make_target("pkg/m.py", fn, "file") for fn in commands.functions_of(GETTER_SETTER))
        self.assertNotEqual(getter["id"], setter["id"])
        # The first definition keeps the id of hpflow 0.4, so an audit folder of 0.4 keeps its stored runs.
        self.assertEqual(getter["id"], commands.digest("target", "pkg/m.py", "C.x"))

    def test_a_record_with_no_identity_is_not_a_target(self):
        # A record that does not come from the parser has no `nth`, so it cannot get the id of another function.
        with self.assertRaises(KeyError):
            commands.make_target("pkg/m.py", {"function": "C.x", "start": 3, "end": 5}, "file")

    def test_one_function_named_twice_is_one_target(self):
        fn = commands.functions_of("def f():\n    pass\n")[0]
        self.assertEqual(commands.make_target("pkg/m.py", fn, "file")["id"],
                         commands.make_target("pkg/m.py", dict(fn), "function")["id"])

    def test_targets_lists_the_getter_and_the_setter(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "src" / "pkg").mkdir(parents=True)
            (out / "src" / "pkg" / "m.py").write_text(GETTER_SETTER)
            (out / "audit.json").write_text(json.dumps({"python": sys.executable, "commit": "abc", "repo": d, "paths": ["pkg"]}))
            rep = commands.cmd_targets(commands.Context(out, None), None, None, ["pkg/m.py"], 100, None)
            self.assertEqual(rep["targets"], ["pkg/m.py:C.x", "pkg/m.py:C.x"])
            targets = json.loads((out / "targets.json").read_text())["targets"]
            self.assertEqual(len({x["id"] for x in targets}), 2)
            rep = commands.cmd_targets(commands.Context(out, None), None, ["pkg/m.py:C.x"], ["pkg/m.py"], 100, None)
            self.assertEqual(len(rep["targets"]), 2)
            # A worker must know which of the two definitions is its target.
            self.assertEqual(commands.target_label(targets[1]), "C.x (definition 2 of 2 with this name, at line 6)")
            self.assertEqual(commands.target_label({"function": "f", "of": 1}), "f")


class FixCheckCommandTest(unittest.TestCase):
    """The check of a fix is a file `check.py`, so a folder name with a quote or an apostrophe cannot break it."""

    def script_path(self, folder: str) -> str:
        old = commands.TOOL_DIR
        commands.TOOL_DIR = Path(folder)
        try:
            code = compile(commands.check_script(Path("info dir")), "<check>", "exec")
        finally:
            commands.TOOL_DIR = old
        return next(c for c in code.co_consts if isinstance(c, str) and "hpflow" in c and "fixcheck" not in c)

    def test_a_folder_with_an_apostrophe_compiles(self):
        self.assertEqual(self.script_path("C:/Users/O'Brien/hpflow"), str(Path("C:/Users/O'Brien/hpflow")))

    def test_backslashes_stay_backslashes(self):
        folder = "C:\\Users\\ann\\new\\hpflow"
        self.assertEqual(self.script_path(folder), str(Path(folder)))

    def test_the_command_is_one_plain_python_call(self):
        cmd = commands.fixcheck_command(Path("/tmp/info"))
        self.assertTrue(cmd.endswith("check.py"), cmd)
        self.assertNotIn("PYTHONPATH", cmd)


class InitTest(unittest.TestCase):
    def init(self, files: list):
        with tempfile.TemporaryDirectory() as t:
            repo = make_repo(Path(t), {f: "" for f in files})
            ctx = commands.Context(Path(t) / "out", None)
            return commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)["audit"]["paths"]

    def test_no_package_folder_is_a_usage_error_even_with_tests_and_readme(self):
        with self.assertRaises(UsageError):
            self.init(["src/pkg/__init__.py", "tests/test_a.py", "README.md"])

    def test_a_package_folder_keeps_the_extra_paths(self):
        self.assertEqual(self.init(["pkg/__init__.py", "tests/test_a.py", "README.md"]), ["pkg", "tests", "README.md"])


class CountingRunner:
    def __init__(self):
        self.n = 0

    def run(self, graph, folder):
        self.n += 1
        Path(folder, "findings.json").write_text("[]")
        return {"status": "pass"}


class ShortPromptTest(unittest.TestCase):
    def runs(self, first: bool, second: bool) -> tuple:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "src").mkdir()
            (out / "audit.json").write_text(json.dumps({"commit": "abc", "paths": ["."], "python": sys.executable}))
            t = {"id": "1", "file": "m.py", "function": "f", "top": "m", "lines": [1, 2]}
            (out / "targets.json").write_text(json.dumps({"targets": [t]}))
            r = CountingRunner()
            ctx = commands.Context(out, r)
            commands.cmd_review(ctx, None, False, 1, 5, short_prompt=first)
            rep = commands.cmd_review(ctx, None, False, 1, 5, short_prompt=second)
            return rep["worker_runs"], rep["reused"], r.n

    def test_the_short_prompt_does_not_reuse_default_prompt_records(self):
        self.assertEqual(self.runs(False, True), (1, 0, 2))

    def test_the_same_prompt_reuses_its_records(self):
        self.assertEqual(self.runs(False, False), (0, 1, 1))
        self.assertEqual(self.runs(True, True), (0, 1, 1))


class CountFixRunner:
    def __init__(self):
        self.n = 0

    def run(self, graph, folder):
        self.n += 1
        return {"status": "pass", "steps": []}


class FixKeyTest(unittest.TestCase):
    """A fix run is reused only for the same model, judge model and rules."""

    def runs(self, first: tuple, second: tuple) -> int:
        with tempfile.TemporaryDirectory() as t:
            root = Path(t)
            repo = make_repo(root, {"pkg/a.py": "def f():\n    return 1\n"})
            out = root / "out"
            out.mkdir()
            rep = root / "repro.py"
            rep.write_text("def run():\n    return 1\n")
            head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, capture_output=True, text=True).stdout.strip()
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": head, "paths": ["pkg"],
                                                        "python": sys.executable, "test_cmd": "{python} {tests}"}))
            bugs = [{"id": "b0", "file": "pkg/a.py", "function": "f", "claims": [1], "claim": "x", "result_now": "1",
                     "what_goes_wrong": "x", "caller": "x", "fix_idea": "x",
                     "repros": [{"finding": "r0", "k": 1, "path": str(rep), "result_now": "1"}]}]
            (out / "confirmed.json").write_text(json.dumps(bugs))
            runner = CountFixRunner()
            ctx = commands.Context(out, runner)
            commands.cmd_fix(ctx, None, None, *first)
            commands.cmd_fix(ctx, None, None, *second)
            return runner.n

    def test_another_model_judge_model_or_rules_starts_a_worker(self):
        self.assertEqual(self.runs(("opus", None, None), ("sonnet", None, None)), 2)
        self.assertEqual(self.runs(("opus", "sonnet", None), ("opus", "opus", None)), 2)
        self.assertEqual(self.runs(("opus", None, None), ("opus", None, "other rules")), 2)

    def test_the_same_settings_reuse_the_fix(self):
        self.assertEqual(self.runs(("opus", None, None), ("opus", None, None)), 1)
        self.assertEqual(self.runs(("opus", None, "r"), ("opus", None, "r")), 1)


class FixGraphTestCommandTest(unittest.TestCase):
    def task(self, py: str) -> str:
        with tempfile.TemporaryDirectory() as d:
            tmp = Path(d)
            ctx = type("C", (), {"lean": False, "effort": adapters.DEFAULT_EFFORT, "src": tmp, "out": tmp, "home": tmp / "home"})()
            audit = {"python": py, "test_cmd": "{python} -m pytest {tests}", "repo": str(tmp), "paths": ["src"]}
            g = {"bugs": [], "slug": "s", "file": "src/a.py", "test_file": "tests/test_a.py"}
            graph = commands.fix_graph(ctx, audit, g, "base", tmp / "info", adapters.DEFAULT_ADAPTER, None, "m", "j", "r")
            return graph["nodes"][0]["task"]

    def test_a_python_path_with_a_space_is_quoted(self):
        py = "/opt/my python/bin/python"
        self.assertIn(commands.shell_quote(py) + " -m pytest", self.task(py))
        self.assertNotIn(py + " -m pytest", self.task(py))

    def test_a_plain_python_path_stays_as_it_was(self):
        self.assertIn("/usr/bin/python3 -m pytest tests/test_a.py", self.task("/usr/bin/python3"))


class InitNameTest(unittest.TestCase):
    def init(self, files: list):
        with tempfile.TemporaryDirectory() as t:
            repo = make_repo(Path(t), {f: "" for f in files})
            ctx = commands.Context(Path(t) / "out", None)
            return commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)["audit"]["paths"]

    def test_a_package_with_a_non_ascii_name_is_found(self):
        self.assertEqual(self.init(["pkg_é/__init__.py"]), ["pkg_é"])
        self.assertEqual(self.init(["a/__init__.py", "pkg_é/__init__.py"]), ["a", "pkg_é"])

    def test_ascii_packages_keep_their_paths(self):
        self.assertEqual(self.init(["a/__init__.py", "b/__init__.py", "c/x.py"]), ["a", "b"])


class DiffContentLineTest(unittest.TestCase):
    """A content line '-- x' or '++ x' of a hunk is shown as '--- x' or '+++ x' and is not a file header."""

    def test_a_content_line_that_looks_like_a_header_is_not_read(self):
        d = "diff --git a/a.py b/a.py\n--- a/a.py\n+++ b/a.py\n@@ -3 +3 @@\n--- old\n+++ new\n-@@ -9 +9 @@\n"
        self.assertEqual(commands.hunk_ranges(d), {"old_ranges": [(3, 3)], "new_ranges": [(3, 3)]})

    def test_targets_finds_a_function_changed_only_by_a_deleted_dash_line(self):
        old = 'def f():\n    q = """\n-- keep\n-- drop\nselect 1\n"""\n    return q\n\n\ndef g():\n    return 2\n'
        self.assertEqual(DeletionTest().targets(old, old.replace("-- drop\n", "")), ["pkg/m.py:f"])

    def test_targets_of_a_plain_deleted_line_stay(self):
        old = 'def f():\n    q = """\n-- keep\nselect 1\ndrop\n"""\n    return q\n\n\ndef g():\n    return 2\n'
        self.assertEqual(DeletionTest().targets(old, old.replace("drop\n", "")), ["pkg/m.py:f"])


class FileChunkReviewTest(unittest.TestCase):
    def rows(self, n_functions: int, named: str, count: int) -> list:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "src").mkdir()
            (out / "audit.json").write_text(json.dumps({"commit": "abc", "paths": ["."], "python": sys.executable}))
            targets = [{"id": f"t{i}", "file": "a.py", "function": f"f{i}", "top": "a", "lines": [i * 10, i * 10 + 5]}
                       for i in range(1, n_functions + 1)]
            (out / "targets.json").write_text(json.dumps({"targets": targets}))
            last = f"f{n_functions}"

            class Runner:
                def run(self, graph, folder):
                    names = json.loads((folder / "functions.json").read_text())
                    items = [{"n": i, "function": named, "claim": "c", "expected": "e", "confidence": "high"}
                             for i in range(1, count + 1)] if names == [last] else []
                    (folder / "findings.json").write_text(json.dumps(items))
                    return {"status": "pass"}

            commands.cmd_review(commands.Context(out, Runner()), None, False, 1, 5, group="file", group_size=6)
            rows = json.loads((out / "review.json").read_text())["findings"]
            return sorted((r["function"], r["n"]) for r in rows)

    def test_a_one_function_chunk_drops_findings_on_other_functions(self):
        self.assertEqual(self.rows(7, "f1", 5), [])

    def test_a_one_function_chunk_keeps_the_per_function_cap(self):
        from hpflow import briefs
        self.assertEqual(len(self.rows(7, "f7", 8)), briefs.PER_FUNCTION)

    def test_a_one_function_chunk_keeps_findings_on_its_function(self):
        self.assertEqual(self.rows(1, "f1", 2), [("f1", 1), ("f1", 2)])


# ---------------------------------------------------------------- the twelfth audit of 0.7.0

def head(repo: Path) -> str:
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, capture_output=True, text=True, check=True).stdout.strip()


def change_repo(root: Path, old: str, new: str, attributes: str = "") -> tuple:
    """A repository with two commits of pkg/m.py, and an audit folder of the second one."""
    files = {"pkg/m.py": old}
    if attributes:
        files[".gitattributes"] = attributes
    repo = make_repo(root, files)
    a = head(repo)
    (repo / "pkg" / "m.py").write_text(new)
    git(repo, "commit", "-q", "-am", "b")
    out = root / "out"
    out.mkdir()
    (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": head(repo), "paths": ["pkg"]}))
    return repo, out, a, head(repo)


FGH = "def f():\n    return {}\ndef g():\n    return {}\ndef h():\n    return {}\n"


class ChangedHunkTest(unittest.TestCase):
    def targets(self, new: tuple, config: tuple = (), attributes: str = "") -> dict:
        with tempfile.TemporaryDirectory() as t:
            repo, out, a, b = change_repo(Path(t), FGH.format(1, 2, 3), FGH.format(*new), attributes)
            for key, value in config:
                git(repo, "config", key, value)
            return commands.cmd_targets(commands.Context(out, None), f"{a}..{b}", None, None, 150, None)

    def test_inter_hunk_context_does_not_make_an_unchanged_function_a_target(self):
        r = self.targets((10, 2, 30), (("diff.interHunkContext", "10"),))
        self.assertEqual(r["targets"], ["pkg/m.py:f", "pkg/m.py:h"])

    def test_a_changed_function_between_two_others_is_still_a_target(self):
        r = self.targets((1, 20, 3), (("diff.interHunkContext", "10"),))
        self.assertEqual(r["targets"], ["pkg/m.py:g"])

    def test_a_file_marked_minus_diff_gives_its_changed_functions(self):
        r = self.targets((10, 2, 3), attributes="*.py -diff\n")
        self.assertEqual((r["targets"], r["skipped"]), (["pkg/m.py:f"], []))

    def test_a_file_marked_binary_gives_its_changed_functions(self):
        r = self.targets((1, 2, 30), attributes="*.py binary\n")
        self.assertEqual(r["targets"], ["pkg/m.py:h"])

    def test_a_textconv_does_not_move_the_lines(self):
        # The textconv adds two lines at the top, so with it the change would be in g.
        conv = "sh -c 'printf \"x\\ny\\n\"; cat \"$0\"'"
        r = self.targets((1, 2, 30), (("diff.two.textconv", conv),), attributes="*.py diff=two\n")
        self.assertEqual(r["targets"], ["pkg/m.py:h"])


class TargetRangeEndTest(unittest.TestCase):
    def test_a_range_that_ends_after_the_audit_commit_is_a_usage_error(self):
        with tempfile.TemporaryDirectory() as t:
            repo, out, a, b = change_repo(Path(t), "def f():\n    return 1\n", "def f():\n    return 2\n")
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": a, "paths": ["pkg"]}))
            for changed in (f"{a}..{b}", f"{a}.."):
                with self.assertRaises(UsageError):
                    commands.cmd_targets(commands.Context(out, None), changed, None, None, 150, None)

    def test_a_range_that_ends_at_the_audit_commit_gives_targets(self):
        with tempfile.TemporaryDirectory() as t:
            repo, out, a, b = change_repo(Path(t), "def f():\n    return 1\n", "def f():\n    return 2\n")
            for changed in (f"{a}..{b}", f"{a}..", f"{a}..HEAD"):
                r = commands.cmd_targets(commands.Context(out, None), changed, None, None, 150, None)
                self.assertEqual(r["targets"], ["pkg/m.py:f"])


class NamedFileParseTest(unittest.TestCase):
    def targets(self, text: str) -> dict:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t, "out")
            (out / "src" / "pkg").mkdir(parents=True)
            (out / "src" / "pkg" / "m.py").write_text(text)
            (out / "audit.json").write_text(json.dumps({"python": sys.executable, "repo": t, "paths": ["pkg"]}))
            return commands.cmd_targets(commands.Context(out, None), None, None, ["pkg/m.py"], 150, None)

    def test_a_named_file_that_does_not_parse_is_skipped_with_a_reason(self):
        r = self.targets("def f():\n    return (\n")
        self.assertEqual((r["targets"], r["skipped"]),
                         ([], [{"file": "pkg/m.py", "function": None, "reason": "the file does not parse"}]))

    def test_a_named_file_that_parses_gives_its_functions(self):
        r = self.targets("def f():\n    return 1\n")
        self.assertEqual((r["targets"], r["skipped"]), (["pkg/m.py:f"], []))


def verify_folder(out: Path, *texts: str, result: str = "'1'") -> None:
    from hpflow.common import write_json
    write_json(out / "audit.json", {"commit": "c0", "repo": str(out / "repo"), "python": sys.executable})
    (out / "src").mkdir(exist_ok=True)
    if not (out / "r.py").exists():
        (out / "r.py").write_text("def run():\n    return '1'\n", encoding="utf-8")
    write_json(out / "review.json", {"group": "function", "findings": [
        {"id": "100-%d" % n, "run": "100", "n": n, "target": "t", "file": "a.py", "function": "f",
         "claim": text, "expected": "2", "result": result, "grade": 1, "repro": str(out / "r.py")}
        for n, text in enumerate(texts, 1)]})


class VerdictRunner:
    """Says `real` for the claim "old claim" and `intended` for each other claim, for the first `answers` claims."""

    def __init__(self, answers: int = 99):
        self.answers = answers
        self.calls = 0

    def run(self, graph, folder):
        self.calls += 1
        claims = json.loads((folder / "claims.json").read_text())
        verdicts = [{"k": c["k"], "verdict": "real" if c["claim"] == "old claim" else "intended"} for c in claims]
        (folder / "verdicts.json").write_text(json.dumps(verdicts[:self.answers]))
        return {"status": "done" if self.answers >= len(claims) else "failed"}


class VerifyClaimContentTest(unittest.TestCase):
    def test_a_new_claim_under_an_old_finding_id_gets_a_new_verifier(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, VerdictRunner())
            verify_folder(out, "old claim")
            commands.cmd_verify(ctx, None)
            verify_folder(out, "a new claim")
            r = commands.cmd_verify(ctx, None)
            self.assertEqual((r["worker_runs"], r["reused"], r["classes"]), (1, 0, {"by_design": 1}))

    def test_a_new_repro_under_an_old_finding_id_gets_a_new_verifier(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, VerdictRunner())
            verify_folder(out, "a claim")
            commands.cmd_verify(ctx, None)
            (out / "r.py").write_text("def run():\n    return '2'\n", encoding="utf-8")
            self.assertEqual(commands.cmd_verify(ctx, None)["worker_runs"], 1)

    def test_the_same_claim_reuses_its_verdicts(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, VerdictRunner())
            verify_folder(out, "a claim")
            commands.cmd_verify(ctx, None)
            verify_folder(out, "a claim")
            r = commands.cmd_verify(ctx, None)
            self.assertEqual((r["worker_runs"], r["reused"]), (0, 1))

    def test_a_new_run_of_the_same_repro_with_another_repr_reuses_the_verdicts(self):
        # A repr of a set or of an object can differ between two runs of one repro.
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, VerdictRunner())
            verify_folder(out, "a claim", result="{'a', 'b'}")
            commands.cmd_verify(ctx, None)
            verify_folder(out, "a claim", result="{'b', 'a'}")
            r = commands.cmd_verify(ctx, None)
            self.assertEqual((r["worker_runs"], r["reused"]), (0, 1))


class VerifyMissingVerdictTest(unittest.TestCase):
    def test_a_verifier_that_leaves_a_claim_out_is_a_failed_run_and_runs_again(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            runner = VerdictRunner(answers=1)
            verify_folder(out, "claim one", "claim two")
            r = commands.cmd_verify(commands.Context(out, runner), None)
            self.assertFalse(r["ok"])
            self.assertEqual([f["error"] for f in r["failed_runs"]], ["no valid verdict for each claim"])
            r = commands.cmd_verify(commands.Context(out, runner), None)
            self.assertEqual((r["worker_runs"], r["reused"], runner.calls), (1, 0, 2))

    def test_an_invalid_verdict_is_no_verdict(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()

            class Runner:
                def run(self, graph, folder):
                    (folder / "verdicts.json").write_text(json.dumps([{"k": 1, "verdict": "maybe"}]))
                    return {"status": "failed"}

            verify_folder(out, "claim one")
            self.assertFalse(commands.cmd_verify(commands.Context(out, Runner()), None)["ok"])

    def test_a_verifier_that_judges_each_claim_is_ok_and_reused(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            runner = VerdictRunner()
            verify_folder(out, "claim one", "claim two")
            r = commands.cmd_verify(commands.Context(out, runner), None)
            self.assertEqual((r["ok"], r["failed_runs"], r["classes"]), (True, [], {"by_design": 2}))
            r = commands.cmd_verify(commands.Context(out, runner), None)
            self.assertEqual((r["worker_runs"], r["reused"]), (0, 1))


def init_repo(repo: Path) -> Path:
    """A repository in the folder `repo` itself, so its name is the name of the top folder."""
    (repo / "pkg").mkdir(parents=True)
    (repo / "pkg" / "__init__.py").write_text("x = 1\n")
    (repo / "README.md").write_text("r\n")
    git(repo, "init", "-q", "-b", "main")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "a")
    return repo


def init(out: Path, repo: Path, ref: str = "HEAD", redo: bool = False) -> dict:
    return commands.cmd_init(commands.Context(out, None, redo=redo), str(repo), ref, None, sys.executable, None)


def snapshot(out: Path) -> list:
    return sorted(p.relative_to(out / "src").as_posix() for p in (out / "src").rglob("*") if p.is_file())


class InitSnapshotFailureTest(unittest.TestCase):
    def test_a_failed_rewrite_of_the_snapshot_is_written_again_by_the_next_init(self):
        with tempfile.TemporaryDirectory() as t:
            repo, out = init_repo(Path(t) / "r"), Path(t) / "out"
            init(out, repo)
            (repo / ".git" / "info").mkdir(exist_ok=True)
            (repo / ".git" / "info" / "attributes").write_text("pkg/* filter=boom\n")
            git(repo, "config", "filter.boom.smudge", "false")
            git(repo, "config", "filter.boom.required", "true")
            with self.assertRaises(commands.StepError):
                init(out, repo, redo=True)
            git(repo, "config", "--remove-section", "filter.boom")
            # The failed rewrite wrote beside the snapshot and changed nothing, so the intact snapshot stays.
            r = init(out, repo)
            self.assertEqual((r["snapshot"], snapshot(out)), ("kept", ["README.md", "pkg/__init__.py"]))

    def test_a_second_init_of_a_good_snapshot_keeps_it(self):
        with tempfile.TemporaryDirectory() as t:
            repo, out = init_repo(Path(t) / "r"), Path(t) / "out"
            init(out, repo)
            r = init(out, repo)
            self.assertEqual((r["snapshot"], snapshot(out)), ("kept", ["README.md", "pkg/__init__.py"]))


class InitRepoNameTest(unittest.TestCase):
    @unittest.skipIf(os.name == "nt", "Windows does not keep a space at the end of a folder name")
    def test_a_repository_folder_name_that_ends_in_a_space(self):
        with tempfile.TemporaryDirectory() as t:
            repo = init_repo(Path(t) / "proj ")
            # A sibling with the name without the space must not get the git calls.
            init_repo(Path(t) / "proj")
            r = init(Path(t) / "out", repo)
            self.assertEqual((r["audit"]["repo"], r["audit"]["commit"]), (str(repo.resolve()), head(repo)))

    def test_a_plain_repository_folder_name(self):
        with tempfile.TemporaryDirectory() as t:
            repo = init_repo(Path(t) / "proj")
            self.assertEqual(init(Path(t) / "out", repo)["audit"]["repo"], str(repo.resolve()))


class InitRefTest(unittest.TestCase):
    def test_a_ref_that_searches_a_commit_message(self):
        with tempfile.TemporaryDirectory() as t:
            repo = init_repo(Path(t) / "r")
            self.assertEqual(init(Path(t) / "out", repo, ":/a")["audit"]["commit"], head(repo))

    def test_a_tag_is_peeled_to_its_commit(self):
        with tempfile.TemporaryDirectory() as t:
            repo = init_repo(Path(t) / "r")
            git(repo, "tag", "-a", "-m", "m", "v1")
            self.assertEqual(init(Path(t) / "out", repo, "v1")["audit"]["commit"], head(repo))

    def test_a_ref_that_is_no_commit_is_still_a_usage_error(self):
        with tempfile.TemporaryDirectory() as t:
            repo = init_repo(Path(t) / "r")
            for ref in ("no-such-ref", "HEAD:README.md", ":/no such message", "", "--all"):
                with self.assertRaises(UsageError, msg=ref):
                    init(Path(t) / "out", repo, ref)


class GateCase(unittest.TestCase):
    """A repository with m.py at `def f(): return 1`, and an audit folder with one confirmed bug in f."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo = make_repo(root, {"m.py": "def f():\n    return 1\n", "extra.py": "X = 1\n"})
        self.out = root / "out"
        self.audit = {"repo": str(self.repo), "commit": "0" * 40, "paths": ["m.py"], "python": sys.executable}
        self.put("audit.json", self.audit)
        self.put("targets.json", {"targets": []})
        self.put("review.json", {"runs": [], "findings": []})
        self.snippet = self.out / "claim.py"
        self.snippet.write_text("def run():\n    import m\n    return repr(m.f())\n")
        # The snapshot of the audited commit: the gate runs a repro with a new result on it too.
        (self.out / "src").mkdir()
        (self.out / "src" / "m.py").write_text("def f():\n    return 1\n")
        (self.out / "src" / "extra.py").write_text("X = 1\n")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def put(self, name: str, data) -> None:
        (self.out / name).parent.mkdir(parents=True, exist_ok=True)
        (self.out / name).write_text(json.dumps(data))

    def commit(self, files: dict) -> None:
        for name, text in files.items():
            (self.repo / name).write_text(text)
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "c")

    def bug(self, i: str, path: Path, file: str = "m.py") -> dict:
        return {"id": i, "file": file, "function": "f",
                "repros": [{"finding": i, "k": 1, "path": str(path), "result_now": "1"}]}

    def gate(self, ref) -> list:
        r = commands.cmd_gate(commands.Context(self.out, None), ref, 60)
        return [r["verdict"], [b["state"] for b in r["bugs"]]]


class GateRefTest(GateCase):
    def test_a_missing_repro_file_leaves_the_bug_open(self):
        self.put("confirmed.json", [self.bug("b1", self.out / "gone.py")])
        self.commit({"m.py": "def f():\n    return 2\n"})
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])

    def test_a_repro_with_a_new_result_closes_the_bug(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "def f():\n    return 2\n"})
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])

    def test_with_no_snapshot_of_the_audited_commit_a_second_run_on_the_new_commit_is_the_check(self):
        shutil.rmtree(self.out / "src")
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "def f():\n    return 2\n"})
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])
        self.commit({"m.py": "import os\n\n\ndef f():\n    return os.urandom(8).hex()\n"})
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])

    def test_a_commit_that_removes_the_module_does_not_close_a_bug_whose_repro_catches_the_import(self):
        caught = self.out / "caught.py"
        caught.write_text("def run():\n    try:\n        import m\n    except ImportError as e:\n        return repr(e)\n"
                          "    return repr(m.f())\n")
        self.put("confirmed.json", [self.bug("b1", caught)])
        (self.repo / "m.py").unlink()
        self.commit({"n.py": "def f():\n    return 1\n"})
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])

    def test_a_module_that_does_not_compile_leaves_the_bug_open(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "<<<<<<< HEAD\ndef f():\n    return 2\n"})
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])

    def test_a_module_that_fails_at_its_top_level_leaves_the_bug_open(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "raise ValueError('boom')\n\n\ndef f():\n    return 2\n"})
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])

    def test_an_error_that_the_function_raises_when_called_is_a_new_result(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "def f():\n    raise ValueError('bad input')\n"})
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])

    def test_a_syntax_error_that_the_function_raises_on_its_input_is_a_new_result(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "import ast\n\n\ndef f():\n    return ast.parse('def (')\n"})
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])

    def test_new_audit_paths_get_a_new_snapshot_of_a_checked_commit(self):
        self.commit({"m.py": "def f():\n    return 2\n"})
        self.snippet.write_text("def run():\n    import m, extra\n    return repr(m.f())\n")
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])
        self.put("audit.json", dict(self.audit, paths=["m.py", "extra.py"]))
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])

    def test_the_same_audit_paths_reuse_the_snapshot(self):
        ctx = commands.Context(self.out, None)
        first = commands.commit_tree(ctx, self.repo, head(self.repo), ["m.py"], "gate")
        self.assertEqual(commands.commit_tree(ctx, self.repo, head(self.repo), ["m.py"], "gate"), first)
        self.assertNotEqual(commands.commit_tree(ctx, self.repo, head(self.repo), ["m.py", "extra.py"], "gate"), first)

    def test_an_empty_ref_is_a_usage_error(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.put("records/1.json", {"run": "1", "bugs": ["b1"], "check": {"verdict": "accept"}, "judge": "PASS"})
        self.put("fix.json", {"runs": ["1"]})
        with self.assertRaises(UsageError):
            self.gate("")
        # With no --ref, the stored fix closes the bug.
        self.assertEqual(self.gate(None), ["pass", ["closed"]])


class FixRecordsTest(GateCase):
    def record(self, rid: str, bug: str, judge: str = "PASS", **extra) -> None:
        self.put(f"records/{rid}.json",
                 dict({"run": rid, "bugs": [bug], "check": {"verdict": "accept"}, "judge": judge}, **extra))

    def test_an_earlier_fix_in_another_worktree_still_closes_its_bug(self):
        self.put("confirmed.json", [self.bug("a", self.snippet), self.bug("b", self.snippet, "n.py")])
        self.record("1", "a")
        self.record("2", "b")
        self.put("fix.json", {"runs": ["2"]})
        self.assertEqual(self.gate(None), ["pass", ["closed", "closed"]])

    def test_an_earlier_fix_whose_worktree_is_removed_does_not_close_its_bug(self):
        self.put("confirmed.json", [self.bug("a", self.snippet), self.bug("b", self.snippet, "n.py")])
        self.record("1", "a", tree=str(self.out / "fix" / "gone"))
        self.record("2", "b")
        self.put("fix.json", {"runs": ["2"]})
        self.assertEqual(self.gate(None), ["fail", ["open", "closed"]])

    def test_a_fix_whose_worktree_a_later_run_took_does_not_close_its_bug(self):
        self.put("confirmed.json", [self.bug("a", self.snippet)])
        self.record("1", "a", tree="/w/m", finished="2026-01-01T00:00:00+00:00")
        self.record("3", "a", judge="FAIL", tree="/w/m", finished="2026-01-02T00:00:00+00:00")
        self.assertEqual(self.gate(None), ["fail", ["open"]])
        self.put("fix.json", {"runs": ["3"]})
        self.assertEqual(self.gate(None), ["fail", ["open"]])

    def test_status_counts_an_earlier_fix(self):
        self.put("imports.json", {"runs": [], "findings": [{"id": "f1", "grade": 1}, {"id": "f2", "grade": 1}]})
        self.put("verify.json", {"runs": [], "claims": [{"id": "f1", "grade": 2}, {"id": "f2", "grade": 2}]})
        self.put("confirmed.json", [{"id": "A", "repros": [{"finding": "f1"}]}, {"id": "B", "repros": [{"finding": "f2"}]}])
        self.record("xa", "A")
        self.record("xb", "B")
        self.put("fix.json", {"runs": ["xb"]})
        s = commands.cmd_status(commands.Context(self.out, None))
        self.assertEqual((s["grades"]["3"], [x for x in s["not_done"] if x.startswith("fix:")]), (2, []))

    def test_status_does_not_ask_for_a_fix_of_a_waived_bug(self):
        self.put("imports.json", {"runs": [], "findings": [{"id": "f1", "grade": 1}]})
        self.put("verify.json", {"runs": [], "claims": [{"id": "f1", "grade": 2}]})
        self.put("confirmed.json", [{"id": "A", "claim_keys": ["k"], "repros": [{"finding": "f1"}]}])
        self.put("waivers.json", {"A": {"reason": "by design", "claim_keys": ["k"]}})
        s = commands.cmd_status(commands.Context(self.out, None))
        self.assertEqual([x for x in s["not_done"] if x.startswith("fix:")], [])

    def test_fix_keeps_the_runs_of_another_file_and_replaces_those_of_its_file(self):
        with tempfile.TemporaryDirectory() as t:
            root = Path(t)
            files = ["pkg/a.py", "pkg/b.py"]
            repo = make_repo(root, {f: "def f():\n    return 1\n" for f in files})
            out = root / "out"
            out.mkdir()
            rep = root / "repro.py"
            rep.write_text("def run():\n    return 1\n")
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": head(repo), "paths": ["pkg"],
                                                        "python": sys.executable, "test_cmd": "{python} {tests}"}))
            bugs = [{"id": f"b{i}", "file": f, "function": "f", "claims": [1], "claim": "x", "result_now": "1",
                     "what_goes_wrong": "x", "caller": "x", "fix_idea": "x",
                     "repros": [{"finding": f"r{i}", "k": 1, "path": str(rep), "result_now": "1"}]}
                    for i, f in enumerate(files)]
            (out / "confirmed.json").write_text(json.dumps(bugs))

            def fix(only: str, model=None) -> list:
                commands.cmd_fix(commands.Context(out, FixRunner()), None, [only], model, None, None)
                runs = json.loads((out / "fix.json").read_text())["runs"]
                return [json.loads((out / "records" / f"{r}.json").read_text())["bugs"][0] for r in runs]

            self.assertEqual(fix("b0"), ["b0"])
            self.assertEqual(fix("b1"), ["b0", "b1"])
            # A second run for the file of b0 rebuilds its worktree, so the first run of b0 leaves the list.
            self.assertEqual(sorted(fix("b0", "sonnet")), ["b0", "b1"])
            # The user removes the worktree of b1 to drop its fix: the next call does not keep its run.
            shutil.rmtree(out / "fix" / "pkg-b")
            self.assertEqual(fix("b0", "opus"), ["b0"])


class StatusVerdictTest(unittest.TestCase):
    def not_done(self, claims: list, models=None, staged=None) -> list:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "audit.json").write_text(json.dumps({"repo": "r", "commit": "c"}))
            (out / "imports.json").write_text(json.dumps({"runs": [], "findings": [{"id": c["id"], "grade": 1} for c in claims]}))
            verify = {"runs": [], "claims": claims}
            if models:
                verify["models"] = models
            if staged is not None:
                verify["staged"] = staged
            (out / "verify.json").write_text(json.dumps(verify))
            (out / "confirmed.json").write_text("[]")
            return commands.cmd_status(commands.Context(out, None))["not_done"]

    def claim(self, i: str, m1, m2, target: str = "t") -> dict:
        return {"id": i, "target": target, "file": "a.py", "grade": 1, "verdicts": {"m1": m1, "m2": m2}}

    def test_a_claim_with_no_verdict_of_the_first_verifier_is_open(self):
        self.assertEqual(len(self.not_done([self.claim("a-1", None, None)])), 1)

    def test_a_claim_with_no_verdict_of_a_later_verifier_that_ran_is_open(self):
        claims = [self.claim("a-1", "real", "real"), self.claim("a-2", "intended", None)]
        self.assertEqual(len(self.not_done(claims, ["m1", "m2"])), 1)
        self.assertEqual(len(self.not_done([self.claim("a-1", "intended", None)], ["m1", "m2"], staged=False)), 1)

    def test_a_staged_claim_that_the_first_verifier_did_not_call_real_is_done(self):
        claims = [self.claim("a-1", "intended", None), self.claim("b-1", "real", "real", "u")]
        self.assertEqual(self.not_done(claims, ["m1", "m2"]), [])


class ChangeSurveyPromisesTest(unittest.TestCase):
    def status(self, record: dict, promises=None) -> list:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "audit.json").write_text(json.dumps({"repo": "r", "commit": "c"}))
            (out / "change.json").write_text(json.dumps({"runs": ["s"], "promises": [], "findings": []}))
            (out / "runs" / "s").mkdir(parents=True)
            if promises is not None:
                (out / "runs" / "s" / "promises.json").write_text(json.dumps(promises))
            (out / "records").mkdir()
            (out / "records" / "s.json").write_text(json.dumps(dict(record, folder=str(out / "runs" / "s"))))
            return commands.cmd_status(commands.Context(out, None))["not_done"]

    def test_a_survey_with_no_valid_promises_is_a_failed_run(self):
        survey = {"run": "s", "part": "survey", "target": "change", "status": "failed"}
        self.assertEqual(self.status(survey), ["change: 1 runs failed"])
        self.assertEqual(self.status(survey, {"not": "a list"}), ["change: 1 runs failed"])

    def test_a_survey_with_promises_and_a_promise_session_are_done(self):
        self.assertEqual(self.status({"run": "s", "part": "survey", "target": "change", "status": "done"}, []), [])
        self.assertEqual(self.status({"run": "s", "part": "promise", "target": "change", "status": "done"}), [])

    def test_change_reports_a_survey_with_no_promises(self):
        if str(TOOL / "tests") not in sys.path:
            sys.path.insert(0, str(TOOL / "tests"))
        from test_change_review import ChangeCase, ChangeRunner

        class NoPromises(ChangeRunner):
            def run(self, graph, folder):
                r = super().run(graph, folder)
                (folder / "promises.json").unlink(missing_ok=True)
                return r

        class Case(ChangeCase):
            def runTest(self):
                pass

        case = Case()
        case.setUp()
        try:
            case.init()
            case.runner = NoPromises()
            _, r = case.change()
            self.assertEqual([f["error"] for f in r["failed_runs"]], ["no valid promises.json"])
            case.runner = ChangeRunner()
            _, r = case.change("--redo")
            self.assertEqual((r["ok"], r["failed_runs"]), (True, []))
        finally:
            case.tearDown()


# ---------------------------------------------------------------- the audit of 24 bugs in commands.py

class MarkRunner:
    """A fix worker that writes the ids of its bugs (A, B) into pkg/FIXED.txt and an empty test file. The judge
    says `verdict`. `extra` are more files that it writes into the worktree."""

    def __init__(self, verdict: str = "PASS", extra: tuple = ()):
        self.verdict = verdict
        self.extra = extra

    def run(self, graph, folder):
        task = graph["nodes"][0]["task"]
        (folder / "pkg" / "FIXED.txt").write_text(" ".join(i for i in ("A", "B") if "Bug `%s`" % i in task))
        spec = json.loads((folder.parent.parent / "fixinfo" / folder.name / "spec.json").read_text())
        (folder / spec["test_file"]).parent.mkdir(parents=True, exist_ok=True)
        (folder / spec["test_file"]).write_text("")
        for name in self.extra:
            (folder / name).parent.mkdir(parents=True, exist_ok=True)
            (folder / name).write_bytes(b"x")
        return {"status": "pass" if self.verdict == "PASS" else "fail", "cost_usd": 0, "seconds": 0,
                "steps": [{"node": "review", "verdict": self.verdict}]}


def fix_folder(root: Path, files: list) -> Path:
    """An audit folder with bug A in the first file and bug B in the second (or the first again)."""
    repo = make_repo(root, {f: "x = 1\n" for f in files})
    out = root / "out"
    (out / "src" / "pkg").mkdir(parents=True)
    # The repro gives `result_now` on the code under audit and a new result after a fix (the runner works in the tree).
    (root / "r.py").write_text("import os\n\n\ndef run():\n    return 'new' if os.path.exists(os.path.join('pkg', 'FIXED.txt')) else 'old'\n")
    bugs = [{"id": i, "file": f, "function": "f", "claims": [1], "what_goes_wrong": "w", "claim": "c",
             "result_now": "old", "caller": "x", "fix_idea": "y",
             "repros": [{"finding": i, "k": 1, "path": str(root / "r.py"), "result_now": "old"}]}
            for i, f in zip(("A", "B"), (files * 2)[:2])]
    (out / "confirmed.json").write_text(json.dumps(bugs))
    (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": head(repo), "paths": ["pkg"],
                                                "python": sys.executable, "test_cmd": "{python} {tests}"}))
    return out


def run_fix(out: Path, runner, only=None, rules=None) -> dict:
    # The fake worker writes an empty test file, so the red run and the mutation check are off (hpflow 0.9).
    return commands.cmd_fix(commands.Context(out, runner), None, only, None, None, rules, mutants=0)


class FixReuseTest(unittest.TestCase):
    def test_a_call_after_an_only_call_rebuilds_the_worktree(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner())
            run_fix(out, MarkRunner(), ["A"])
            r = run_fix(out, MarkRunner())
            row = r["worktrees"][0]
            self.assertEqual((r["reused"], (Path(row["worktree"]) / "pkg" / "FIXED.txt").read_text().split()),
                             (0, ["A", "B"]))

    def test_a_folder_of_0_7_0_after_an_only_call_rebuilds_the_worktree(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner())
            run_fix(out, MarkRunner(), ["A"])
            # hpflow 0.7.0 wrote no fixtrees.json. Its fix.json has the runs of the last call.
            (out / "fixtrees.json").unlink()
            self.assertEqual(len(json.loads((out / "fix.json").read_text())["runs"]), 1)
            r = run_fix(out, MarkRunner())
            row = r["worktrees"][0]
            self.assertEqual((r["reused"], (Path(row["worktree"]) / "pkg" / "FIXED.txt").read_text().split()),
                             (0, ["A", "B"]))

    def test_a_folder_of_0_7_0_reuses_the_run_that_built_the_worktree(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner())
            (out / "fixtrees.json").unlink()
            self.assertEqual(run_fix(out, MarkRunner())["reused"], 1)

    def test_a_second_call_with_the_same_bugs_reuses_the_worktree(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner())
            self.assertEqual(run_fix(out, MarkRunner())["reused"], 1)


class FixWaiverTest(unittest.TestCase):
    def test_a_waived_bug_is_left_out_of_a_new_fix_run(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner("FAIL"))
            commands.cmd_waive(commands.Context(out, None), "B", "by design", None)
            r = run_fix(out, MarkRunner())
            row = r["worktrees"][0]
            self.assertEqual((r["reused"], row["bugs"], (Path(row["worktree"]) / "pkg" / "FIXED.txt").read_text()),
                             (0, ["A"], "A"))
            gate = commands.cmd_gate(commands.Context(out, None), None, 60)
            self.assertEqual({b["id"]: b["state"] for b in gate["bugs"]}, {"A": "closed", "B": "waived"})

    def test_an_accepted_fix_of_the_whole_file_stays_after_a_waiver(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner())
            commands.cmd_waive(commands.Context(out, None), "B", "by design", None)
            r = run_fix(out, MarkRunner())
            self.assertEqual((r["reused"], r["worktrees"][0]["bugs"]), (1, ["A", "B"]))

    def test_an_accepted_fix_of_each_bug_that_needs_one_stays_after_one_more_waiver(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            bugs = json.loads((out / "confirmed.json").read_text())
            bugs.append(dict(bugs[1], id="C", repros=[dict(bugs[1]["repros"][0], finding="C")]))
            (out / "confirmed.json").write_text(json.dumps(bugs))
            commands.cmd_waive(commands.Context(out, None), "C", "by design", None)
            self.assertEqual(run_fix(out, MarkRunner())["worktrees"][0]["bugs"], ["A", "B"])
            commands.cmd_waive(commands.Context(out, None), "B", "by design", None)
            r = run_fix(out, MarkRunner("FAIL"))
            self.assertEqual((r["reused"], r["worktrees"][0]["bugs"]), (1, ["A", "B"]))
            gate = commands.cmd_gate(commands.Context(out, None), None, 60)
            self.assertEqual(gate["bugs"][0]["state"], "closed")

    def test_a_waiver_holds_when_the_claims_come_in_another_order(self):
        b = {"id": "A", "claim_keys": ["k1", "k2"]}
        self.assertTrue(commands.waived({"A": {"claim_keys": ["k2", "k1"]}}, b))
        self.assertFalse(commands.waived({"A": {"claim_keys": ["k1"]}}, b))

    def test_a_waiver_and_a_new_base_give_a_new_run(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            run_fix(out, MarkRunner())
            commands.cmd_waive(commands.Context(out, None), "B", "by design", None)
            repo = Path(t).resolve() / "repo"
            (repo / "later.txt").write_text("x\n")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "b")
            r = commands.cmd_fix(commands.Context(out, MarkRunner()), head(repo), None, None, None, None, mutants=0)
            self.assertEqual((r["worker_runs"], r["worktrees"][0]["bugs"]), (1, ["A"]))

    def test_a_test_beside_the_module_of_a_file_path_is_in_the_write_scope(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            repo = Path(t).resolve() / "repo"
            (repo / "pkg" / "test_mod.py").write_text("import pkg.mod\n")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "b")
            audit = json.loads((out / "audit.json").read_text())
            audit.update(commit=head(repo), paths=["pkg/mod.py"])
            (out / "audit.json").write_text(json.dumps(audit))
            run_fix(out, MarkRunner())
            spec = json.loads((out / "fixinfo" / "pkg-mod" / "spec.json").read_text())
            self.assertIn("pkg/test_mod.py", spec["scope"])

    def test_the_new_test_goes_into_the_tests_folder_in_the_spelling_of_the_commit(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            repo = Path(t).resolve() / "repo"
            (repo / "Tests").mkdir()
            (repo / "Tests" / "test_mod.py").write_text("import pkg.mod\n")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "b")
            audit = json.loads((out / "audit.json").read_text())
            audit.update(commit=head(repo))
            (out / "audit.json").write_text(json.dumps(audit))
            run_fix(out, MarkRunner())
            spec = json.loads((out / "fixinfo" / "pkg-mod" / "spec.json").read_text())
            self.assertEqual((spec["test_file"], spec["tests_dir"]), ("Tests/test_hpfix_pkg_mod.py", "Tests"))
            self.assertIn("Tests/**", spec["scope"])

    def test_the_target_of_a_related_test_link_is_in_the_write_scope(self):
        if os.name == "nt":
            self.skipTest("a link needs a privilege on Windows")
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            repo = Path(t).resolve() / "repo"
            (repo / "qa").mkdir()
            (repo / "qa" / "mod_checks.py").write_text("import pkg.mod\n")
            (repo / "pkg" / "test_mod.py").symlink_to("../qa/mod_checks.py")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "b")
            audit = json.loads((out / "audit.json").read_text())
            audit.update(commit=head(repo))
            (out / "audit.json").write_text(json.dumps(audit))
            run_fix(out, MarkRunner())
            spec = json.loads((out / "fixinfo" / "pkg-mod" / "spec.json").read_text())
            self.assertIn("qa/mod_checks.py", spec["scope"])

    def test_the_real_folder_of_a_linked_test_folder_is_in_the_write_scope(self):
        if os.name == "nt":
            self.skipTest("a link needs a privilege on Windows")
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            repo = Path(t).resolve() / "repo"
            (repo / "shared_tests").mkdir()
            (repo / "shared_tests" / "test_mod.py").write_text("import pkg.mod\n")
            (repo / "pkg" / "tests").symlink_to("../shared_tests")
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "b")
            audit = json.loads((out / "audit.json").read_text())
            audit.update(commit=head(repo))
            (out / "audit.json").write_text(json.dumps(audit))
            run_fix(out, MarkRunner())
            spec = json.loads((out / "fixinfo" / "pkg-mod" / "spec.json").read_text())
            self.assertIn("shared_tests/test_mod.py", spec["scope"])

    def test_only_fixes_a_waived_bug(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            commands.cmd_waive(commands.Context(out, None), "B", "by design", None)
            r = run_fix(out, MarkRunner(), ["B"])
            self.assertEqual(r["worktrees"][0]["bugs"], ["B"])


class FixSlugOnlyTest(unittest.TestCase):
    def test_two_files_with_one_plain_slug_fixed_one_at_a_time_keep_both_fixes(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/a_b.py", "pkg/a/b.py"])
            first = run_fix(out, MarkRunner(), ["A"])["worktrees"][0]
            second = run_fix(out, MarkRunner(), ["B"])["worktrees"][0]
            self.assertNotEqual(first["worktree"], second["worktree"])
            self.assertEqual((Path(first["worktree"]) / "pkg" / "FIXED.txt").read_text().split(), ["A"])

    def test_a_file_with_no_twin_keeps_its_plain_slug_with_only(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/a_b.py", "pkg/c.py"])
            self.assertEqual(run_fix(out, MarkRunner(), ["A"])["worktrees"][0]["slug"], "pkg-a-b")


class FixReportTest(unittest.TestCase):
    def test_a_fix_that_the_judge_rejects_is_not_ok(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            r = run_fix(out, MarkRunner("FAIL"))
            self.assertEqual((r["ok"], r["worktrees"][0]["check"], r["worktrees"][0]["judge"]), (False, "accept", "FAIL"))

    def test_a_fix_that_the_judge_passes_is_ok(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            self.assertTrue(run_fix(out, MarkRunner())["ok"])

    def test_bytecode_of_a_test_run_is_not_a_new_file(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            runner = MarkRunner(extra=("pkg/__pycache__/mod.cpython-312.pyc", "pkg/old.pyc", ".pytest_cache/v/x"))
            self.assertEqual(sorted(run_fix(out, runner)["worktrees"][0]["new_files"]),
                             ["pkg/FIXED.txt", "tests/test_hpfix_pkg_mod.py"])

    def test_a_new_file_of_the_worker_with_cache_in_its_name_is_a_new_file(self):
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), ["pkg/mod.py"])
            runner = MarkRunner(extra=("pkg/pycache_notes.txt",))
            self.assertEqual(sorted(run_fix(out, runner)["worktrees"][0]["new_files"]),
                             ["pkg/FIXED.txt", "pkg/pycache_notes.txt", "tests/test_hpfix_pkg_mod.py"])


class EmptyChangeRunner:
    def run(self, graph, folder):
        (folder / "findings.json").write_text("[]")
        (folder / "promises.json").write_text("[]")
        return {"status": "pass", "cost_usd": 0, "seconds": 0}


class ChangePathsTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()
        self.repo = self.root / "repo"
        self.repo.mkdir()
        git(self.repo, "init", "-q", "-b", "main")
        for value in (1, 2):
            for name in ("a", "b"):
                (self.repo / name).mkdir(exist_ok=True)
                (self.repo / name / "__init__.py").write_text("X = %d\n" % value)
            git(self.repo, "add", "-A")
            git(self.repo, "commit", "-q", "-m", str(value))
        self.ctx = commands.Context(self.root / "out", EmptyChangeRunner())

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def change(self, paths: list) -> dict:
        commands.cmd_init(self.ctx, str(self.repo), "HEAD", paths, sys.executable, None)
        return commands.cmd_change(self.ctx, "HEAD~1..HEAD", None, 10, max_promises=0)

    def test_an_init_with_other_paths_gets_a_new_survey(self):
        self.change(["a"])
        r = self.change(["b"])
        run = json.loads((self.ctx.out / "change.json").read_text())["runs"][0]
        diff = (self.ctx.out / "runs" / run / "change.diff").read_bytes()
        self.assertEqual((r["worker_runs"], r["reused"], b"b/__init__.py" in diff), (1, 0, True))

    def test_the_same_paths_reuse_the_survey(self):
        self.change(["a"])
        r = self.change(["a"])
        self.assertEqual((r["worker_runs"], r["reused"]), (0, 1))


class ProjectPathRunner:
    def __init__(self, file: str, module: str):
        self.file, self.module = file, module

    def run(self, graph, folder):
        item = {"n": 1, "file": self.file, "function": "f", "claim": "f is wrong", "expected": "1"}
        (folder / "findings.json").write_text(json.dumps([item]))
        (folder / "promises.json").write_text("[]")
        (folder / "finding_1.py").write_text("def run():\n    from %s import f\n    return repr(f())\n" % self.module)
        return {"status": "pass", "cost_usd": 0, "seconds": 0}


class ChangeProjectFolderTest(unittest.TestCase):
    def finding(self, top: str, file: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo = Path(t).resolve() / "repo"
            (repo / top).mkdir(parents=True)
            git(repo, "init", "-q", "-b", "main")
            (repo / top / "__init__.py").write_text("")
            for value in (1, 2):
                (repo / top / "mod.py").write_text("def f():\n    return %d\n" % value)
                git(repo, "add", "-A")
                git(repo, "commit", "-q", "-m", str(value))
            ctx = commands.Context(Path(t).resolve() / "out", ProjectPathRunner(file, top + ".mod"))
            commands.cmd_init(ctx, str(repo), "HEAD", [top], sys.executable, None)
            commands.cmd_change(ctx, "HEAD~1..HEAD", None, 30, max_promises=0)
            row = json.loads((ctx.out / "change.json").read_text())["findings"][0]
            return row["file"], row["grade"]

    def test_a_real_top_folder_named_project_keeps_its_name(self):
        self.assertEqual(self.finding("project", "project/mod.py"), ("project/mod.py", 1))

    def test_the_folder_of_the_worker_is_still_removed(self):
        self.assertEqual(self.finding("pkg", "project/pkg/mod.py"), ("pkg/mod.py", 1))


class RemovedWorktreeTest(GateCase):
    def record(self, rid: str, tree) -> None:
        rec = {"run": rid, "bugs": ["b1"], "check": {"verdict": "accept"}, "judge": "PASS"}
        if tree is not None:
            rec["tree"] = str(tree)
        self.put(f"records/{rid}.json", rec)
        self.put("fix.json", {"runs": [rid]})

    def test_a_listed_fix_whose_worktree_is_removed_is_no_fix(self):
        self.record("1", self.out / "fix" / "removed")
        self.assertEqual(commands.fix_records(commands.Context(self.out, None), {"runs": ["1"]}), [])

    def test_a_listed_fix_with_its_worktree_or_with_no_worktree_stays(self):
        (self.out / "fix" / "kept").mkdir(parents=True)
        self.record("1", self.out / "fix" / "kept")
        self.record("2", None)
        runs = commands.fix_records(commands.Context(self.out, None), {"runs": ["1", "2"]})
        self.assertEqual([r["run"] for r in runs], ["1", "2"])

    def status(self, tree: Path) -> tuple:
        self.put("imports.json", {"runs": [], "findings": [{"id": "f1", "grade": 1}]})
        self.put("verify.json", {"runs": [], "claims": [{"id": "f1", "grade": 2}]})
        self.put("confirmed.json", [{"id": "b1", "repros": [{"finding": "f1"}]}])
        self.record("1", tree)
        s = commands.cmd_status(commands.Context(self.out, None))
        return s["grades"]["3"], [x for x in s["not_done"] if x.startswith("fix:")]

    def test_status_does_not_count_a_fix_whose_worktree_is_removed(self):
        self.assertEqual(self.status(self.out / "fix" / "removed"),
                         (0, ["fix: 1 confirmed bugs have no accepted fix with a PASS judge"]))

    def test_status_counts_a_fix_in_its_worktree(self):
        (self.out / "fix" / "kept").mkdir(parents=True)
        self.assertEqual(self.status(self.out / "fix" / "kept"), (1, []))


class LadderWorker:
    """Reviewer, verifier and fix worker of a whole ladder. `stop` interrupts the fix worker."""
    claim, verdict, stop = "claim A", "real", False

    def run(self, graph, folder):
        folder = Path(folder)
        if (folder / "claims.json").exists():
            ks = json.loads((folder / "claims.json").read_text())
            (folder / "verdicts.json").write_text(json.dumps([{"k": x["k"], "verdict": self.verdict} for x in ks]))
        elif (folder / ".git").exists():
            if self.stop:
                raise KeyboardInterrupt
            (folder / "pkg" / "m.py").write_text("def f():\n    return 2\n")
            (folder / "tests").mkdir(exist_ok=True)
            (folder / "tests" / "test_hpfix_pkg_m.py").write_text("")
            return {"status": "pass", "steps": [{"node": "review", "verdict": "PASS"}]}
        else:
            (folder / "findings.json").write_text(json.dumps([{"n": 1, "claim": self.claim, "expected": "2"}]))
            (folder / "finding_1.py").write_text("def run():\n    from pkg.m import f\n    return repr(f())\n")
        return {"status": "pass"}


class LadderCase(unittest.TestCase):
    """A repository with pkg/m.py and an audit folder with one target, f."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name).resolve()
        self.worker = LadderWorker()
        self.ctx = commands.Context(self.root / "out", self.worker)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def start(self, source: str = "def f():\n    return 1\n") -> None:
        self.repo = make_repo(self.root, {"pkg/__init__.py": "", "pkg/m.py": source})
        commands.cmd_init(self.ctx, str(self.repo), "HEAD", None, sys.executable, "{python} {tests}")
        t = {"id": "t1", "file": "pkg/m.py", "function": "f", "nth": 1, "of": 1, "lines": [1, 2], "top": "pkg"}
        (self.ctx.out / "targets.json").write_text(json.dumps({"targets": [t]}))

    def review(self, claim: str, redo: bool = False) -> None:
        self.ctx.redo, self.worker.claim = redo, claim
        commands.cmd_review(self.ctx, None, False, 1, 60)

    def gate(self, ref=None) -> tuple:
        g = commands.cmd_gate(self.ctx, ref, 60)
        return g["verdict"], [r["state"] for r in g["bugs"]], g["incomplete"]


class GateRedoTest(LadderCase):
    def test_a_new_claim_under_an_old_finding_id_leaves_the_audit_incomplete(self):
        self.start()
        self.worker.verdict = "intended"
        self.review("claim A")
        commands.cmd_verify(self.ctx, None)
        self.review("claim B, never verified", redo=True)
        self.assertEqual(self.gate(), ("fail", [], ["verify: 1 findings have no verdict (run `verify` again)"]))

    def test_the_same_claim_after_a_redo_is_still_judged(self):
        self.start()
        self.worker.verdict = "intended"
        self.review("claim A")
        commands.cmd_verify(self.ctx, None)
        self.review("claim A", redo=True)
        self.assertEqual(self.gate(), ("pass", [], []))

    def waived_then(self, claim: str) -> tuple:
        self.start()
        self.review("claim A")
        commands.cmd_verify(self.ctx, None)
        bug = json.loads((self.ctx.out / "confirmed.json").read_text())[0]["id"]
        commands.cmd_waive(self.ctx, bug, "claim A is acceptable", None)
        self.review(claim, redo=True)
        commands.cmd_verify(self.ctx, None)
        return self.gate()[:2]

    def test_a_waiver_does_not_waive_another_bug_under_the_same_id(self):
        self.assertEqual(self.waived_then("claim B, a different bug"), ("fail", ["open"]))

    def test_a_waiver_still_waives_the_same_bug(self):
        self.assertEqual(self.waived_then("claim A"), ("pass", ["waived"]))


class GatePathResultTest(LadderCase):
    SOURCE = "import os\n\n\ndef f():\n    return os.path.join(os.path.dirname(__file__), '{}.cfg')\n"

    def ladder(self) -> None:
        self.start(self.SOURCE.format("wrong"))
        self.review("claim A")
        commands.cmd_verify(self.ctx, None)

    def test_a_result_with_a_path_of_the_tree_is_the_old_result_on_the_audited_commit(self):
        self.ladder()
        self.assertEqual(self.gate("HEAD")[:2], ("fail", ["open"]))

    def test_a_result_with_another_path_on_a_new_commit_closes_the_bug(self):
        self.ladder()
        (self.repo / "pkg" / "m.py").write_text(self.SOURCE.format("right"))
        git(self.repo, "commit", "-q", "-am", "fix")
        self.assertEqual(self.gate("HEAD")[:2], ("pass", ["closed"]))


class InterruptedFixTest(LadderCase):
    def fixed(self) -> None:
        self.start()
        self.review("claim A")
        commands.cmd_verify(self.ctx, None)
        commands.cmd_fix(self.ctx, None, None, None, None, None, mutants=0)
        self.assertEqual(self.gate()[:2], ("pass", ["closed"]))

    def test_an_interrupted_fix_run_leaves_the_bug_open(self):
        self.fixed()
        self.worker.stop = True
        with self.assertRaises(KeyboardInterrupt):
            commands.cmd_fix(self.ctx, None, None, None, None, "other rules", mutants=0)
        self.assertEqual(self.gate()[:2], ("fail", ["open"]))

    def test_an_interrupted_fix_run_with_the_same_run_id_leaves_the_bug_open(self):
        self.fixed()
        self.worker.stop, self.ctx.redo = True, True
        with self.assertRaises(KeyboardInterrupt):
            commands.cmd_fix(self.ctx, None, None, None, None, None, mutants=0)
        self.assertEqual(self.gate()[:2], ("fail", ["open"]))
        # The next call without --redo does not reuse the stored record over the unfixed worktree.
        self.worker.stop, self.ctx.redo = False, False
        r = commands.cmd_fix(self.ctx, None, None, None, None, None, mutants=0)
        self.assertEqual((r["worker_runs"], r["reused"]), (1, 0))
        self.assertEqual(self.gate()[:2], ("pass", ["closed"]))

    def test_a_finished_fix_run_with_the_same_run_id_is_reused(self):
        self.fixed()
        r = commands.cmd_fix(self.ctx, None, None, None, None, None, mutants=0)
        self.assertEqual((r["worker_runs"], r["reused"]), (0, 1))
        self.assertEqual(self.gate()[:2], ("pass", ["closed"]))

    def test_a_finished_second_fix_run_closes_the_bug(self):
        self.fixed()
        commands.cmd_fix(self.ctx, None, None, None, None, "other rules", mutants=0)
        self.assertEqual(self.gate()[:2], ("pass", ["closed"]))


def two_commits(root: Path) -> Path:
    repo = root / "repo"
    (repo / "pkg").mkdir(parents=True)
    git(repo, "init", "-q", "-b", "main")
    for n, message in ((1, "first"), (2, "second")):
        (repo / "pkg" / "m.py").write_text(f"def f():\n    return {n}\n")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", message)
    return repo


class RangeRefsTest(unittest.TestCase):
    def test_a_search_ref_gives_the_commit_id_and_its_source(self):
        with tempfile.TemporaryDirectory() as t:
            repo = two_commits(Path(t))
            a, b = commands.range_refs(repo, ":/first..HEAD")
            self.assertEqual((b, commands.git_source(repo, a, "pkg/m.py")), (head(repo), "def f():\n    return 1\n"))

    def test_a_negated_ref_is_a_usage_error(self):
        with tempfile.TemporaryDirectory() as t:
            repo = two_commits(Path(t))
            for changed in ("^HEAD~1..HEAD", "HEAD~1..^HEAD"):
                with self.assertRaises(UsageError, msg=changed):
                    commands.range_refs(repo, changed)

    def test_a_plain_range_gives_the_two_commit_ids(self):
        with tempfile.TemporaryDirectory() as t:
            repo = two_commits(Path(t))
            a, b = commands.range_refs(repo, "HEAD~1..")
            self.assertEqual((len(a), b), (40, head(repo)))
            self.assertNotEqual(a, b)


class CommitOfTest(unittest.TestCase):
    def test_an_exclusion_is_not_a_commit(self):
        with tempfile.TemporaryDirectory() as t:
            repo = two_commits(Path(t))
            self.assertEqual([commands.commit_of(repo, r) for r in ("^HEAD", "^HEAD~1", "^:/first")], [None, None, None])

    def test_a_ref_with_a_caret_suffix_is_still_a_commit(self):
        with tempfile.TemporaryDirectory() as t:
            repo = two_commits(Path(t))
            self.assertEqual(commands.commit_of(repo, "HEAD^"), commands.commit_of(repo, ":/first"))


class TargetsChangedRefTest(unittest.TestCase):
    def targets(self, rename: str = "", end: str = "HEAD", start: str = "HEAD~1") -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo = two_commits(Path(t))
            if rename:
                git(repo, "mv", "pkg/m.py", rename)
                git(repo, "commit", "-q", "-m", "tip")
            out = Path(t) / "out"
            out.mkdir()
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": head(repo), "paths": ["pkg"]}))
            r = commands.cmd_targets(commands.Context(out, None), f"{start}..{end}", None, None, 150, None)
            return r["targets"], r["skipped"]

    def test_a_search_ref_at_the_end_of_the_range_gives_the_changed_function(self):
        self.assertEqual(self.targets(end=":/second"), (["pkg/m.py:f"], []))

    def test_a_search_ref_at_the_start_of_the_range_gives_the_changed_function(self):
        self.assertEqual(self.targets(start=":/first"), (["pkg/m.py:f"], []))

    def test_a_python_file_renamed_to_another_type_lists_its_functions_as_removed(self):
        self.assertEqual(self.targets("pkg/m.txt"), ([], [{"file": "pkg/m.py", "function": "f", "reason": "removed"}]))

    def test_a_python_file_renamed_to_a_python_file_lists_no_removal(self):
        self.assertEqual(self.targets("pkg/n.py"), ([], []))


class InitAgainTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo = make_repo(root, {"src/pkg/__init__.py": "x = 1\n", "src/other/__init__.py": "y = 1\n",
                                     "top/__init__.py": "z = 1\n"})
        self.ctx = commands.Context(root / "out", None)
        commands.cmd_init(self.ctx, str(self.repo), "HEAD", ["src/pkg"], sys.executable, "{python} -m unittest {tests}", "src")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def init(self, **options) -> tuple:
        args = {"paths": None, "test_cmd": None, "import_root": None}
        args.update(options)
        a = commands.cmd_init(self.ctx, str(self.repo), "HEAD", args["paths"], sys.executable, args["test_cmd"],
                              args["import_root"])["audit"]
        return a.get("import_root"), a["paths"], a["test_cmd"]

    def test_the_repair_of_project_python_keeps_the_options_of_the_audit(self):
        self.assertEqual(self.init(), ("src", ["src/pkg"], "{python} -m unittest {tests}"))

    def test_given_options_still_win(self):
        self.assertEqual(self.init(paths=["src/other"], test_cmd="{python} {tests}"),
                         ("src", ["src/other"], "{python} {tests}"))

    def test_the_stored_import_root_given_again_keeps_the_paths(self):
        for root in ("src", "./src/"):
            self.assertEqual(self.init(import_root=root)[:2], ("src", ["src/pkg"]), root)

    def test_another_import_root_finds_its_own_packages(self):
        self.assertEqual(self.init(import_root=".")[:2], (None, ["top"]))


class SurveyDoneTest(unittest.TestCase):
    def done(self, promises) -> bool:
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "promises.json").write_text(json.dumps(promises), encoding="utf-8")
            return commands.survey_done({"part": "survey", "folder": d})

    def test_a_list_with_no_usable_statement_is_not_done(self):
        for promises in (["The report lists each failed run."], [{"from": "x"}], [{"promise": "  "}]):
            self.assertFalse(self.done(promises), promises)

    def test_an_empty_list_or_a_list_with_a_statement_is_done(self):
        for promises in ([], [{"promise": "The report lists each failed run."}], ["x", {"promise": "y"}]):
            self.assertTrue(self.done(promises), promises)


class UnjudgedTest(unittest.TestCase):
    def test_an_entry_with_a_k_that_is_no_number_is_no_verdict(self):
        for k in ([1], {"a": 1}):
            self.assertTrue(commands.unjudged({"verdicts": [{"k": k, "verdict": "real"}]}, [{"k": 1}]))

    def test_the_last_entry_for_a_claim_is_its_verdict(self):
        verdicts = [{"k": 1, "verdict": "real"}, {"k": 1, "verdict": "maybe"}]
        self.assertTrue(commands.unjudged({"verdicts": verdicts}, [{"k": 1}]))
        self.assertFalse(commands.unjudged({"verdicts": verdicts[::-1]}, [{"k": 1}]))

    def test_a_valid_verdict_for_each_claim_is_judged(self):
        self.assertFalse(commands.unjudged({"verdicts": [{"k": 1, "verdict": "real"}, {"k": 2, "verdict": "intended"}]},
                                           [{"k": 1}, {"k": 2}]))

    def test_verify_with_a_list_as_k_reports_a_failed_run(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()

            class Runner:
                def run(self, graph, folder):
                    (folder / "verdicts.json").write_text(json.dumps([{"k": [1], "verdict": "real"}]))
                    return {"status": "failed"}

            verify_folder(out, "claim one")
            # The record is stored, so the second call reads it in `unjudged` and runs the verifiers again.
            for _ in range(2):
                r = commands.cmd_verify(commands.Context(out, Runner()), None)
                self.assertEqual((r["ok"], r["reused"], len(r["failed_runs"])), (False, 0, r["worker_runs"]))


class StatusClaimKeyTest(unittest.TestCase):
    def status(self, verified_claim: str, key=None) -> tuple:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "r.py").write_text("def run():\n    return 1\n")
            finding = {"id": "r1-1", "target": "t", "file": "m.py", "claim": "a claim", "expected": "2",
                       "repro": str(out / "r.py"), "grade": 1}
            claim = {"id": "r1-1", "target": "t", "file": "m.py", "grade": 2, "claim": verified_claim,
                     "verdicts": {"a": "real", "b": "real"}}
            if key is not None:
                claim["claim_key"] = commands.claim_key(finding) if key == "same" else key
            (out / "audit.json").write_text(json.dumps({"repo": "repo", "commit": "abc"}))
            (out / "imports.json").write_text(json.dumps({"runs": [], "findings": [finding]}))
            (out / "verify.json").write_text(json.dumps({"models": ["a", "b"], "staged": True, "claims": [claim]}))
            (out / "confirmed.json").write_text("[]")
            s = commands.cmd_status(commands.Context(out, None))
            return s["grades"]["2"], s["not_done"]

    def test_a_verdict_of_another_claim_text_is_no_verdict(self):
        self.assertEqual(self.status("an old claim"), (0, ["verify: 1 findings have no verdict (run `verify` again)"]))

    def test_a_verdict_of_another_claim_key_is_no_verdict(self):
        self.assertEqual(self.status("a claim", "another key"),
                         (0, ["verify: 1 findings have no verdict (run `verify` again)"]))

    def test_a_verdict_of_the_same_claim_counts(self):
        self.assertEqual(self.status("a claim"), (1, []))
        self.assertEqual(self.status("a claim", "same"), (1, []))


class CommitTreeTest(unittest.TestCase):
    def test_an_interrupted_write_is_written_again_by_the_next_call(self):
        with tempfile.TemporaryDirectory() as t:
            repo = make_repo(Path(t), {"m.py": "x = 1\n"})
            ctx = commands.Context(Path(t) / "out", None)
            from hpflow import common
            real = common.git

            def interrupted(where, *args, **kw):
                if "checkout-index" in args:
                    raise KeyboardInterrupt
                return real(where, *args, **kw)

            # `write_commit` is in hpflow.common, and it calls git there.
            common.git = interrupted
            try:
                with self.assertRaises(KeyboardInterrupt):
                    commands.commit_tree(ctx, repo, head(repo), ["m.py"], "gate")
            finally:
                common.git = real
            tree = commands.commit_tree(ctx, repo, head(repo), ["m.py"], "gate")
            self.assertEqual(sorted(p.name for p in tree.iterdir()), ["m.py"])

    def attribute_repo(self, root: Path) -> tuple:
        repo = root / "repo"
        repo.mkdir()
        git(repo, "init", "-q", "-b", "main")
        git(repo, "config", "core.autocrlf", "false")
        (repo / "m.txt").write_bytes(b"x\ny\n")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "one")
        old = head(repo)
        (repo / ".gitattributes").write_bytes(b"*.txt eol=crlf\n")
        git(repo, "add", "-A")
        git(repo, "commit", "-q", "-m", "two")
        return repo, old

    def test_an_old_commit_does_not_take_an_attribute_of_the_work_tree(self):
        with tempfile.TemporaryDirectory() as t:
            repo, old = self.attribute_repo(Path(t))
            tree = commands.commit_tree(commands.Context(Path(t) / "out", None), repo, old, ["m.txt"], "base")
            self.assertEqual((tree / "m.txt").read_bytes(), b"x\ny\n")

    def test_a_commit_with_the_attribute_keeps_it(self):
        with tempfile.TemporaryDirectory() as t:
            repo, _ = self.attribute_repo(Path(t))
            tree = commands.commit_tree(commands.Context(Path(t) / "out", None), repo, head(repo), ["m.txt"], "base")
            self.assertEqual((tree / "m.txt").read_bytes(), b"x\r\ny\r\n")


# ---------------------------------------------------------------- the fourteen bugs of the audit delta 2


def gitc(where: Path, *args: str) -> str:
    """git with an identity of its own in each commit."""
    return subprocess.run(["git", "-C", str(where), "-c", "user.name=t", "-c", "user.email=t@localhost",
                           "-c", "commit.gpgsign=false", *args],
                          check=True, capture_output=True, text=True, env=ENV).stdout.strip()


def commit_files(repo: Path, files: dict) -> str:
    for name, text in files.items():
        (repo / name).parent.mkdir(parents=True, exist_ok=True)
        (repo / name).write_bytes(text.encode("utf-8"))
    if not (repo / ".git").exists():
        gitc(repo, "init", "-q")
    gitc(repo, "add", "-A")
    gitc(repo, "commit", "-q", "-m", "c")
    return gitc(repo, "rev-parse", "HEAD")


def put(out: Path, name: str, data) -> None:
    (out / name).parent.mkdir(parents=True, exist_ok=True)
    (out / name).write_text(json.dumps(data), encoding="utf-8")


class FixKeepsUserCommitTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo, self.out = root / "repo", root / "out"
        self.out.mkdir()
        commit = commit_files(self.repo, {"m.py": "x = 1\n"})
        put(self.out, "audit.json", {"repo": str(self.repo), "commit": commit, "paths": ["m.py"], "python": sys.executable,
                                     "test_cmd": "{python} -m unittest {tests}"})
        self.bug(["k1"])
        self.ctx = commands.Context(out=self.out, runner=FixRunner())

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def bug(self, keys: list) -> None:
        put(self.out, "confirmed.json", [{"id": "b1", "file": "m.py", "function": "f", "claims": [1], "what_goes_wrong": "w",
                                          "claim": "c", "result_now": "r", "caller": "c", "fix_idea": "i", "repros": [],
                                          "claim_keys": keys}])

    def fix(self) -> dict:
        return commands.cmd_fix(self.ctx, None, None, None, None, None, mutants=0)

    def test_a_committed_fix_stays_on_its_branch(self):
        first = self.fix()["worktrees"][0]
        tree, branch = Path(first["worktree"]), first["branch"]
        (tree / "m.py").write_text("x = 2\n")
        gitc(tree, "commit", "-q", "-am", "the fix")
        mine = gitc(tree, "rev-parse", "HEAD")
        gitc(self.repo, "worktree", "remove", "--force", str(tree))
        again = self.fix()["worktrees"][0]
        self.assertIn(f"the branch {branch} has commits", again["error"])
        self.assertIn(branch, gitc(self.repo, "branch", "--contains", mine, "--format=%(refname:short)").split())

    def test_a_branch_with_no_commit_of_the_user_is_built_again(self):
        first = self.fix()["worktrees"][0]
        gitc(self.repo, "worktree", "remove", "--force", first["worktree"])
        again = self.fix()
        self.assertEqual((again["worker_runs"], again["worktrees"][0]["error"]), (1, None))
        self.assertTrue(Path(first["worktree"]).is_dir())

    def test_other_claims_under_the_bug_id_get_a_new_fix_run(self):
        self.fix()
        rid = commands.read_json(self.out / "fix.json")["runs"][0]
        self.assertEqual(commands.read_json(self.ctx.record_path(rid))["claim_keys"], {"b1": ["k1"]})
        self.bug(["k2"])
        self.assertEqual(self.fix()["worker_runs"], 1)

    def test_the_same_claims_reuse_the_fix_run(self):
        self.fix()
        self.assertEqual(self.fix()["worker_runs"], 0)

    def test_a_fix_record_of_the_older_hpflow_keeps_its_worktree(self):
        # A record with no claim keys, as the earlier hpflow wrote it, and an uncommitted fix in its worktree.
        tree = Path(self.fix()["worktrees"][0]["worktree"])
        rid = commands.read_json(self.out / "fix.json")["runs"][0]
        rec = commands.read_json(self.ctx.record_path(rid))
        del rec["claim_keys"]
        put(self.out, f"records/{rid}.json", rec)
        (tree / "m.py").write_text("x = 2\n")
        self.assertEqual(self.fix()["worker_runs"], 0)
        self.assertEqual((tree / "m.py").read_text(), "x = 2\n")

    def test_a_branch_error_names_the_ways_out_and_keeps_the_record(self):
        first = self.fix()["worktrees"][0]
        tree = Path(first["worktree"])
        gitc(tree, "commit", "-q", "--allow-empty", "-m", "the fix")
        gitc(self.repo, "worktree", "remove", "--force", str(tree))
        rid = commands.read_json(self.out / "fix.json")["runs"][0]
        error = self.fix()["worktrees"][0]["error"]
        self.assertIn("delete or rename the branch, or give a --base that holds its commits", error)
        self.assertNotIn("merge", error)
        self.assertNotIn("error", commands.read_json(self.ctx.record_path(rid)))


class FixKeepAdapterTest(unittest.TestCase):
    def call(self, only) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            put(out, "audit.json", {"repo": str(out), "commit": "0" * 40, "paths": ["m.py"], "python": sys.executable,
                                    "test_cmd": "{python} {tests}"})
            put(out, "confirmed.json", [{"id": "b1", "file": "m.py"}])
            try:
                commands.cmd_fix(commands.Context(out=out, runner=None, adapter="codex"), None, only, "m", "j", None)
                error = None
            except UsageError as e:
                error = str(e)
            return error, json.loads((out / "audit.json").read_text()).get("adapter")

    def test_a_rejected_only_id_does_not_store_the_adapter(self):
        error, stored = self.call(["no-such-bug"])
        self.assertIn("no confirmed bug", error)
        self.assertIsNone(stored)

    def test_a_call_rejected_for_its_base_does_not_store_the_adapter(self):
        # The ids are valid, so the check of the base is the one that stops it.
        error, stored = self.call(["b1"])
        self.assertIn("is not a commit", error)
        self.assertIsNone(stored)


class ChangeBriefTest(unittest.TestCase):
    def brief(self, files: dict, timeout: float, import_root=None) -> str:
        tasks = []

        class Runner:
            def run(self, graph, folder):
                tasks.append(repr(graph))
                (folder / "findings.json").write_text("[]")
                (folder / "promises.json").write_text("[]")
                return {"status": "pass", "cost_usd": 0, "seconds": 0}

        with tempfile.TemporaryDirectory() as t:
            repo = Path(t).resolve() / "repo"
            mod = next(n for n in files if n.endswith("mod.py"))
            commit_files(repo, dict(files, **{mod: "def f():\n    return 1\n"}))
            commit_files(repo, {mod: "def f():\n    return 2\n"})
            ctx = commands.Context(Path(t).resolve() / "out", Runner())
            commands.cmd_init(ctx, str(repo), "HEAD", None, sys.executable, None, import_root)
            commands.cmd_change(ctx, "HEAD~1..HEAD", None, timeout, max_promises=0)
        return tasks[0]

    def test_a_src_layout_names_its_package_not_the_tests(self):
        task = self.brief({"src/toolkit/__init__.py": "", "src/toolkit/mod.py": "", "tests/__init__.py": ""}, 60, "src")
        self.assertIn("so `import toolkit` works", task)
        self.assertNotIn("so `import tests` works", task)

    def test_a_flat_layout_still_names_its_package(self):
        task = self.brief({"pkg/__init__.py": "", "pkg/mod.py": "", "tests/__init__.py": ""}, 60)
        self.assertIn("so `import pkg` works", task)

    def test_a_short_timeout_gives_a_bound_below_it(self):
        self.assertIn("must return in less than 2 seconds", self.brief({"pkg/__init__.py": "", "pkg/mod.py": ""}, 4))
        self.assertIn("must return in less than 2.5 seconds", self.brief({"pkg/__init__.py": "", "pkg/mod.py": ""}, 5))

    def test_a_long_timeout_keeps_half_of_it(self):
        self.assertIn("must return in less than 30 seconds", self.brief({"pkg/__init__.py": "", "pkg/mod.py": ""}, 60))
        self.assertIn("must return in less than 5 seconds", self.brief({"pkg/__init__.py": "", "pkg/mod.py": ""}, 10))


class FixRecordsOwnerTest(unittest.TestCase):
    def runs(self, listed: list) -> list:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            tree = out / "fix" / "mod"
            tree.mkdir(parents=True)
            for rid, bugs in (("old", ["b1"]), ("new", ["b1", "b2"])):
                put(out, f"records/{rid}.json", {"run": rid, "tree": str(tree), "bugs": bugs,
                                                 "check": {"verdict": "accept"}, "judge": "PASS"})
            put(out, "fixtrees.json", {str(tree): "new"})
            return [r["run"] for r in commands.fix_records(commands.Context(out, None), {"runs": listed})]

    def test_the_owner_counts_when_fix_json_still_lists_the_older_run(self):
        self.assertEqual(self.runs(["old"]), ["new"])

    def test_the_owner_listed_in_fix_json_counts(self):
        self.assertEqual(self.runs(["new"]), ["new"])


class FixOwnersOfOldFoldersTest(unittest.TestCase):
    def owners(self, fixtrees=None) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            x, y = out / "fix" / "x", out / "fix" / "y"
            x.mkdir(parents=True)
            y.mkdir()
            recs = {}
            for rid, tree, hour in (("run1", x, 1), ("run2", x, 2), ("run3", y, 3)):
                recs[rid] = {"run": rid, "tree": str(tree), "bugs": [rid], "finished": "2026-01-01T0%d:00:00" % hour}
                put(out, f"records/{rid}.json", recs[rid])
            put(out, "fix.json", {"runs": ["run3"]})
            if fixtrees is not None:
                put(out, "fixtrees.json", {str(x): fixtrees})
            owners = commands.fix_owners(out)
            return commands.owns_tree(recs["run1"], owners), commands.owns_tree(recs["run2"], owners)

    def test_the_last_record_of_a_worktree_with_no_entry_owns_it(self):
        self.assertEqual(self.owners(), (False, True))

    def test_an_entry_of_fixtrees_json_still_decides(self):
        self.assertEqual(self.owners("run1"), (True, False))


class VerifyBadValuesTest(unittest.TestCase):
    def test_a_verdict_that_is_a_list_is_a_failed_run(self):
        for verdict in (["real"], {"v": "real"}):
            with tempfile.TemporaryDirectory() as t:
                out = Path(t).resolve()

                class Runner:
                    def run(self, graph, folder):
                        (folder / "verdicts.json").write_text(json.dumps([{"k": 1, "verdict": verdict}]))
                        return {"status": "fail"}

                verify_folder(out, "claim one")
                r = commands.cmd_verify(commands.Context(out, Runner()), None)
                self.assertEqual((r["ok"], r["classes"], len(r["failed_runs"])), (False, {"mixed": 1}, 1))
                self.assertTrue((out / "verify.json").is_file())

    def test_a_text_verdict_keeps_its_class(self):
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            verify_folder(out, "claim one")
            r = commands.cmd_verify(commands.Context(out, VerdictRunner()), None)
            self.assertEqual((r["ok"], r["classes"]), (True, {"by_design": 1}))

    def numbers(self, ns: list) -> list:
        from hpflow.common import write_json
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            verify_folder(out, "x")
            write_json(out / "review.json", {"findings": [
                {"id": "100-%s" % n, "run": "100", "n": n, "target": "t", "file": "a.py", "function": "f",
                 "claim": "c%s" % n, "expected": "2", "result": "'1'", "grade": 1, "repro": str(out / "r.py")} for n in ns]})
            commands.cmd_verify(commands.Context(out, VerdictRunner()), None)
            return [c["id"] for c in sorted(commands.read_json(out / "verify.json")["claims"], key=lambda c: c["k"])]

    def test_a_text_n_beside_a_number_n_is_verified(self):
        self.assertEqual(self.numbers([1, "2"]), ["100-1", "100-2"])

    def test_number_n_keep_their_order(self):
        self.assertEqual(self.numbers([10, 2]), ["100-2", "100-10"])


class InitKeepsPythonTest(unittest.TestCase):
    def test_a_second_init_keeps_the_stored_python(self):
        from hpflow.common import WINDOWS, write_python_shims
        with tempfile.TemporaryDirectory() as t:
            root = Path(t).resolve()
            repo = root / "repo"
            commit_files(repo, {"pkg/__init__.py": ""})
            shim = write_python_shims(root / "shim", sys.executable) / ("python.cmd" if WINDOWS else "python")
            ctx = commands.Context(root / "out", None)
            commands.cmd_init(ctx, str(repo), "HEAD", None, str(shim), None)
            self.assertEqual(commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)["audit"]["python"], str(shim))
            # A stored Python that is gone is not kept: the default discovery runs, as before.
            shutil.rmtree(root / "shim")
            self.assertEqual(commands.cmd_init(ctx, str(repo), "HEAD", None, None, None)["audit"]["python"],
                             sys.executable)


class InitOtherCommitTest(unittest.TestCase):
    def gate(self, move: bool) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo, out = Path(t).resolve() / "repo", Path(t).resolve() / "out"
            commit_files(repo, {"pkg/__init__.py": "def f():\n    return 1\n"})
            commands.cmd_init(commands.Context(out, None), str(repo), "HEAD", None, sys.executable, None)
            put(out, "targets.json", {"targets": [{"id": "t1"}]})
            put(out, "records/1.json", {"run": "1", "target": "t1", "targets": ["t1"]})
            put(out, "review.json", {"runs": ["1"], "findings": []})
            if move:
                commit_files(repo, {"pkg/__init__.py": "def f():\n    return 2\n"})
            r = commands.cmd_init(commands.Context(out, None, redo=True), str(repo), "HEAD", None, sys.executable, None)
            g = commands.cmd_gate(commands.Context(out, None), None, 60)
            return g["verdict"], g["incomplete"], r.get("set_aside", {}).get("files")

    def test_the_results_of_the_old_commit_do_not_pass_the_gate(self):
        self.assertEqual(self.gate(True), ("fail", ["targets: not run", "review: not run"], ["targets.json", "review.json"]))

    def test_a_redo_of_the_same_commit_keeps_the_results(self):
        self.assertEqual(self.gate(False), ("pass", [], None))

    def test_a_second_move_away_from_a_commit_keeps_the_first_results(self):
        with tempfile.TemporaryDirectory() as t:
            repo, out = Path(t).resolve() / "repo", Path(t).resolve() / "out"
            a = commit_files(repo, {"pkg/__init__.py": "x = 1\n"})
            b = commit_files(repo, {"pkg/__init__.py": "x = 2\n"})
            folders = []
            for n, ref in enumerate((a, b, a, b)):
                if n:
                    put(out, "waivers.json", {"bug": {"reason": "r%d" % n}})
                r =commands.cmd_init(commands.Context(out, None, redo=True), str(repo), ref, None, sys.executable, None)
                if "set_aside" in r:
                    folders.append(Path(r["set_aside"]["folder"]))
            self.assertEqual([f.name for f in folders], [a[:12], b[:12], a[:12] + "-2"])
            self.assertEqual([commands.read_json(f / "waivers.json")["bug"]["reason"] for f in folders], ["r1", "r2", "r3"])


class FixOfOtherClaimsTest(unittest.TestCase):
    """`review --redo` and `verify` can put other claims under an old bug id."""

    def folder(self, out: Path, record_keys, bug_keys, verified_claim: str = "new claim") -> None:
        put(out, "audit.json", {"repo": str(out), "commit": "a" * 40, "paths": ["m.py"]})
        put(out, "targets.json", {"targets": [{"id": "t"}]})
        put(out, "records/r1.json", {"run": "r1", "target": "t"})
        put(out, "review.json", {"runs": ["r1"], "findings": [{"id": "r1-1", "claim": "new claim", "grade": 1}]})
        put(out, "verify.json", {"runs": [], "models": ["a", "b"], "claims": [
            {"id": "r1-1", "target": "t", "claim": verified_claim, "grade": 2, "verdicts": {"a": "real", "b": "real"}}]})
        bug = {"id": "bug1", "file": "m.py", "function": "f", "claim": verified_claim,
               "repros": [{"finding": "r1-1", "k": 1, "path": str(out / "c.py"), "result_now": "1"}]}
        if bug_keys is not None:
            bug["claim_keys"] = bug_keys
        put(out, "confirmed.json", [bug])
        tree = out / "fix" / "m"
        tree.mkdir(parents=True)
        rec = {"run": "f1", "slug": "m", "tree": str(tree), "bugs": ["bug1"], "check": {"verdict": "accept"}, "judge": "PASS"}
        if record_keys is not None:
            rec["claim_keys"] = {"bug1": record_keys}
        put(out, "records/f1.json", rec)
        put(out, "fix.json", {"runs": ["f1"]})

    def run_both(self, record_keys, bug_keys, verified_claim: str = "new claim") -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            self.folder(out, record_keys, bug_keys, verified_claim)
            s = commands.cmd_status(commands.Context(out, None))
            g = commands.cmd_gate(commands.Context(out, None), None, 60)
            return s["grades"]["3"], g["verdict"], [b["state"] for b in g["bugs"]]

    def test_a_fix_of_other_claims_does_not_close_the_bug(self):
        self.assertEqual(self.run_both(["old"], ["new"]), (0, "fail", ["open"]))

    def test_a_fix_with_no_claim_keys_does_not_close_a_bug_with_keys(self):
        self.assertEqual(self.run_both(None, ["new"]), (0, "fail", ["open"]))

    def test_a_fix_of_the_same_claims_closes_the_bug(self):
        self.assertEqual(self.run_both(["new"], ["new"]), (1, "pass", ["closed"]))

    def test_a_fix_and_a_bug_with_no_claim_keys_still_match(self):
        self.assertEqual(self.run_both(None, None), (1, "pass", ["closed"]))

    def legacy(self, ran_repro: bytes, k: int = 1, result_now: str = "1") -> tuple:
        """A fix record of the earlier hpflow (no claim keys) with the info folder of its run."""
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            self.folder(out, None, ["new"])
            (out / "c.py").write_bytes(b"def run():\n    return '1'\n")
            put(out, "records/f1.json", dict(commands.read_json(out / "records/f1.json"), file="m.py"))
            info = out / "fixinfo" / "m"
            put(out, "fixinfo/m/spec.json", {"file": "m.py", "bugs": [
                {"id": "bug1", "repros": [{"k": k, "file": "bug1_claim_1.py", "result_now": result_now}]}]})
            (info / "bug1_claim_1.py").write_bytes(ran_repro)
            s = commands.cmd_status(commands.Context(out, None))
            g = commands.cmd_gate(commands.Context(out, None), None, 60)
            return s["grades"]["3"], g["verdict"]

    def test_a_fix_of_the_earlier_hpflow_for_the_same_repros_closes_the_bug(self):
        self.assertEqual(self.legacy(b"def run():\n    return '1'\n"), (1, "pass"))

    def test_a_fix_of_the_earlier_hpflow_still_closes_after_a_new_result_or_claim_number(self):
        # A repro can give another repr on a later review run, and another finding can sort first in its group.
        same = b"def run():\n    return '1'\n"
        self.assertEqual(self.legacy(same, result_now="{1, 2}"), (1, "pass"))
        self.assertEqual(self.legacy(same, k=2), (1, "pass"))

    def test_a_fix_of_the_earlier_hpflow_for_other_repros_does_not_close_the_bug(self):
        self.assertEqual(self.legacy(b"def run():\n    return 'other'\n"), (0, "fail"))

    def test_a_finding_with_a_claim_that_no_verifier_read_is_not_fixed(self):
        # The fix matches the confirmed bug, but the finding now holds another claim.
        grade_3, _, _ = self.run_both(None, None, verified_claim="old claim")
        self.assertEqual(grade_3, 0)


class TargetsSameNameTest(unittest.TestCase):
    def targets(self, old: str, new: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo, out = Path(t).resolve() / "repo", Path(t).resolve() / "out"
            out.mkdir()
            a = commit_files(repo, {"pkg/m.py": old})
            b = commit_files(repo, {"pkg/m.py": new})
            put(out, "audit.json", {"repo": str(repo), "commit": b, "paths": ["pkg"]})
            r = commands.cmd_targets(commands.Context(out, None), f"{a}..{b}", None, None, 150, None)
            return r["targets"], r["skipped"]

    def test_an_unchanged_definition_after_a_removed_one_is_no_target(self):
        kept = "def f():\n    return 'second'\n"
        targets, skipped = self.targets("def f():\n    return 'first'\n\n\nX = 1\n\n\n" + kept, "X = 1\n\n\n" + kept)
        self.assertEqual(targets, [])
        self.assertEqual(skipped, [{"file": "pkg/m.py", "function": "f", "reason": "removed"}])

    def test_an_edited_definition_after_an_added_one_is_a_target(self):
        old = "X = 1\n\n\ndef f():\n    a = 1\n    return 2\n"
        new = "def f():\n    return 0\n\n\nX = 1\n\n\ndef f():\n    return 2\n"
        targets, skipped = self.targets(old, new)
        self.assertEqual((targets, skipped), (["pkg/m.py:f", "pkg/m.py:f"], []))

    def test_an_edit_of_one_definition_is_still_its_target(self):
        old = "def f():\n    return 1\n\n\ndef f():\n    return 2\n"
        new = "def f():\n    return 1\n\n\ndef f():\n    return 3\n"
        self.assertEqual(self.targets(old, new), (["pkg/m.py:f"], []))


class FixRefusedRunTest(unittest.TestCase):
    """A run refused for the commits of its branch leaves fix.json as it was for its worktree."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo, self.out = root / "repo", root / "out"
        self.out.mkdir()
        commit = commit_files(self.repo, {"pkg/m.py": "x = 1\n"})
        put(self.out, "audit.json", {"repo": str(self.repo), "commit": commit, "paths": ["pkg"], "python": sys.executable,
                                     "test_cmd": "{python} -m unittest {tests}"})
        put(self.out, "confirmed.json", [
            {"id": i, "file": "pkg/m.py", "function": "f", "claims": [1], "claim_keys": [i], "repros": [],
             "what_goes_wrong": "w", "claim": "c", "result_now": "r", "caller": "c", "fix_idea": "f"} for i in ("b1", "b2")])

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def fix(self, only) -> dict:
        return commands.cmd_fix(commands.Context(self.out, FixRunner()), None, only, None, None, None)

    def listed(self) -> list:
        return [commands.read_json(self.out / "records" / f"{i}.json")["bugs"]
                for i in commands.read_json(self.out / "fix.json")["runs"]]

    def test_a_refused_run_does_not_replace_the_run_that_built_the_worktree(self):
        first = self.fix(None)
        gitc(Path(first["worktrees"][0]["worktree"]), "commit", "-q", "--allow-empty", "-m", "user")
        self.fix(["b1"])
        self.assertEqual(self.listed(), [["b1"]])
        third = self.fix(None)
        self.assertIn("has commits", third["worktrees"][0]["error"])
        self.assertEqual(self.listed(), [["b1"]])

    def test_a_run_that_rebuilds_the_worktree_still_replaces_the_earlier_run(self):
        self.fix(None)
        self.assertEqual(self.listed(), [["b1", "b2"]])
        self.fix(["b1"])
        self.assertEqual(self.listed(), [["b1"]])


class FixOwnerAfterRefusalTest(unittest.TestCase):
    def owner(self, hour_b: int) -> str:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            tree = out / "fix" / "a"
            tree.mkdir(parents=True)
            for rid, bugs, hour in (("runA", ["b1", "b2"], 1), ("runB", ["b1"], hour_b)):
                put(out, f"records/{rid}.json", {"run": rid, "tree": str(tree), "bugs": bugs,
                                                 "finished": "2026-01-01T0%d:00:00" % hour})
            # A 0.7.0 folder (no fixtrees.json) in which fix.json lists a run that did not build the worktree last.
            put(out, "fix.json", {"runs": ["runA"]})
            return commands.fix_owners(out).get(str(tree))

    def test_the_record_that_rebuilt_the_worktree_later_owns_it(self):
        self.assertEqual(self.owner(2), "runB")

    def test_the_listed_run_still_wins_a_tie(self):
        self.assertEqual(self.owner(1), "runA")


class FixOfOlderVerifyTest(unittest.TestCase):
    """`fix` on a confirmed.json with no claim keys stored None for the bug, and a later `verify` added the keys."""

    def folder(self, out: Path, ran: bytes, stored) -> tuple:
        repro = out / "repro.py"
        repro.write_bytes(b"def run():\n    return '1'\n")
        put(out, "fixinfo/a/spec.json", {"file": "a.py", "bugs": [{"id": "b1", "repros": [{"k": 1, "file": "b1_claim_1.py"}]}]})
        (out / "fixinfo" / "a" / "b1_claim_1.py").write_bytes(ran)
        rec = {"slug": "a", "file": "a.py", "bugs": ["b1"], "claim_keys": {"b1": stored},
               "check": {"verdict": "accept"}, "judge": "PASS"}
        bug = {"id": "b1", "claim_keys": ["key1"], "repros": [{"k": 1, "path": str(repro)}]}
        return rec, bug

    def both(self, ran: bytes, stored=None) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            rec, bug = self.folder(out, ran, stored)
            return commands.fix_matches(out, rec, bug), commands.accepted_fixes([rec], [bug], out)

    def test_the_same_repro_files_match(self):
        self.assertEqual(self.both(b"def run():\n    return '1'\n"), (True, {"b1"}))

    def test_other_repro_files_do_not_match(self):
        self.assertEqual(self.both(b"def run():\n    return '2'\n"), (False, set()))

    def test_stored_keys_still_decide(self):
        self.assertEqual(self.both(b"def run():\n    return '1'\n", ["key0"]), (False, set()))
        self.assertEqual(self.both(b"def run():\n    return '1'\n", ["key1"]), (True, {"b1"}))


class InitInterruptedTest(unittest.TestCase):
    def test_an_interrupted_rewrite_is_written_again(self):
        with tempfile.TemporaryDirectory() as t:
            repo = Path(t).resolve() / "repo"
            commit_files(repo, {"pkg/__init__.py": "", "pkg/a.py": "A = 1\n", "extra.py": "B = 1\n"})
            ctx = commands.Context(Path(t).resolve() / "out", None)

            def init(paths) -> dict:
                return commands.cmd_init(ctx, str(repo), "HEAD", paths, sys.executable, None)

            def files() -> list:
                return sorted(p.relative_to(ctx.src).as_posix() for p in ctx.src.rglob("*") if p.is_file())

            self.assertEqual(init(["pkg"])["snapshot"], "written")
            # A near input: a second init with nothing new keeps the snapshot.
            self.assertEqual(init(None)["snapshot"], "kept")
            real = commands.write_commit

            def interrupted(root, commit, paths, dest, index):
                Path(dest, "extra.py").write_text("B = 1\n")
                raise KeyboardInterrupt

            commands.write_commit = interrupted
            try:
                with self.assertRaises(KeyboardInterrupt):
                    init(["extra.py"])
            finally:
                commands.write_commit = real
            report = init(None)
            self.assertEqual((report["snapshot"], report["audit"]["paths"], files()),
                             ("written", ["pkg"], ["pkg/__init__.py", "pkg/a.py"]))
            self.assertEqual(init(None)["snapshot"], "kept")


class TargetsJoinedBodyTest(unittest.TestCase):
    def targets(self, old: str, new: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo, out = Path(t).resolve() / "repo", Path(t).resolve() / "out"
            out.mkdir()
            a = commit_files(repo, {"pkg/m.py": old})
            b = commit_files(repo, {"pkg/m.py": new})
            put(out, "audit.json", {"repo": str(repo), "commit": b, "paths": ["pkg"]})
            r = commands.cmd_targets(commands.Context(out, None), f"{a}..{b}", None, None, 150, None)
            return r["targets"], r["skipped"]

    OLD = "def f(x):\n    x += 1\n\n\ndef g(x):\n    return x * 2\n"

    def test_a_removed_def_line_makes_the_function_above_a_target(self):
        self.assertEqual(self.targets(self.OLD, "def f(x):\n    x += 1\n\n\n    return x * 2\n"),
                         (["pkg/m.py:f"], [{"file": "pkg/m.py", "function": "g", "reason": "removed"}]))

    def test_a_removed_blank_line_between_functions_gives_no_target(self):
        self.assertEqual(self.targets(self.OLD, "def f(x):\n    x += 1\n\ndef g(x):\n    return x * 2\n"), ([], []))

    def test_an_added_function_below_gives_only_its_target(self):
        self.assertEqual(self.targets(self.OLD, self.OLD + "\n\ndef h():\n    return 3\n"), (["pkg/m.py:h"], []))


class TargetsRenamedToPythonTest(unittest.TestCase):
    def renamed(self, old: str, new: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo, out = Path(t).resolve() / "repo", Path(t).resolve() / "out"
            out.mkdir()
            a = commit_files(repo, {old: "def f(x):\n    return x + 1\n"})
            gitc(repo, "mv", old, new)
            gitc(repo, "commit", "-q", "-m", "r")
            b = gitc(repo, "rev-parse", "HEAD")
            put(out, "audit.json", {"repo": str(repo), "commit": b, "paths": ["pkg"]})
            r = commands.cmd_targets(commands.Context(out, None), f"{a}..{b}", None, None, 150, None)
            return r["targets"], r["skipped"]

    def test_a_text_file_renamed_to_python_gives_its_functions(self):
        self.assertEqual(self.renamed("pkg/m.txt", "pkg/m.py"), (["pkg/m.py:f"], []))

    def test_a_python_file_renamed_with_the_same_content_gives_no_target(self):
        self.assertEqual(self.renamed("pkg/m.py", "pkg/n.py"), ([], []))


class OneFindingRunner:
    """A change worker with one finding of the survey and no statements to try."""

    def __init__(self, function: str, repro: str):
        self.function, self.repro = function, repro

    def run(self, graph, folder):
        (folder / "promises.json").write_text("[]")
        (folder / "findings.json").write_text(json.dumps([{"n": 1, "file": "pkg/m.py", "function": self.function,
                                                           "claim": "c", "expected": "e"}]))
        (folder / "finding_1.py").write_text(self.repro)
        return {"status": "pass", "steps": [], "cost_usd": 0, "seconds": 0}


def change_row(old: str, new: str, function: str, repro: str) -> dict:
    with tempfile.TemporaryDirectory() as t:
        repo = Path(t).resolve() / "repo"
        commit_files(repo, {"pkg/__init__.py": "", "pkg/m.py": old})
        commit_files(repo, {"pkg/m.py": new})
        ctx = commands.Context(Path(t).resolve() / "out", OneFindingRunner(function, repro))
        commands.cmd_init(ctx, str(repo), "HEAD", ["pkg"], sys.executable, None)
        commands.cmd_change(ctx, "HEAD~1..HEAD", None, 30, max_promises=0)
        return json.loads((ctx.out / "change.json").read_text())["findings"][0]


class ChangeBasePathTest(unittest.TestCase):
    SOURCE = "def where():\n    return __file__\n"
    REPRO = "def run():\n    from pkg import m\n    return repr(m.where())\n"

    def test_a_source_path_in_the_result_is_no_regression(self):
        row = change_row(self.SOURCE, self.SOURCE + "# changed\n", "where", self.REPRO)
        self.assertEqual(row["grade"], 0)
        self.assertIn("same result on the source before the change", row["reason"])
        self.assertEqual(row["result_base"], row["result"])

    def test_a_new_result_is_still_a_regression(self):
        row = change_row(self.SOURCE, "def where():\n    return __file__ + '!'\n", "where", self.REPRO)
        self.assertEqual(row["grade"], 1)


class ChangePropertyTest(unittest.TestCase):
    GETTER = "class C:\n    @property\n    def x(self):\n        return %s\n\n"
    SETTER = "    @x.setter\n    def x(self, v):\n        %s\n"
    REPRO = "def run():\n    from pkg import m\n    c = m.C()\n    c.x = 2\n    return repr(c.__dict__.get('v'))\n"

    def test_a_finding_in_the_changed_setter_is_placed_on_it(self):
        row = change_row(self.GETTER % 1 + self.SETTER % "self.v = v", self.GETTER % 1 + self.SETTER % "pass",
                         "C.x", self.REPRO)
        self.assertEqual((row["function"], row["target"] is not None, row["grade"]), ("C.x", True, 1))
        self.assertEqual((row["result_base"], row["result"]), ("2", "None"))

    def test_a_repro_with_the_same_result_before_the_change_is_no_regression(self):
        # The repro of the review: the getter gives 1 before and after the change.
        repro = "def run():\n    from pkg import m\n    c = m.C()\n    c.x = 2\n    return repr(c.x)\n"
        row = change_row(self.GETTER % 1 + self.SETTER % "self.v = v", self.GETTER % 1 + self.SETTER % "pass",
                         "C.x", repro)
        self.assertTrue(row["target"])
        self.assertIn("same result on the source before the change", row["reason"])

    def test_two_changed_definitions_with_the_name_stay_ambiguous(self):
        row = change_row(self.GETTER % 1 + self.SETTER % "self.v = v", self.GETTER % 3 + self.SETTER % "pass",
                         "C.x", self.REPRO)
        self.assertEqual((row["target"], row["grade"]), (None, 0))
        self.assertIn("2 functions have the name C.x", row["reason"])


class GateUnsteadyReproTest(unittest.TestCase):
    def gate(self, body: str, new_body: str = "") -> tuple:
        from hpflow.common import run_snippet, write_json
        with tempfile.TemporaryDirectory() as t:
            root = Path(t).resolve()
            repo, out = root / "repo", root / "out"
            commit = commit_files(repo, {"pkg/__init__.py": body})
            checked = commit_files(repo, {"pkg/__init__.py": new_body}) if new_body else commit
            ctx = commands.Context(out, None)
            write_json(out / "audit.json", dict(repo=str(repo), commit=commit, paths=["pkg"], python=sys.executable))
            write_json(out / "imports.json", {})
            ctx.src.mkdir(parents=True)
            commands.write_commit(repo, commit, ["pkg"], ctx.src, out / "src.index")
            snippet = out / "claim.py"
            snippet.write_text("def run():\n    import pkg\n    return repr(pkg.tags())\n")
            before = run_snippet(ctx.src, snippet, ctx.home, sys.executable)["result"]
            repro = dict(k=1, path=str(snippet), result_now=before)
            write_json(out / "confirmed.json", [dict(id="b1", file="pkg/__init__.py", function="tags", repros=[repro])])
            r = commands.cmd_gate(ctx, checked, 60)
            return r["verdict"], r["bugs"][0]["state"], r["bugs"][0]["reason"]

    def test_a_repro_with_two_results_on_one_commit_does_not_close_the_bug(self):
        verdict, state, reason = self.gate("import os\n\n\ndef tags():\n    return os.urandom(8).hex()\n")
        self.assertEqual((verdict, state), ("fail", "open"))
        self.assertIn("two results on one source", reason)

    def test_a_fix_that_puts_a_value_of_the_run_in_the_result_closes_the_bug(self):
        old = "def tags():\n    return 'steady'\n"
        new = "import os\n\n\ndef tags():\n    return os.urandom(8).hex()\n"
        self.assertEqual(self.gate(old, new)[:2], ("pass", "closed"))

    def test_a_steady_repro_still_closes_a_fixed_bug(self):
        old = "def tags():\n    return tuple(sorted('tag%d' % i for i in range(3)))\n"
        new = "def tags():\n    return sorted('tag%d' % i for i in range(3))\n"
        self.assertEqual(self.gate(old, new)[:2], ("pass", "closed"))
        self.assertEqual(self.gate(old)[:2], ("fail", "open"))


class ReproGradeTwoRunsTest(unittest.TestCase):
    def grade(self, body: str) -> dict:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, None)
            (ctx.src / "pkg").mkdir(parents=True)
            (ctx.src / "pkg" / "__init__.py").write_text(body)
            snippet = out / "r.py"
            snippet.write_text("def run():\n    import pkg\n    return repr(pkg.tags())\n")
            return commands.repro_grade(ctx, snippet, sys.executable, 60, "")

    def test_a_repro_with_two_results_gets_grade_0(self):
        g = self.grade("import os\n\n\ndef tags():\n    return os.urandom(8).hex()\n")
        self.assertEqual(g["grade"], 0)
        self.assertIn("two results on one source", g["reason"])

    def test_a_set_of_strings_is_steady_with_the_fixed_hash_seed(self):
        self.assertEqual(self.grade("def tags():\n    return set('tag%d' % i for i in range(40))\n")["grade"], 1)

    def test_a_steady_repro_gets_grade_1(self):
        self.assertEqual(self.grade("def tags():\n    return sorted('tag%d' % i for i in range(40))\n")["grade"], 1)


class StatusRepeatedNTest(unittest.TestCase):
    def status(self, ids: tuple) -> dict:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            rows = [{"id": i, "run": "100", "n": 1, "target": "t", "file": "m.py", "function": "f", "claim": claim,
                     "expected": "x", "grade": 1, "repro": str(out / "finding_1.py")}
                    for i, claim in zip(ids, ("first claim", "second claim"))]
            claims = [dict(rows[0], k=1, grade=2, verdicts={"a": "real", "b": "real"}),
                      dict(rows[1], k=2, grade=1, verdicts={"a": "intended", "b": "intended"})]
            for c in claims:
                c["claim_key"] = commands.claim_key(rows[c["k"] - 1])
            put(out, "audit.json", {"repo": "r", "commit": "c"})
            put(out, "targets.json", {"targets": []})
            put(out, "review.json", {"runs": [], "findings": rows})
            put(out, "verify.json", {"runs": [], "models": ["a", "b"], "group": "function", "staged": True, "claims": claims})
            put(out, "confirmed.json", [{"id": "bug", "repros": [{"finding": ids[0], "k": 1}]}])
            s = commands.cmd_status(commands.Context(out, None))
            return {"grades": s["grades"], "confirmed_bugs": s["confirmed_bugs"], "not_done": s["not_done"]}

    def test_two_findings_with_one_id_are_two_findings(self):
        s = self.status(("100-1", "100-1"))
        self.assertEqual((s["grades"], s["confirmed_bugs"]), ({"0": 0, "1": 1, "2": 1, "3": 0}, 1))
        self.assertFalse([x for x in s["not_done"] if x.startswith("verify")])

    def test_two_findings_with_their_own_ids_keep_their_grades(self):
        s = self.status(("100-1", "100-1-2"))
        self.assertEqual((s["grades"], s["confirmed_bugs"]), ({"0": 0, "1": 1, "2": 1, "3": 0}, 1))


class ReviewRepeatedNTest(unittest.TestCase):
    def ids(self, ns: list) -> list:
        class Runner:
            def run(self, graph, folder):
                (folder / "findings.json").write_text(json.dumps(
                    [{"n": n, "claim": "c%d" % i, "expected": "e"} for i, n in enumerate(ns)]))
                for n in set(ns):
                    (folder / f"finding_{n}.py").write_text("def run():\n    return '1'\n")
                return {"status": "pass", "steps": [], "cost_usd": 0, "seconds": 0}

        with tempfile.TemporaryDirectory() as t:
            repo = Path(t).resolve() / "repo"
            commit_files(repo, {"pkg/__init__.py": "def f():\n    return 1\n"})
            ctx = commands.Context(Path(t).resolve() / "out", Runner())
            commands.cmd_init(ctx, str(repo), "HEAD", ["pkg"], sys.executable, None)
            commands.cmd_targets(ctx, None, ["pkg/__init__.py:f"], None, 150, None)
            commands.cmd_review(ctx, None, False, 1, 30)
            rows = commands.read_json(ctx.out / "review.json")["findings"]
            return [(r["id"].split("-", 1)[1], Path(r["repro"]).name) for r in rows]

    def test_a_repeated_n_gives_a_new_id_and_keeps_its_repro(self):
        self.assertEqual(self.ids([1, 1]), [("1", "finding_1.py"), ("1-2", "finding_1.py")])

    def test_distinct_n_keep_their_ids(self):
        self.assertEqual(self.ids([1, 2]), [("1", "finding_1.py"), ("2", "finding_2.py")])


class FixRefusedCountTest(unittest.TestCase):
    """A refused fix run started no worker and reused no run (bug 01220972152414417586)."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo, self.out = root / "repo", root / "out"
        self.out.mkdir()
        commit = commit_files(self.repo, {"pkg/m.py": "x = 1\n"})
        put(self.out, "audit.json", {"repo": str(self.repo), "commit": commit, "paths": ["pkg"], "python": sys.executable,
                                     "test_cmd": "{python} -m unittest {tests}"})
        put(self.out, "confirmed.json", [{"id": "b1", "file": "pkg/m.py", "function": "f", "claims": [1], "repros": [],
                                          "what_goes_wrong": "w", "claim": "c", "result_now": "r", "caller": "c",
                                          "fix_idea": "i"}])

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def redo(self) -> dict:
        ctx = commands.Context(self.out, FixRunner())
        ctx.redo = True
        return commands.cmd_fix(ctx, None, None, None, None, None)

    def test_a_refused_run_is_no_worker_run(self):
        first = commands.cmd_fix(commands.Context(self.out, FixRunner()), None, None, None, None, None)
        gitc(first["worktrees"][0]["worktree"], "commit", "-q", "--allow-empty", "-m", "user")
        rep = self.redo()
        self.assertIn("has commits", rep["worktrees"][0]["error"])
        self.assertEqual((rep["worker_runs"], rep["reused"]), (0, 0))

    def test_a_rebuilt_run_is_still_a_worker_run(self):
        commands.cmd_fix(commands.Context(self.out, FixRunner()), None, None, None, None, None)
        rep = self.redo()
        self.assertEqual((rep["worker_runs"], rep["reused"], rep["worktrees"][0]["error"]), (1, 0, None))

    def fix_with_repro(self, rewrite: bool, stored_digest: bool = False) -> dict:
        repro = self.out / "runs" / "r1" / "finding_1.py"
        repro.parent.mkdir(parents=True)
        repro.write_text("def run():\n    return '1'\n")
        finding = {"id": "r1-1", "claim": "c", "expected": "e", "repro": str(repro), "grade": 1}
        key = commands.claim_key(finding)
        entry = {"finding": "r1-1", "k": 1, "path": str(repro), "result_now": "'1'"}
        if stored_digest:
            entry["repro_digest"] = commands.repro_digest(repro)
        if rewrite:
            # `review --redo` wrote another repro to the path.
            repro.write_text("def run():\n    return '2'\n")
        put(self.out, "review.json", {"runs": [], "findings": [] if stored_digest else [finding]})
        put(self.out, "confirmed.json", [{"id": "b1", "file": "pkg/m.py", "function": "f", "claims": [1], "claim_keys": [key],
                                          "repros": [entry],
                                          "what_goes_wrong": "w", "claim": "c", "result_now": "r", "caller": "c",
                                          "fix_idea": "i"}])
        return commands.cmd_fix(commands.Context(self.out, FixRunner()), None, None, None, None, None)

    def test_a_rewritten_repro_starts_no_fix(self):
        rep = self.fix_with_repro(rewrite=True)
        self.assertIn("not the ones that the verifiers read", rep["worktrees"][0]["error"])
        self.assertEqual(rep["worker_runs"], 0)

    def test_a_rewritten_repro_with_its_stored_digest_starts_no_fix(self):
        rep = self.fix_with_repro(rewrite=True, stored_digest=True)
        self.assertIn("not the ones that the verifiers read", rep["worktrees"][0]["error"])
        self.assertEqual(rep["worker_runs"], 0)

    def test_the_repro_with_its_stored_digest_starts_a_fix(self):
        rep = self.fix_with_repro(rewrite=False, stored_digest=True)
        self.assertEqual((rep["worker_runs"], rep["worktrees"][0]["error"]), (1, None))

    def test_the_repro_of_the_claim_starts_a_fix(self):
        rep = self.fix_with_repro(rewrite=False)
        self.assertEqual((rep["worker_runs"], rep["worktrees"][0]["error"]), (1, None))


class TargetsRenamedClassTest(unittest.TestCase):
    """A method that a class rename moved to a new qualified name is a target (bug 14471872307144646958)."""

    def targets(self, old: str, new: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            repo, out = Path(t).resolve() / "repo", Path(t).resolve() / "out"
            out.mkdir()
            a = commit_files(repo, {"pkg/m.py": old})
            b = commit_files(repo, {"pkg/m.py": new})
            put(out, "audit.json", {"repo": str(repo), "commit": b, "paths": ["pkg"]})
            r = commands.cmd_targets(commands.Context(out, None), f"{a}..{b}", None, None, 150, None)
            return r["targets"], r["skipped"]

    def test_a_renamed_class_makes_its_method_a_target(self):
        self.assertEqual(self.targets("class A:\n    def f(self):\n        return 1\n",
                                      "class B:\n    def f(self):\n        return 1\n"),
                         (["pkg/m.py:B.f"], [{"file": "pkg/m.py", "function": "A.f", "reason": "removed"}]))

    def test_an_old_file_that_did_not_parse_gives_only_the_edited_function(self):
        self.assertEqual(self.targets("def f(:\n    return 1\n\n\ndef g():\n    return 2\n",
                                      "def f():\n    return 1\n\n\ndef g():\n    return 2\n"), (["pkg/m.py:f"], []))

    def test_a_change_outside_the_class_gives_no_target(self):
        self.assertEqual(self.targets("class A:\n    def f(self):\n        return 1\n",
                                      "class A:\n    def f(self):\n        return 1\n\n\nX = 2\n"), ([], []))


def definition_line(old: dict, new: dict, name: str):
    """changed_definition on a base tree with the files `old` and a snapshot with the files `new`."""
    with tempfile.TemporaryDirectory() as t:
        ctx = commands.Context(Path(t) / "out", None)
        base = Path(t) / "base"
        for root, files in ((base, old), (ctx.src, new)):
            root.mkdir(parents=True, exist_ok=True)
            for file, text in files.items():
                (root / file).parent.mkdir(parents=True, exist_ok=True)
                (root / file).write_bytes(text.encode("utf-8"))
        file = "pkg/new.py" if "pkg/new.py" in new else "pkg/m.py"
        # As git gives it: an added file has no old path, and each other file kept its path.
        return commands.changed_definition(ctx, base, file, name, {} if file in old else {file: None})


class ChangedDefinitionTest(unittest.TestCase):
    GETTER = "class C:\n    @property\n    def x(self):\n        return 1\n\n\n"
    SETTER = "    @x.setter\n    def x(self, v):\n        %s\n"
    TWO = "class A:\n    def f(self):\n        return 1\n\n\nclass B:\n    def f(self):\n        return %d\n"
    THREE = "def f():\n    return 1\n\n\ndef f():\n    return %d\n\n\nclass C:\n    def f(self):\n        return %d\n"

    # Bug 17461375409776021187: a renamed file is compared with its old path.
    def test_the_old_path_of_the_rename_map_is_read(self):
        with tempfile.TemporaryDirectory() as t:
            ctx = commands.Context(Path(t) / "out", None)
            base = Path(t) / "base"
            old = "A = 1\nB = 2\n\n\n" + self.GETTER + self.SETTER % "self.v = v"
            for path, text in ((base / "pkg/old.py", old), (ctx.src / "pkg/new.py", self.GETTER + self.SETTER % "pass")):
                path.parent.mkdir(parents=True)
                path.write_text(text)
            self.assertEqual(commands.changed_definition(ctx, base, "pkg/new.py", "C.x", {"pkg/new.py": "pkg/old.py"}), 7)
            self.assertIsNone(commands.changed_definition(ctx, base, "pkg/new.py", "C.x", {"pkg/new.py": None}))

    def test_the_change_review_places_a_finding_in_a_renamed_file(self):
        getter, setter = self.GETTER, self.SETTER
        repro = "def run():\n    from pkg import n\n    c = n.C()\n    c.x = 2\n    return repr(c.__dict__.get('v'))\n"

        class Runner(OneFindingRunner):
            def run(self, graph, folder):
                done = super().run(graph, folder)
                (folder / "findings.json").write_text(json.dumps([{"n": 1, "file": named, "function": "C.x",
                                                                   "claim": "c", "expected": "e"}]))
                return done

        # A worker can give the path with `./`, and the map of git has the plain path.
        for named in ("pkg/n.py", "./pkg/n.py"):
            with tempfile.TemporaryDirectory() as t:
                repo = Path(t).resolve() / "repo"
                commit_files(repo, {"pkg/__init__.py": "", "pkg/m.py": getter + setter % "self.v = v"})
                gitc(repo, "mv", "pkg/m.py", "pkg/n.py")
                commit_files(repo, {"pkg/n.py": getter + setter % "pass"})
                ctx = commands.Context(Path(t).resolve() / "out", Runner("C.x", repro))
                commands.cmd_init(ctx, str(repo), "HEAD", ["pkg"], sys.executable, None)
                commands.cmd_change(ctx, "HEAD~1..HEAD", None, 30, max_promises=0)
                row = json.loads((ctx.out / "change.json").read_text())["findings"][0]
            self.assertEqual((row["function"], row["target"] is not None, row["grade"]), ("C.x", True, 1), named)

    def test_a_new_file_has_each_definition_new(self):
        self.assertIsNone(definition_line({"pkg/other.py": "Y = 1\n"},
                                          {"pkg/new.py": self.GETTER + self.SETTER % "pass"}, "C.x"))

    # Bug 10183013976528695477: each definition is compared with its own old version.
    def test_a_definition_edited_to_the_text_of_another_is_changed(self):
        self.assertEqual(definition_line({"pkg/m.py": self.TWO % 2}, {"pkg/m.py": self.TWO % 1}, "f"), 7)

    def test_the_edited_definition_is_found_when_it_equals_a_later_one(self):
        # The change edits the first f to the text of the second one, which it does not touch.
        two = "def f():\n    return %d\n\n\ndef f():\n    return 2\n"
        self.assertEqual(definition_line({"pkg/m.py": two % 1}, {"pkg/m.py": two % 2}, "f"), 1)

    def test_an_added_definition_before_an_unchanged_one_is_the_changed_one(self):
        old = "def f():\n    return 1\n"
        new = "def f():\n    return 9\n\n\n" + old
        self.assertEqual(definition_line({"pkg/m.py": old}, {"pkg/m.py": new}, "f"), 1)

    def test_two_edited_methods_stay_ambiguous(self):
        both = "class A:\n    def f(self):\n        return 5\n\n\nclass B:\n    def f(self):\n        return 6\n"
        self.assertIsNone(definition_line({"pkg/m.py": self.TWO % 2}, {"pkg/m.py": both}, "f"))

    # Bug 14781278795427957002: the exact name comes first.
    def test_the_exact_name_comes_before_the_methods(self):
        self.assertEqual(definition_line({"pkg/m.py": self.THREE % (2, 3)}, {"pkg/m.py": self.THREE % (20, 30)}, "f"), 5)

    def test_with_no_exact_name_the_methods_count(self):
        self.assertEqual(definition_line({"pkg/m.py": self.TWO % 2}, {"pkg/m.py": self.TWO % 3}, "f"), 7)

    def test_two_edited_exact_names_stay_ambiguous(self):
        both = "def f():\n    return 9\n\n\ndef f():\n    return 20\n\n\nclass C:\n    def f(self):\n        return 3\n"
        self.assertIsNone(definition_line({"pkg/m.py": self.THREE % (2, 3)}, {"pkg/m.py": both}, "f"))


class ReproGradeReasonTest(unittest.TestCase):
    def reason(self, source: str, snippet_text: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, None)
            (ctx.src / "pkg").mkdir(parents=True)
            (ctx.src / "pkg" / "__init__.py").write_text(source)
            snippet = out / "r.py"
            snippet.write_text(snippet_text)
            got = commands.repro_grade(ctx, snippet, sys.executable, 60, "")
            return got["grade"], got.get("reason")

    # Bug 15564868323969086985: an AttributeError of the function is not a failed import.
    def test_an_attribute_error_of_the_function_is_no_import_failure(self):
        grade, reason = self.reason("def f(x):\n    return x.strip()\n",
                                    "def run():\n    from pkg import f\n    return repr(f(None))\n")
        self.assertEqual(grade, 0)
        self.assertNotIn("cannot import", reason)
        self.assertTrue(reason.startswith("run() raised AttributeError"), reason)

    def test_a_missing_name_in_the_import_is_still_an_import_failure(self):
        grade, reason = self.reason("def f(x):\n    return x\n",
                                    "def run():\n    from pkg import g\n    return repr(g(1))\n")
        self.assertEqual(grade, 0)
        self.assertTrue(reason.startswith("the repro cannot import the function: ImportError"), reason)

    # Bug 08345487227103270000: a stopped interpreter raised nothing.
    def test_a_stopped_interpreter_ended_without_a_result(self):
        grade, reason = self.reason("import os\n\n\ndef f():\n    os._exit(3)\n",
                                    "def run():\n    from pkg import f\n    return repr(f())\n")
        self.assertEqual(grade, 0)
        self.assertTrue(reason.startswith("the repro process ended without a result"), reason)
        self.assertNotIn("raised", reason)

    def test_an_exit_of_a_command_module_is_no_import_failure(self):
        # The `<module>` frame of the command marks the run `not_imported`, but SystemExit is no missing name.
        (grade, reason) = self.reason("import sys\n\nsys.exit(2)\n",
                                      "def run():\n    import runpy\n    runpy.run_module('pkg', run_name='__main__')\n    return '1'\n")
        self.assertEqual((grade, reason), (0, "run() raised SystemExit: 2"))

    def test_a_raised_error_is_still_named(self):
        grade, reason = self.reason("def f():\n    raise ValueError('bad')\n",
                                    "def run():\n    from pkg import f\n    return repr(f())\n")
        self.assertEqual((grade, reason), (0, "run() raised ValueError: bad"))


class GateRewrittenReproTest(unittest.TestCase):
    """A repro that `review --redo` rewrote does not close a bug (bug 00253320573948048105)."""

    def gate(self, rewrite: bool, keys: bool = True, fixed: bool = False) -> tuple:
        from hpflow.common import write_json
        with tempfile.TemporaryDirectory() as t:
            root = Path(t).resolve()
            repo, out = root / "repo", root / "out"
            commit = commit_files(repo, {"pkg/__init__.py": "def f():\n    return 1\n"})
            checked = commit_files(repo, {"pkg/__init__.py": "def f():\n    return 2\n"}) if fixed else commit
            repro = out / "runs" / "r1" / "finding_1.py"
            repro.parent.mkdir(parents=True)
            repro.write_text("def run():\n    import pkg\n    return repr(pkg.f())\n")
            old = {"id": "r1-1", "claim": "f gives 1", "expected": "2", "repro": str(repro), "grade": 1}
            key = commands.claim_key(old)
            now_ = old
            if rewrite:
                repro.write_text("def run():\n    raise ValueError('bad repro')\n")
                now_ = dict(old, claim="other claim", grade=0)
            write_json(out / "audit.json", {"repo": str(repo), "commit": commit, "paths": ["pkg"], "python": sys.executable})
            (out / "src" / "pkg").mkdir(parents=True)
            (out / "src" / "pkg" / "__init__.py").write_text("def f():\n    return 1\n")
            write_json(out / "targets.json", {"targets": [{"id": "t"}]})
            write_json(out / "records" / "r1.json", {"run": "r1", "target": "t"})
            write_json(out / "review.json", {"runs": ["r1"], "findings": [now_]})
            write_json(out / "verify.json", {"runs": [], "models": ["m"], "claims": [
                {"id": "r1-1", "k": 1, "claim": old["claim"], "claim_key": key, "grade": 2, "target": "t",
                 "file": "pkg/__init__.py", "verdicts": {"m": "real"}}]})
            bug = {"id": "bug-1", "file": "pkg/__init__.py", "function": "f",
                   "repros": [{"finding": "r1-1", "k": 1, "path": str(repro), "result_now": "1", "result_flags": []}]}
            if keys:
                bug["claim_keys"] = [key]
            write_json(out / "confirmed.json", [bug])
            got = commands.cmd_gate(commands.Context(out, None), checked, 60)
            return got["verdict"], got["bugs"][0]["state"], got["bugs"][0]["reason"]

    def test_a_rewritten_repro_does_not_close_the_bug(self):
        verdict, state, reason = self.gate(rewrite=True)
        self.assertEqual((verdict, state), ("fail", "open"))
        self.assertIn("not the one that the verifiers read", reason)

    def test_the_repro_of_the_claim_still_closes_a_fixed_bug(self):
        self.assertEqual(self.gate(rewrite=False, fixed=True)[:2], ("pass", "closed"))
        self.assertEqual(self.gate(rewrite=False)[:2], ("fail", "open"))

    def test_a_bug_of_an_older_verify_keeps_the_older_rule(self):
        # The older rule takes the repro, but it raises on the unchanged snapshot too, so it shows no fix
        # (bug 03045931414997163965).
        verdict, state, reason = self.gate(rewrite=True, keys=False)
        self.assertEqual((verdict, state), ("fail", "open"))
        self.assertNotIn("not the one that the verifiers read", reason)

    def digest_gate(self, rewrite: bool, fixed: bool) -> tuple:
        """A repro entry with the digest that `verify` stores, and a review that lists no finding for the file."""
        from hpflow.common import write_json
        with tempfile.TemporaryDirectory() as t:
            root = Path(t).resolve()
            repo, out = root / "repo", root / "out"
            commit = commit_files(repo, {"pkg/__init__.py": "def f():\n    return 1\n"})
            checked = commit_files(repo, {"pkg/__init__.py": "def f():\n    return 2\n"}) if fixed else commit
            repro = out / "runs" / "r1" / "finding_1.py"
            repro.parent.mkdir(parents=True)
            repro.write_text("def run():\n    import pkg\n    return repr(pkg.f())\n")
            stored = commands.repro_digest(repro)
            if rewrite:
                repro.write_text("def run():\n    raise ValueError('bad repro')\n")
            write_json(out / "audit.json", {"repo": str(repo), "commit": commit, "paths": ["pkg"], "python": sys.executable})
            (out / "src" / "pkg").mkdir(parents=True)
            (out / "src" / "pkg" / "__init__.py").write_text("def f():\n    return 1\n")
            write_json(out / "targets.json", {"targets": [{"id": "t"}]})
            write_json(out / "records" / "r1.json", {"run": "r1", "target": "t"})
            write_json(out / "review.json", {"runs": ["r1"], "findings": []})
            write_json(out / "verify.json", {"runs": [], "models": ["m"], "claims": []})
            write_json(out / "confirmed.json", [{
                "id": "bug-1", "file": "pkg/__init__.py", "function": "f", "claim_keys": ["k"],
                "repros": [{"finding": "r1-1", "k": 1, "path": str(repro), "result_now": "1", "result_flags": [],
                            "repro_digest": stored}]}])
            got = commands.cmd_gate(commands.Context(out, None), checked, 60)
            return got["verdict"], got["bugs"][0]["state"]

    def test_a_rewritten_repro_with_no_listed_finding_does_not_close_the_bug(self):
        self.assertEqual(self.digest_gate(rewrite=True, fixed=False), ("fail", "open"))

    def test_the_repro_with_its_digest_still_closes_a_fixed_bug(self):
        self.assertEqual(self.digest_gate(rewrite=False, fixed=True), ("pass", "closed"))


class ReviewDroppedFindingTest(unittest.TestCase):
    """A finding on a function outside the list is dropped, and the record and the report say so
    (bug 15700809078313078859)."""

    def review(self, *functions: str) -> tuple:
        from hpflow.common import read_json, write_json
        from hpflow.runner import Runner

        class Fake(Runner):
            def run(self, graph, folder):
                write_json(folder / "findings.json", [{"n": i + 1, "function": function, "claim": "c", "expected": "e"}
                                                      for i, function in enumerate(functions)])
                (folder / "finding_1.py").write_text("def run():\n    return '1'\n")
                return {"status": "done", "cost_usd": 0, "seconds": 0}

        with tempfile.TemporaryDirectory() as d:
            out = Path(d).resolve()
            (out / "src").mkdir()
            (out / "src" / "m.py").write_text("def f():\n    return 1\n")
            write_json(out / "audit.json", {"commit": "c0", "python": sys.executable})
            target = {"id": "t1", "file": "m.py", "function": "f", "of": 1, "nth": 1, "top": "m", "lines": [1, 2]}
            write_json(out / "targets.json", {"targets": [target]})
            ctx = commands.Context(out, Fake())
            report = commands.cmd_review(ctx, None, True, 1, 30, "file")
            record = read_json(ctx.record_path(read_json(out / "review.json")["runs"][0]))
            return report, record

    def test_a_dropped_finding_is_in_the_record_and_the_report(self):
        report, record = self.review("m.f")
        self.assertEqual(report["findings"], 0)
        self.assertEqual(record.get("note_unknown_function"), "finding 1 names a function that is not in the list")
        self.assertNotIn("note", record)
        self.assertEqual(report["dropped_findings"], [{"run": record["run"], "reason": record["note_unknown_function"]}])

    def test_each_dropped_finding_is_in_the_note(self):
        report, record = self.review("m.f", "f", "m.g")
        self.assertEqual(report["findings"], 1)
        self.assertEqual(record["note_unknown_function"], "finding 1 names a function that is not in the list; "
                                                          "finding 3 names a function that is not in the list")

    def test_a_finding_on_a_listed_function_is_kept(self):
        report, record = self.review("f")
        self.assertEqual((report["findings"], report.get("dropped_findings", [])), (1, []))
        self.assertNotIn("note_unknown_function", record)


class ChangedTailTest(unittest.TestCase):
    """An added `def` line that takes the tail of a function touches that function (bug 14587831361469775305)."""

    def targets(self, old: str, new: str) -> list:
        with tempfile.TemporaryDirectory() as d:
            repo, out = Path(d) / "repo", Path(d) / "out"
            repo.mkdir()
            out.mkdir()
            gitc(repo, "init", "-q")
            a = commit_files(repo, {"pkg/m.py": old})
            b = commit_files(repo, {"pkg/m.py": new})
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": b, "paths": ["pkg"]}))
            return commands.cmd_targets(commands.Context(out, None), f"{a}..{b}", None, None, 150, None)["targets"]

    def test_a_function_that_loses_its_tail_is_a_target(self):
        got = self.targets("def f(x):\n    y = x + 1\n    return y\n",
                           "def f(x):\n    y = x + 1\ndef g(y):\n    return y\n")
        self.assertEqual(got, ["pkg/m.py:f", "pkg/m.py:g"])

    def test_a_function_added_after_another_leaves_that_one_out(self):
        got = self.targets("def f(x):\n    return x\n", "def f(x):\n    return x\n\n\ndef g(y):\n    return y\n")
        self.assertEqual(got, ["pkg/m.py:g"])


class ReproImportErrorTest(unittest.TestCase):
    """An import error that the called function raises is not a failed import of the repro
    (bug 10020277611136478035)."""

    def grade(self, code: str, snippet: str) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = Path(t).resolve()
            ctx = commands.Context(out, None)
            (ctx.src / "pkg").mkdir(parents=True)
            (ctx.src / "pkg" / "__init__.py").write_text(code)
            path = out / "r.py"
            path.write_text(snippet)
            got = commands.repro_grade(ctx, path, sys.executable, 60, "")
            return got["grade"], got.get("reason")

    def test_an_import_error_of_the_function_is_raised_by_run(self):
        got = self.grade("def f():\n    raise ImportError('install the extra')\n",
                         "def run():\n    from pkg import f\n    return repr(f())\n")
        self.assertEqual(got, (0, "run() raised ImportError (a name may be missing): install the extra"))

    def test_a_lazy_import_of_a_missing_module_in_the_function_is_raised_by_run(self):
        grade, reason = self.grade("def f():\n    import hpflow_no_such_module\n",
                                   "def run():\n    from pkg import f\n    return repr(f())\n")
        self.assertEqual(grade, 0)
        self.assertTrue(reason.startswith("run() raised ModuleNotFoundError"), reason)

    def test_a_missing_name_in_the_import_of_the_repro_cannot_be_imported(self):
        grade, reason = self.grade("def f():\n    return 1\n", "def run():\n    from pkg import g\n    return repr(g())\n")
        self.assertEqual(grade, 0)
        self.assertTrue(reason.startswith("the repro cannot import the function: ImportError"), reason)

    def test_a_missing_module_in_the_import_of_the_repro_cannot_be_imported(self):
        grade, reason = self.grade("def f():\n    return 1\n", "def run():\n    import pkg.nothere\n    return '1'\n")
        self.assertEqual(grade, 0)
        self.assertTrue(reason.startswith("the repro cannot import the function: ModuleNotFoundError"), reason)


class GateRootNameTest(unittest.TestCase):
    """A result that holds the name of the root folder does not close a bug on the audited commit
    (bug 09972092244167443675)."""

    def gate(self, code: str, repro: str, fixed: str = "", gone: bool = False) -> tuple:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            repo, out = root / "repo", root / "out"
            repo.mkdir()
            gitc(repo, "init", "-q")
            audited = commit_files(repo, {"pkg/__init__.py": code})
            checked = commit_files(repo, {"pkg/__init__.py": fixed}) if fixed else audited
            if gone:
                # The repository no longer has the audited commit, as after a rewrite of its history.
                checked = commit_files(repo, {"pkg/__init__.py": code + "\n"})
                audited = "0" * 40
            (out / "src" / "pkg").mkdir(parents=True)
            (out / "src" / "pkg" / "__init__.py").write_bytes(code.encode())
            snippet = root / "claim.py"
            snippet.write_text(repro)
            before = commands.run_snippet(out / "src", snippet, out / "home", sys.executable)
            (out / "audit.json").write_text(json.dumps({"repo": str(repo), "commit": audited, "paths": ["pkg"],
                                                        "python": sys.executable}))
            (out / "confirmed.json").write_text(json.dumps([{
                "id": "b1", "file": "pkg/__init__.py", "function": "label",
                "repros": [{"finding": "f1", "k": 1, "path": str(snippet), "result_now": before["result"],
                            "result_flags": [], "repro_digest": commands.repro_digest(snippet)}]}]))
            report = commands.cmd_gate(commands.Context(out, None), checked, 60)
            return report["bugs"][0]["state"], report["closed"]

    def test_a_result_with_the_root_folder_name_leaves_the_bug_open_on_the_audited_commit(self):
        code = "from pathlib import Path\n\n\ndef label():\n    return Path(__file__).parents[1].name\n"
        self.assertEqual(self.gate(code, "def run():\n    import pkg\n    return repr(pkg.label())\n"), ("open", 0))

    def test_with_no_audited_commit_in_the_repository_a_root_folder_name_leaves_the_bug_open(self):
        code = "from pathlib import Path\n\n\ndef label():\n    return Path(__file__).parents[1].name\n"
        repro = "def run():\n    import pkg\n    return repr(pkg.label())\n"
        self.assertEqual(self.gate(code, repro, gone=True), ("open", 0))

    def test_a_fix_that_changes_a_steady_result_closes_the_bug(self):
        repro = "def run():\n    import pkg\n    return repr(pkg.label())\n"
        self.assertEqual(self.gate("def label():\n    return 1\n", repro, fixed="def label():\n    return 2\n"),
                         ("closed", 1))

    def test_an_unfixed_steady_result_leaves_the_bug_open(self):
        repro = "def run():\n    import pkg\n    return repr(pkg.label())\n"
        self.assertEqual(self.gate("def label():\n    return 1\n", repro), ("open", 0))


class IdleShortPromptTest(unittest.TestCase):
    """--short-prompt that changes neither the brief nor the payload reuses the stored record
    (bug 14035479705126020621)."""

    def runs(self, lean: bool) -> tuple:
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "src").mkdir()
            (out / "audit.json").write_text(json.dumps({"commit": "abc", "paths": ["m.py"], "python": sys.executable}))
            t = {"id": "1", "file": "m.py", "function": "f", "top": "m", "lines": [1, 2]}
            (out / "targets.json").write_text(json.dumps({"targets": [t]}))
            r = CountingRunner()
            ctx = commands.Context(out, r, lean=lean)
            commands.cmd_review(ctx, None, True, 1, 5, short_prompt=False)
            rep = commands.cmd_review(ctx, None, True, 1, 5, short_prompt=True)
            return rep["worker_runs"], rep["reused"], r.n

    def test_with_the_user_settings_the_short_prompt_reuses_the_record(self):
        self.assertEqual(self.runs(lean=False), (0, 1, 1))

    def test_on_the_lean_default_adapter_the_short_prompt_runs_again(self):
        self.assertEqual(self.runs(lean=True), (1, 0, 2))

    def test_an_idle_short_prompt_record_of_an_older_hpflow_is_reused(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            (out / "src").mkdir()
            (out / "audit.json").write_text(json.dumps({"commit": "abc", "paths": ["m.py"], "python": sys.executable}))
            t = {"id": "1", "file": "m.py", "function": "f", "top": "m", "lines": [1, 2]}
            (out / "targets.json").write_text(json.dumps({"targets": [t]}))
            r = CountingRunner()
            ctx = commands.Context(out, r, lean=False)
            commands.cmd_review(ctx, None, True, 1, 5, short_prompt=True)
            # An older hpflow stored this record under an id with `short_prompt` in it.
            mid = adapters.model_id(adapters.DEFAULT_ADAPTER, adapters.model_or_default(adapters.DEFAULT_ADAPTER, None,
                                                                                        "sonnet", "--model"))
            old = commands.digest("review", "abc", "1", 1, "short_prompt", mid, "shell")
            new = json.loads((out / "review.json").read_text())["runs"][0]
            ctx.record_path(new).replace(ctx.record_path(old))
            rep = commands.cmd_review(ctx, None, True, 1, 5, short_prompt=True)
            self.assertEqual((rep["worker_runs"], rep["reused"], r.n), (0, 1, 1))


class FixcheckRootNameTest(unittest.TestCase):
    """The fix check does not take a result with the name of the root folder as a fix
    (bug 09972092244167443675, the same path mapping in fixcheck.py)."""

    def check(self, code: str, fixed: str) -> list:
        from hpflow import fixcheck
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            src, tree, info = root / "src", root / "worktree", root / "info"
            for folder, text in ((src, code), (tree, fixed)):
                (folder / "pkg").mkdir(parents=True)
                (folder / "pkg" / "__init__.py").write_text(text)
            (tree / "tests").mkdir()
            (tree / "tests" / "test_new.py").write_text("import unittest\n\n\nclass T(unittest.TestCase):\n"
                                                        "    def test_x(self):\n        pass\n")
            info.mkdir()
            (info / "r.py").write_text("def run():\n    import pkg\n    return repr(pkg.label())\n")
            result_now = commands.run_snippet(src, info / "r.py", root / "home", sys.executable)["result"]
            (info / "spec.json").write_text(json.dumps({
                "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
                "test_cmd": "{python} -m unittest {tests}", "src": str(src),
                "bugs": [{"id": "b1", "repros": [{"file": "r.py", "result_now": result_now, "result_flags": []}]}]}))
            return [p for p in fixcheck.check(info, tree)["problems"] if p.startswith("bug b1")]

    def test_a_result_with_the_root_folder_name_on_unfixed_code_is_no_fix(self):
        # The worktree runs at the path of the snapshot, so the name of the root folder is the same.
        code = "from pathlib import Path\n\n\ndef label():\n    return Path(__file__).parents[1].name\n"
        problems = self.check(code, code)
        self.assertEqual(len(problems), 1)
        self.assertIn("still gives the old result", problems[0])

    def test_a_fix_that_changes_a_steady_result_is_accepted(self):
        self.assertEqual(self.check("def label():\n    return 1\n", "def label():\n    return 2\n"), [])


class DecoratorAtLineTest(unittest.TestCase):
    """Bug 13586455399139517923: a decorator with `@(` on a line of its own started at its expression."""

    def spans(self, source: str) -> list:
        return [(f["function"], f["start"], f["end"]) for f in commands.functions_of(source)]

    def test_a_decorator_with_its_parenthesis_on_its_own_line_starts_at_the_at(self):
        self.assertEqual(self.spans("@(\n    staticmethod\n)\ndef f():\n    return 1\n"), [("f", 1, 5)])
        self.assertEqual(self.spans("x = 1\n\n\n@ (\n  # a comment\n  dec)\nasync def g():\n    pass\n"), [("g", 4, 8)])

    def test_targets_records_the_whole_function(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            (out / "audit.json").write_text(json.dumps({"python": sys.executable, "repo": tmp, "commit": "0" * 40, "paths": ["pkg"]}))
            ctx = commands.Context(out, None)
            (ctx.src / "pkg").mkdir(parents=True)
            (ctx.src / "pkg" / "m.py").write_text("@(\n    staticmethod\n)\ndef f():\n    return 1\n")
            commands.cmd_targets(ctx, None, None, ["pkg/m.py"], 150, None)
            data = json.loads((out / "targets.json").read_text())
            self.assertEqual([(t["function"], t["lines"], t["length"]) for t in data["targets"]], [("f", [1, 5], 5)])

    def test_near_inputs_keep_their_start(self):
        self.assertEqual(self.spans("@staticmethod\ndef f():\n    return 1\n"), [("f", 1, 3)])
        self.assertEqual(self.spans("@dec(\n    1,\n)\ndef f():\n    return 1\n"), [("f", 1, 5)])
        self.assertEqual(self.spans("a = b @ c\n\n\n@(a @ b)\n@d\ndef f():\n    pass\n"), [("f", 4, 7)])
        self.assertEqual(self.spans("\ufeff@d\ndef f():\n    pass\n"), [("f", 1, 3)])
        self.assertEqual(self.spans("def f():\n    pass\n"), [("f", 1, 2)])




class ReproRunnerMarkerTest(unittest.TestCase):
    """Bugs 10927881563338578070 and 09520780627086453449: a repro file with no run() was reported as a KeyError of
    run(), and an exception class named `timeout` as the time limit of the runner."""

    def grade(self, snippet_text: str, module: str = "", repro_timeout: float = 60) -> tuple:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp).resolve()
            ctx = commands.Context(out, None)
            (ctx.src / "pkg").mkdir(parents=True)
            (ctx.src / "pkg" / "__init__.py").write_text(module)
            snippet = out / "r.py"
            snippet.write_text(snippet_text)
            got = commands.repro_grade(ctx, snippet, sys.executable, repro_timeout, "")
            return got["grade"], got.get("reason"), got["run_result"]

    def test_a_repro_file_with_no_run_says_so(self):
        grade, reason, got = self.grade("def main():\n    return 1\n")
        self.assertEqual((grade, reason), (0, "the repro file defines no run() function"))
        self.assertEqual(commands.repro_state(got, "1"), "unknown")

    def test_a_key_error_of_run_is_still_reported(self):
        grade, reason, got = self.grade("def run():\n    return {}['run']\n")
        self.assertEqual((grade, reason), (0, "run() raised KeyError: 'run'"))
        self.assertEqual(commands.repro_state(got, "1"), "new")

    def test_an_exception_named_timeout_is_not_the_time_limit(self):
        module = "class timeout(OSError):\n    pass\n\n\ndef f():\n    raise timeout('read timed out')\n"
        grade, reason, got = self.grade("def run():\n    from pkg import f\n    return repr(f())\n", module)
        self.assertEqual((grade, reason), (0, "run() raised timeout: read timed out"))
        self.assertEqual(commands.repro_state(got, "1"), "new")

    def test_the_time_limit_is_still_reported(self):
        grade, reason, got = self.grade("def run():\n    while True:\n        pass\n", repro_timeout=2)
        self.assertEqual((grade, reason), (0, "the repro timed out (2 seconds)"))
        self.assertEqual(commands.repro_state(got, "1"), "unknown")


class GateRaisedOnSnapshotTest(GateCase):
    """Bug 03045931414997163965: a repro that raises on the ref and also on the unchanged snapshot closed the bug."""

    def test_an_error_that_the_snapshot_also_raises_leaves_the_bug_open(self):
        # The stored result was 1, but now the same code raises (as when a file that it read is gone).
        code = "def f():\n    raise ValueError('gone')\n"
        (self.out / "src" / "m.py").write_text(code)
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": code})
        self.assertEqual(self.gate("HEAD"), ["fail", ["open"]])

    def test_an_error_on_the_ref_only_still_closes_the_bug(self):
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "def f():\n    raise ValueError('bad input')\n"})
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])

    def test_with_no_snapshot_an_error_on_the_ref_still_closes_the_bug(self):
        shutil.rmtree(self.out / "src")
        self.put("confirmed.json", [self.bug("b1", self.snippet)])
        self.commit({"m.py": "def f():\n    raise ValueError('bad input')\n"})
        self.assertEqual(self.gate("HEAD"), ["pass", ["closed"]])


class FixcheckRaisedOnSnapshotTest(unittest.TestCase):
    """Bug 03045931414997163965 in the sibling path of fixcheck.py: the snapshot check ran only for a returned value."""

    def check(self, code: str, fixed: str) -> list:
        from hpflow import fixcheck
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            src, tree, info = root / "src", root / "worktree", root / "info"
            for folder, text in ((src, code), (tree, fixed)):
                (folder / "pkg").mkdir(parents=True)
                (folder / "pkg" / "__init__.py").write_text(text)
            (tree / "tests").mkdir()
            (tree / "tests" / "test_new.py").write_text("import unittest\n\n\nclass T(unittest.TestCase):\n"
                                                        "    def test_x(self):\n        pass\n")
            info.mkdir()
            (info / "r.py").write_text("def run():\n    import pkg\n    return repr(pkg.label())\n")
            (info / "spec.json").write_text(json.dumps({
                "file": "pkg/__init__.py", "test_file": "tests/test_new.py", "python": sys.executable,
                "test_cmd": "{python} -m unittest {tests}", "src": str(src),
                "bugs": [{"id": "b1", "repros": [{"file": "r.py", "result_now": "1", "result_flags": []}]}]}))
            return [p for p in fixcheck.check(info, tree)["problems"] if p.startswith("bug b1")]

    def test_an_error_that_the_snapshot_also_raises_is_no_fix(self):
        code = "def label():\n    raise ValueError('gone')\n"
        problems = self.check(code, code)
        self.assertEqual(len(problems), 1)
        self.assertIn("on the code under audit", problems[0])

    def test_an_error_on_the_fixed_code_only_is_accepted(self):
        self.assertEqual(self.check("def label():\n    return 1\n", "def label():\n    raise ValueError('bad')\n"), [])


class LongElifChainTest(unittest.TestCase):
    """Bug 17139985657390672070: functions_of recursed once for each elif of a chain outside a function."""

    def spans(self, source: str) -> list:
        return [(f["function"], f["start"], f["end"]) for f in commands.functions_of(source)]

    def test_a_long_elif_chain_gives_the_functions(self):
        chain = "if x == 0:\n    pass\n" + "".join(f"elif x == {i}:\n    pass\n" for i in range(1, 1200))
        source = "def f():\n    pass\n\n" + chain + "else:\n    def g():\n        pass\n"
        self.assertEqual(self.spans(source), [("f", 1, 2), ("g", 2405, 2406)])

    def test_nested_blocks_keep_source_order_and_class_names(self):
        source = ("class C:\n    if a:\n        def m(self):\n            pass\n    else:\n        def m(self):\n"
                  "            pass\n\n\ntry:\n    def h():\n        pass\nexcept E:\n    def h():\n        pass\n")
        got = [(f["function"], f["start"], f["nth"], f["of"]) for f in commands.functions_of(source)]
        self.assertEqual(got, [("C.m", 3, 1, 2), ("C.m", 6, 2, 2), ("h", 11, 1, 2), ("h", 14, 2, 2)])

    def test_definitions_on_one_git_line_keep_source_order(self):
        # A lone "\r" ends a line for the parse but not for git, so these definitions share one git line.
        got = [f["function"] for f in commands.functions_of("class C:\r    def m(self): pass\rdef f(): pass\n")]
        self.assertEqual(got, ["C.m", "f"])
        source = "if a:\r    def h(): return 1\relse:\r    def h():\n        return 2\n"
        got = [(f["function"], f["start"], f["end"], f["nth"]) for f in commands.functions_of(source)]
        self.assertEqual(got, [("h", 1, 1, 1), ("h", 1, 2, 2)])


class NoTestRunner:
    """A fix worker that fixes the repro and writes no test file."""

    def run(self, graph, folder):
        (folder / "pkg" / "FIXED.txt").write_text("A")
        return {"status": "pass", "cost_usd": 0, "seconds": 0, "steps": [{"node": "review", "verdict": "PASS"}]}


class TestFileInBaseTest(unittest.TestCase):
    """Bug 04691152573846801109: cmd_fix named the new test file after the slug even when the base held it."""

    def names(self, files: list, runner) -> tuple:
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), files)
            r = run_fix(out, runner)
            spec = json.loads((out / "fixinfo" / "pkg-mod" / "spec.json").read_text())
            run = json.loads((out / "fix.json").read_text())["runs"][0]
            record = json.loads(commands.Context(out, runner).record_path(run).read_text())
            return spec["test_file"], record["test_file"], r["worktrees"][0]["check"]

    def test_a_test_file_in_the_base_gives_the_next_free_name(self):
        spec, record, _ = self.names(["pkg/mod.py", "tests/test_hpfix_pkg_mod.py", "tests/test_hpfix_pkg_mod_2.py"],
                                     MarkRunner())
        self.assertEqual((spec, record), ("tests/test_hpfix_pkg_mod_3.py", "tests/test_hpfix_pkg_mod_3.py"))

    def test_a_fix_with_no_new_test_is_rejected_when_the_base_holds_the_plain_name(self):
        spec, _, check = self.names(["pkg/mod.py", "tests/test_hpfix_pkg_mod.py"], NoTestRunner())
        self.assertEqual((spec, check), ("tests/test_hpfix_pkg_mod_2.py", "reject"))

    def test_no_test_file_in_the_base_keeps_the_plain_name(self):
        spec, record, _ = self.names(["pkg/mod.py"], MarkRunner())
        self.assertEqual((spec, record), ("tests/test_hpfix_pkg_mod.py", "tests/test_hpfix_pkg_mod.py"))

    def names_of(self, files: list, only=None) -> dict:
        with tempfile.TemporaryDirectory() as t:
            out = fix_folder(Path(t).resolve(), files)
            run_fix(out, MarkRunner(), only)
            specs = [json.loads(p.read_text()) for p in sorted((out / "fixinfo").glob("*/spec.json"))]
            return {spec["file"]: spec["test_file"] for spec in specs}

    def test_a_name_with_a_number_is_not_the_plain_name_of_another_file(self):
        # Bug 15763901203608148399: pkg/mod.py with the number 2 and pkg/mod_2.py got one test file name.
        files = ["pkg/mod.py", "pkg/mod_2.py", "tests/test_hpfix_pkg_mod.py"]
        self.assertEqual(self.names_of(files), {"pkg/mod.py": "tests/test_hpfix_pkg_mod_3.py",
                                                  "pkg/mod_2.py": "tests/test_hpfix_pkg_mod_2.py"})
        # A file that `--only` leaves out keeps its plain name free for a later call.
        self.assertEqual(self.names_of(files, ["A"]), {"pkg/mod.py": "tests/test_hpfix_pkg_mod_3.py"})

    def test_two_files_whose_plain_names_the_base_holds_get_two_names(self):
        files = ["pkg/mod.py", "pkg/mod_2.py", "tests/test_hpfix_pkg_mod.py", "tests/test_hpfix_pkg_mod_2.py"]
        self.assertEqual(self.names_of(files), {"pkg/mod.py": "tests/test_hpfix_pkg_mod_3.py",
                                                  "pkg/mod_2.py": "tests/test_hpfix_pkg_mod_2_2.py"})


if __name__ == "__main__":
    unittest.main()
