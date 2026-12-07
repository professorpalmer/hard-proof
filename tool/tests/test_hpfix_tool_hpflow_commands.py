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
            (out / "audit.json").write_text(json.dumps({"commit": "abc", "repo": d, "paths": ["pkg"]}))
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
            ctx = type("C", (), {"lean": False, "effort": adapters.DEFAULT_EFFORT, "src": tmp})()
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
            (out / "audit.json").write_text(json.dumps({"repo": t, "paths": ["pkg"]}))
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
            r = init(out, repo)
            self.assertEqual((r["snapshot"], snapshot(out)), ("written", ["README.md", "pkg/__init__.py"]))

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


if __name__ == "__main__":
    unittest.main()
