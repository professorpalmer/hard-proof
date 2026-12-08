"""Regression tests of shell_quote, run_group, git, digest and repro_state in hpflow.common."""
from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
import time
import unittest
from pathlib import Path

TOOL = Path(__file__).resolve().parent.parent
if str(TOOL) not in sys.path:
    sys.path.insert(0, str(TOOL))

from hpflow import common  # noqa: E402
from hpflow.common import digest, repro_state, run_group, run_snippet, shell_quote  # noqa: E402


class WindowsQuoteTest(unittest.TestCase):
    def setUp(self):
        self.old = common.WINDOWS
        common.WINDOWS = True

    def tearDown(self):
        common.WINDOWS = self.old

    def test_cmd_metacharacters_are_quoted(self):
        self.assertEqual(shell_quote("a&calc"), '"a&calc"')
        self.assertEqual(shell_quote(r"C:\R&D\out"), r'"C:\R&D\out"')
        self.assertEqual(shell_quote("a|b"), '"a|b"')

    def test_a_trailing_backslash_doubles_inside_quotes(self):
        self.assertEqual(shell_quote("C:\\R&D\\"), '"C:\\R&D\\\\"')

    def test_plain_and_spaced_arguments_keep_their_form(self):
        self.assertEqual(shell_quote(r"C:\Python\python.exe"), r"C:\Python\python.exe")
        self.assertEqual(shell_quote(r"C:\Program Files\a&b"), r'"C:\Program Files\a&b"')


class PosixQuoteTest(unittest.TestCase):
    def test_posix_quote_is_unchanged(self):
        old = common.WINDOWS
        common.WINDOWS = False
        try:
            self.assertEqual(shell_quote("a&calc"), "'a&calc'")
            self.assertEqual(shell_quote("plain"), "plain")
        finally:
            common.WINDOWS = old


@unittest.skipIf(os.name == "nt", "the test command uses POSIX sh")
class BackgroundChildTest(unittest.TestCase):
    def test_a_background_child_does_not_hold_the_result(self):
        start = time.monotonic()
        result = run_group("sleep 30 & echo done", shell=True, timeout=10)
        self.assertEqual(result, (0, "done\n", ""))
        self.assertLess(time.monotonic() - start, 8)

    def test_a_command_that_runs_too_long_still_times_out(self):
        code, out, _ = run_group("echo start; sleep 30", shell=True, timeout=1)
        self.assertIsNone(code)
        self.assertEqual(out, "start\n")

    def test_exit_code_output_and_input_stay(self):
        self.assertEqual(run_group("cat; echo err >&2; exit 3", shell=True, timeout=10, stdin="hi\n"),
                         (3, "hi\n", "err\n"))
        big = "x" * 1_000_000
        code, out, _ = run_group([sys.executable, "-c", "import sys; sys.stdout.write(sys.stdin.read())"],
                                 timeout=30, stdin=big)
        self.assertEqual((code, len(out)), (0, len(big)))


class GitExactBytesTest(unittest.TestCase):
    """A name that is not UTF-8 must come back from git() as the real name, so it can go back to git."""

    def setUp(self):
        import subprocess
        import tempfile
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name) / "repo"
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True, capture_output=True)
        blob = subprocess.run(["git", "-C", str(self.repo), "hash-object", "-w", "--stdin"], input=b"x\n",
                              check=True, capture_output=True).stdout.strip()
        # Index entries only: a file system such as APFS cannot hold the Latin-1 name.
        entries = b"".join(b"100644 " + blob + b"\t" + name + b"\0" for name in (b"caf\xe9.py", b"caf\xc3\xa9.py"))
        subprocess.run(["git", "-C", str(self.repo), "update-index", "-z", "--index-info"], input=entries,
                       check=True, capture_output=True)

    def tearDown(self):
        self.tmp.cleanup()

    def test_a_name_that_is_not_utf8_keeps_its_bytes(self):
        code, out = common.git(self.repo, "ls-files", "-z")
        self.assertEqual(code, 0)
        self.assertEqual(sorted(out.split("\0")[:-1]), sorted(["caf\udce9.py", "café.py"]))
        self.assertNotIn("�", out)
        # UTF-8 output and the output of text mode stay as before.
        self.assertEqual(common.decode("café\r\n".encode("utf-8"), exact=True), "café\r\n")
        self.assertEqual(common.decode(b"caf\xe9\r\n"), "caf�\n")
        self.assertEqual(run_group([sys.executable, "-c", "import sys; sys.stdout.write(sys.stdin.read())"],
                                   timeout=30, stdin="café\n"), (0, "café\n", ""))

    def test_names_from_ls_files_go_back_to_checkout_index(self):
        # As write_commit does it. --temp writes files with plain names, so each file system can run it.
        _, names = common.git(self.repo, "ls-files", "-z")
        code, out = common.git(self.repo, "checkout-index", "--temp", "-z", "--stdin", stdin=names)
        self.assertEqual(code, 0, out)
        self.assertNotIn("not in the cache", out)


# A name from git with the Latin-1 byte 0xE9, as git() gives it.
LATIN1_NAME = "pkg/caf\udce9.py"


class EscapedNameUsersTest(unittest.TestCase):
    """The code after git() takes a name with a surrogate escape and keeps its bytes."""

    def test_digest_of_an_escaped_name(self):
        import hashlib
        from hpflow.commands import make_target
        fn = {"function": "add", "nth": 1, "of": 1, "start": 1, "end": 2}
        target = make_target(LATIN1_NAME, fn, "changed")
        h = hashlib.sha256(b"target|pkg/caf\xe9.py|add").hexdigest()
        self.assertEqual(target["id"], str(int(h[:16], 16)).zfill(20))
        # The id of a UTF-8 name stays as before.
        h = hashlib.sha256("target|pkg/café.py|add".encode("utf-8")).hexdigest()
        self.assertEqual(common.digest("target", "pkg/café.py", "add"), str(int(h[:16], 16)).zfill(20))

    @unittest.skipIf(os.name == "nt", "the command tool is POSIX true")
    def test_a_task_that_names_an_escaped_file_is_written(self):
        import tempfile
        from hpflow import adapters
        from hpflow.direct import DirectRunner
        from hpflow.runner import agent_graph
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "work").mkdir()
            graph = agent_graph("f", f"Read {LATIN1_NAME}.", [], "command", "m",
                                adapters.payload("command", agent_cmd="true"))
            DirectRunner(root / "graphs").run(graph, root / "work")
            prompts = [p.read_bytes() for p in root.rglob("*.prompt.txt")]
            self.assertTrue(prompts)
            self.assertTrue(all(b"pkg/caf\xe9.py" in p for p in prompts), prompts)


TESTS = Path(__file__).resolve().parent
if str(TESTS) not in sys.path:
    sys.path.insert(0, str(TESTS))

from test_change_review import ChangeCase  # noqa: E402
from test_hpflow import FlowCase  # noqa: E402


class ChangeDiffBytesTest(ChangeCase):
    def setUp(self) -> None:
        super().setUp()
        # Content, not a name: each file system can hold it.
        (self.repo / "pkg" / "notes.txt").write_bytes(b"caf\xe9\n")
        common.git(self.repo, "add", "-A")
        # A runner can have no git identity, and then the commit fails.
        code, out = common.git(self.repo, "-c", "user.name=t", "-c", "user.email=t@localhost", "commit", "-q", "--amend",
                               "--no-edit")
        self.assertEqual(code, 0, out)

    def test_a_diff_that_is_not_utf8_keeps_its_bytes(self):
        self.init()
        code, r = self.change()
        self.assertEqual(code, 0, r)
        survey = self.runner.parts("survey")[0]
        self.assertIn(b"+caf\xe9\n", (Path(survey["folder"]) / "change.diff").read_bytes())


class ReportBytesTest(FlowCase):
    def test_a_report_with_an_escaped_name_is_written(self):
        from unittest import mock
        from hpflow import commands
        real = commands.report_md
        with mock.patch.object(commands, "report_md", lambda *a: real(*a) + f"\n{LATIN1_NAME}\n"):
            self.through_verify()
        self.assertIn(b"pkg/caf\xe9.py", (self.out / "REPORT.md").read_bytes())


def run_repro(module: str, snippet: str) -> dict:
    with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
        root = Path(tmp)
        (root / "tree").mkdir()
        (root / "tree" / "mod.py").write_text(module, encoding="utf-8")
        (root / "r.py").write_text(snippet, encoding="utf-8")
        return run_snippet(root / "tree", root / "r.py", root / "home", sys.executable)


class LoneSurrogateTest(unittest.TestCase):
    def test_a_text_with_a_lone_surrogate_from_json_has_a_digest(self):
        claim = json.loads('"cut emoji \\ud83d"')
        got = digest("outside", "pkg/m.py", "f", 1, claim)
        self.assertEqual((len(got), got.isdigit()), (20, True))
        self.assertNotEqual(got, digest("outside", "pkg/m.py", "f", 1, json.loads('"cut emoji \\ud83e"')))
        # A surrogate escape of a file name and a plain text keep their digest.
        name = b"pkg/\xff.py".decode("utf-8", "surrogateescape")
        h = hashlib.sha256(("outside|" + name).encode("utf-8", "surrogateescape")).hexdigest()
        self.assertEqual(digest("outside", name), str(int(h[:16], 16)).zfill(20))
        h = hashlib.sha256("a|1|\u00e9".encode("utf-8")).hexdigest()
        self.assertEqual(digest("a", 1, "\u00e9"), str(int(h[:16], 16)).zfill(20))

    def test_outside_and_model_texts_can_be_written_as_utf8(self):
        from hpflow import outside
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            path = Path(tmp) / "findings.json"
            path.write_bytes(b'[{"file": "pkg/caf\\udce9.py", "function": "f", "claim": "cut \\ud83d emoji \\ud83d\\ude00",'
                             b' "source": "tool \\udfff"}]')
            entries, _ = outside.read(path)
            e = entries[0]
            # Each later UTF-8 write, as of REPORT.md and of a prompt, must not fail.
            text = "|".join((e["file"], e["claim"], e["source"])).encode("utf-8", "surrogateescape")
            self.assertEqual(text, "pkg/caf".encode() + b"\xe9.py|cut \xef\xbf\xbd emoji \xf0\x9f\x98\x80|tool \xef\xbf\xbd")
            got = common.read_json(path)
            self.assertEqual((got[0]["claim"], got[0]["file"]), (e["claim"], "pkg/caf\udce9.py"))


class RenamedParameterTest(unittest.TestCase):
    CAUGHT = ("def run():\n    from mod import f\n    try:\n        return repr(f(value=1))\n"
              "    except Exception as e:\n        return type(e).__name__\n")

    def test_a_keyword_that_the_code_renamed_is_unknown(self):
        got = run_repro("def f(item):\n    return item\n", "def run():\n    from mod import f\n    return repr(f(value=1))\n")
        self.assertEqual((got.get("ok"), got.get("error")), (False, "TypeError"), got)
        self.assertEqual(repro_state(got, "1"), "unknown")
        # A TypeError of the body of the code stays a new result.
        got = run_repro("def f(item):\n    return item + 'x'\n", "def run():\n    from mod import f\n    return repr(f(item=1))\n")
        self.assertEqual((got.get("ok"), got.get("error")), (False, "TypeError"), got)
        self.assertEqual(repro_state(got, "1"), "new")

    def test_a_caught_binding_error_is_unknown(self):
        got = run_repro("def f(item):\n    return item\n", self.CAUGHT)
        self.assertEqual((got.get("ok"), got.get("result")), (True, "TypeError"), got)
        self.assertEqual(repro_state(got, "1"), "unknown")
        # A caught TypeError of the body of the code, and one that the code catches itself, stay new.
        got = run_repro("def f(value):\n    return value + 'x'\n", self.CAUGHT)
        self.assertEqual((got.get("ok"), got.get("result")), (True, "TypeError"), got)
        self.assertEqual(repro_state(got, "1"), "new")
        got = run_repro("def g(a):\n    return a\n\n\ndef f(value):\n    try:\n        return g(b=value)\n"
                        "    except TypeError:\n        return 2\n", self.CAUGHT)
        self.assertEqual((got.get("ok"), got.get("result")), (True, "2"), got)
        self.assertEqual(repro_state(got, "1"), "new")

    def test_a_binding_error_through_a_decorator_is_unknown(self):
        module = ("def deco(fn):\n    def wrapper(*a, **k):\n        return fn(*a, **k)\n    return wrapper\n\n\n"
                  "@deco\ndef f(item):\n    return item\n")
        got = run_repro(module, "def run():\n    from mod import f\n    return repr(f(value=1))\n")
        self.assertEqual(repro_state(got, "1"), "unknown")
        self.assertEqual(repro_state(run_repro(module, self.CAUGHT), "1"), "unknown")

    def test_other_binding_errors_are_unknown(self):
        for module, call in (("def f(a, b):\n    return a\n", "f(1)"),
                             ("def f(a, /):\n    return a\n", "f(a=1)"),
                             ("def f():\n    return 1\n", "f(1)"),
                             ("def f(a, *, b):\n    return a\n", "f(1)")):
            got = run_repro(module, f"def run():\n    from mod import f\n    return repr({call})\n")
            self.assertEqual((got.get("error"), repro_state(got, "1")), ("TypeError", "unknown"), (call, got))


class CaughtImportErrorTest(unittest.TestCase):
    SNIPPET = ("def run():\n    try:\n        from mod import f\n        return repr(f())\n"
               "    except Exception as e:\n        return type(e).__name__\n")

    def test_a_caught_import_error_of_a_removed_name_is_unknown(self):
        got = run_repro("def g():\n    return 1\n", self.SNIPPET)
        self.assertEqual((got.get("ok"), got.get("result")), (True, "ImportError"), got)
        self.assertEqual(repro_state(got, "1"), "unknown")
        # Another caught exception of the code stays a new result.
        got = run_repro("def f():\n    raise ValueError('bad')\n", self.SNIPPET)
        self.assertEqual(repro_state(got, "1"), "new")

    def test_a_missing_class_name_in_quotes_is_unknown(self):
        for result in ("'AttributeError'", '"NameError"', "ModuleNotFoundError"):
            self.assertEqual(repro_state({"ok": True, "result": result}, "1"), "unknown", result)
        # The old result, and a text that only holds the name, keep their state.
        self.assertEqual(repro_state({"ok": True, "result": "ImportError"}, "ImportError"), "same")
        self.assertEqual(repro_state({"ok": True, "result": "'ImportError: x'"}, "1"), "new")


class BindingErrorInTheBodyTest(unittest.TestCase):
    MODULE = "def g(a):\n    return a\n\n\ndef f(x):\n    return g(x, 2)\n"

    def test_a_binding_error_in_the_body_of_the_code_is_new(self):
        got = run_repro(self.MODULE, "def run():\n    from mod import f\n    return f(1)\n")
        self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")), ("TypeError", False, "new"), got)
        got = run_repro(self.MODULE, RenamedParameterTest.CAUGHT.replace("value=1", "1"))
        self.assertEqual((got.get("result"), "not_bound" in got, repro_state(got, "1")), ("TypeError", False, "new"), got)

    def test_a_binding_error_in_the_body_of_a_variadic_function_is_new(self):
        got = run_repro("def g(a):\n    return a\n\n\ndef f(*xs):\n    return g(1, 2)\n",
                        "def run():\n    from mod import f\n    return f(1)\n")
        self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")), ("TypeError", False, "new"), got)

    def test_a_binding_error_of_a_builtin_or_a_same_named_call_in_the_body_is_new(self):
        for module in ("def f(x):\n    print(x, foo=1)\n",
                       "class Backend:\n    def f(self, x):\n        return x\n\n\nbackend = Backend()\n\n\n"
                       "def f(x):\n    return backend.f(x, 2)\n",
                       "def g(a):\n    return a\n\n\nclass f:\n    def __init__(self, x):\n        g(x, 2)\n"):
            got = run_repro(module, "def run():\n    from mod import f\n    return f(1)\n")
            self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")),
                             ("TypeError", False, "new"), (module, got))

    def test_a_binding_error_below_a_helper_of_the_tree_or_of_the_snippet_is_new(self):
        deep = "def g(a):\n    return a\n\n\ndef helper(x):\n    return g(x, 2)\n\n\ndef f(x):\n    return helper(x)\n"
        got = run_repro(deep, "def run():\n    from mod import f\n    return f(1)\n")
        self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")), ("TypeError", False, "new"), got)
        got = run_repro(self.MODULE, "def call():\n    from mod import f\n    return f(1)\n\n\n"
                                     "def run():\n    return call()\n")
        self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")), ("TypeError", False, "new"), got)
        got = run_repro("def g(a):\n    return a\n\n\nclass C:\n    @classmethod\n    def f(cls, x, done=None):\n"
                        "        return g(x, 2)\n", "def run():\n    from mod import C\n    return C.f(1, done=print)\n")
        self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")), ("TypeError", False, "new"), got)

    def test_a_call_that_does_not_fit_through_an_alias_or_on_many_lines_stays_unknown(self):
        deco = "def deco(fn):\n    def wrapper(*a, **k):\n        return fn(*a, **k)\n    return wrapper\n\n\n"
        for module, snippet in (
                (deco + "@deco\ndef f(item):\n    return item\n",
                 "def run():\n    from mod import f as h\n    return repr(h(value=1))\n"),
                (deco + "def _impl(item):\n    return item\n\n\nf = deco(_impl)\n",
                 "def run():\n    from mod import f\n    return repr(f(value=1))\n"),
                (deco + "@deco\ndef f(item):\n    return item\n",
                 "def run():\n    from mod import f\n    return repr(f(\n        value=1,\n    ))\n"),
                (deco + "class C:\n    @deco\n    def __init__(self, item):\n        self.item = item\n\n\n",
                 "def run():\n    from mod import C\n    return repr(C(value=1))\n")):
            got = run_repro(module, snippet)
            self.assertEqual((got.get("error"), repro_state(got, "1")), ("TypeError", "unknown"), (snippet, got))

    def test_a_call_that_does_not_fit_stays_unknown(self):
        got = run_repro(self.MODULE, "def run():\n    from mod import f\n    return f(1, 2)\n")
        self.assertEqual((got.get("error"), "not_bound" in got, repro_state(got, "1")), ("TypeError", True, "unknown"), got)

    def test_a_call_that_does_not_fit_through_a_decorator_with_a_helper_stays_unknown(self):
        snippet = "def run():\n    from mod import f\n    with f(value=1):\n        return 1\n"
        got = run_repro("import contextlib\n\n\n@contextlib.contextmanager\ndef f(item):\n    yield item\n", snippet)
        self.assertEqual((got.get("error"), repro_state(got, "1")), ("TypeError", "unknown"), got)
        module = ("def call(fn, a, k):\n    return fn(*a, **k)\n\n\ndef deco(fn):\n    def wrapper(*a, **k):\n"
                  "        return call(fn, a, k)\n    return wrapper\n\n\n@deco\ndef f(item):\n    return item\n")
        got = run_repro(module, "def run():\n    from mod import f\n    return repr(f(value=1))\n")
        self.assertEqual((got.get("error"), repro_state(got, "1")), ("TypeError", "unknown"), got)
        self.assertEqual(repro_state(run_repro(module, RenamedParameterTest.CAUGHT), "1"), "unknown")


class ThreadAfterRunTest(unittest.TestCase):
    def run_snippet_text(self, snippet: str) -> dict:
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp)
            (root / "tree").mkdir()
            (root / "r.py").write_text(snippet, encoding="utf-8")
            return run_snippet(root / "tree", root / "r.py", root / "home", sys.executable, timeout=3)

    def test_a_result_written_before_the_timeout_is_kept(self):
        got = self.run_snippet_text("import threading\nimport time\n\n\ndef run():\n"
                                    "    threading.Thread(target=time.sleep, args=(30,)).start()\n    return 1\n")
        self.assertEqual((got.get("ok"), got.get("result")), (True, "1"), got)

    def test_a_run_that_does_not_return_still_times_out(self):
        got = self.run_snippet_text("import time\n\n\ndef run():\n    time.sleep(30)\n    return 1\n")
        self.assertEqual(got.get("error"), "time limit", got)


class CaughtSyntaxErrorTest(unittest.TestCase):
    def test_a_caught_error_of_a_module_that_does_not_compile_is_unknown(self):
        got = run_repro("def f():\n    return (\n", CaughtImportErrorTest.SNIPPET)
        self.assertEqual((got.get("ok"), got.get("result")), (True, "SyntaxError"), got)
        self.assertEqual(repro_state(got, "1"), "unknown")
        # A module whose top level raises is caught the same way.
        got = run_repro("raise ValueError('bad')\n", CaughtImportErrorTest.SNIPPET)
        self.assertEqual((got.get("result"), repro_state(got, "1")), ("ValueError", "unknown"), got)

    def test_a_failed_import_caught_at_the_top_level_of_the_snippet_is_unknown(self):
        snippet = ("try:\n    from mod import f\n    r = repr(f())\nexcept Exception as e:\n    r = type(e).__name__\n\n\n"
                   "def run():\n    return r\n")
        got = run_repro("def f():\n    return (\n", snippet)
        self.assertEqual((got.get("result"), repro_state(got, "1")), ("SyntaxError", "unknown"), got)
        # A module that imports keeps its result.
        got = run_repro("def f():\n    return 2\n", snippet)
        self.assertEqual((got.get("result"), repro_state(got, "1")), ("2", "new"), got)

    def run_with_extra(self, extra: str, snippet: str) -> dict:
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp)
            (root / "tree").mkdir()
            (root / "tree" / "extra.py").write_text(extra, encoding="utf-8")
            (root / "tree" / "mod.py").write_text("def f():\n    return 2\n", encoding="utf-8")
            (root / "r.py").write_text(snippet, encoding="utf-8")
            return run_snippet(root / "tree", root / "r.py", root / "home", sys.executable)

    def test_a_caught_failed_import_stays_unknown_when_other_code_of_the_tree_runs(self):
        # A function of another module that runs after the failed import does not show that the target ran.
        snippet = ("def run():\n    try:\n        import extra\n        return repr(extra.h())\n"
                   "    except Exception as e:\n        from mod import f\n        f()\n        return type(e).__name__\n")
        got = self.run_with_extra("def h(:\n", snippet)
        self.assertEqual((got.get("result"), repro_state(got, "1")), ("SyntaxError", "unknown"), got)

    def test_a_caught_missing_optional_module_stays_new(self):
        # A module that is not in the tree did not fail to import as code of the tree.
        snippet = ("def run():\n    try:\n        import no_such_optional_module\n    except ImportError:\n        pass\n"
                   "    from mod import f\n    return repr(f())\n")
        got = self.run_with_extra("def h():\n    return 1\n", snippet)
        self.assertEqual((got.get("result"), "not_imported" in got, repro_state(got, "1")), ("2", False, "new"), got)

    def test_a_syntax_error_that_the_code_raises_on_its_input_stays_new(self):
        got = run_repro("def f():\n    return compile('(', '<unknown>', 'exec')\n", CaughtImportErrorTest.SNIPPET)
        self.assertEqual((got.get("result"), "not_imported" in got, repro_state(got, "1")),
                         ("SyntaxError", False, "new"), got)


class HashSeedTest(unittest.TestCase):
    """Bug 13839301970700938630: the child had a random hash seed."""

    def test_a_set_of_strings_gives_one_result_on_each_run(self):
        snippet = "def run():\n    return set('abcdefghijkl')\n"
        results = {run_repro("", snippet).get("result") for _ in range(4)}
        self.assertEqual(len(results), 1, results)

    def test_the_folder_of_the_child_is_not_on_the_import_path(self):
        # As with -I, a module in the folder that the child runs in is not importable when the import root is
        # another folder.
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp)
            (root / "tree" / "src").mkdir(parents=True)
            (root / "tree" / "stray.py").write_text("X = 1\n", encoding="utf-8")
            (root / "tree" / "src" / "mod.py").write_text("X = 2\n", encoding="utf-8")
            (root / "r.py").write_text("def run():\n    import mod\n    try:\n        import stray\n"
                                       "    except ImportError:\n        return repr(mod.X)\n    return 'stray'\n",
                                       encoding="utf-8")
            got = run_snippet(root / "tree", root / "r.py", root / "home", sys.executable, import_root="src")
        self.assertEqual(got.get("result"), "2", got)

    def test_a_module_of_the_tree_does_not_replace_a_module_of_the_runner(self):
        # The current folder is the tree. It must be off the import path before the runner imports its modules.
        for import_root in ("src", ""):
            with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
                root = Path(tmp)
                (root / "tree" / "src").mkdir(parents=True)
                for name in ("json", "dis", "traceback", "tokenize", "opcode"):
                    (root / "tree" / f"{name}.py").write_text("raise SystemExit(3)\n", encoding="utf-8")
                (root / "r.py").write_text("def run():\n    return '1'\n", encoding="utf-8")
                got = run_snippet(root / "tree", root / "r.py", root / "home", sys.executable, import_root=import_root)
            self.assertEqual((got.get("ok"), got.get("result")), (True, "1"), (import_root, got))


class FlagsOfTheAuditRunTest(unittest.TestCase):
    """Bug 03904797595949738217: a caught binding error that equals the old result read as "same"."""
    SNIPPET = ("def run():\n    from mod import f\n    try:\n        return repr(f(value=None))\n"
               "    except Exception as e:\n        return type(e).__name__\n")

    def test_a_call_that_no_longer_fits_is_unknown(self):
        got = run_repro("def f(item):\n    return item\n", self.SNIPPET)
        self.assertEqual((got.get("result"), "not_bound" in got), ("TypeError", True), got)
        self.assertEqual(repro_state(got, "TypeError", []), "unknown")

    def test_an_import_that_now_fails_is_unknown(self):
        snippet = ("def run():\n    try:\n        from mod import f\n    except Exception as e:\n"
                   "        return type(e).__name__\n    return 'ok'\n")
        got = run_repro("raise ValueError('x')\n", snippet)
        self.assertEqual((got.get("result"), "not_imported" in got), ("ValueError", True), got)
        self.assertEqual(repro_state(got, "ValueError", []), "unknown")

    def test_the_same_flag_on_the_audit_run_stays_same(self):
        got = run_repro("def f(item):\n    return item\n", self.SNIPPET)
        self.assertEqual(repro_state(got, "TypeError", ["not_bound"]), "same")
        self.assertEqual(common.run_flags(got), ["not_bound"])

    def test_a_record_of_an_older_hpflow_keeps_the_older_rule(self):
        # An older record has no result_flags, so the caller passes None and the same result stays "same".
        got = run_repro("def f(item):\n    return item\n", self.SNIPPET)
        self.assertEqual(repro_state(got, "TypeError", None), "same")
        self.assertEqual(repro_state(got, "TypeError", {}.get("result_flags")), "same")

    def test_a_type_error_of_the_body_stays_same(self):
        got = run_repro("def f(value):\n    return value + 1\n", self.SNIPPET)
        self.assertEqual((got.get("result"), "not_bound" in got), ("TypeError", False), got)
        self.assertEqual(repro_state(got, "TypeError"), "same")


class EscapedPathTest(unittest.TestCase):
    """Bug 03960460683032213433: a path that repr() escapes was not mapped."""

    def folders(self, tmp: str, name: str) -> tuple:
        out = Path(tmp).resolve() / name
        tree, src = out / "gate", out / "src"
        tree.mkdir(parents=True)
        src.mkdir()
        return tree, src

    def test_a_no_break_space_in_a_repr_result_is_mapped(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, src = self.folders(tmp, "my\xa0audit")
            got = common.snapshot_result(repr([str(tree / "m.py")]), tree, src)
            self.assertEqual(got, repr([str(src / "m.py")]))
            self.assertTrue(any(form in repr([str(tree / "m.py")]) for form in common.path_forms(tree)))

    def test_a_plain_path_is_mapped_as_before(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, src = self.folders(tmp, "audit")
            for result in (str(tree / "m.py"), repr([str(tree / "m.py")]), (tree / "m.py").as_posix()):
                self.assertNotIn(str(tree), common.snapshot_result(result, tree, src).replace("\\\\", "\\"))
            self.assertEqual(common.snapshot_result("1", tree, src), "1")


class ByteOrderMarkTest(unittest.TestCase):
    """Bug 09682741919554342522: a snippet with a UTF-8 byte order mark did not compile."""

    def run_bytes(self, data: bytes) -> dict:
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            (root / "tree").mkdir()
            (root / "r.py").write_bytes(data)
            return run_snippet(root / "tree", root / "r.py", root / "home", sys.executable)

    def test_a_snippet_with_a_byte_order_mark_runs(self):
        got = self.run_bytes(b"\xef\xbb\xbfdef run():\n    return 'ran'\n")
        self.assertEqual((got.get("ok"), got.get("result")), (True, "ran"), got)
        # Near inputs keep their old result: a file without the mark runs, a mark inside the code is an error.
        got = self.run_bytes("def run():\n    return 'caf\xe9'\n".encode("utf-8"))
        self.assertEqual((got.get("ok"), got.get("result")), (True, "caf\xe9"), got)
        got = self.run_bytes(b"def run():\n    return 1\n\xef\xbb\xbfx = 1\n")
        self.assertEqual((got.get("ok"), got.get("error")), (False, "SyntaxError"), got)


class QuotedAndBytesPathTest(unittest.TestCase):
    """Bugs 17304509151374396899, 15384394031798283351 and 02750498325655426774: an apostrophe that repr() escapes
    and a path in the repr of bytes were not mapped."""

    folders = EscapedPathTest.folders

    def test_an_escaped_apostrophe_is_mapped(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, src = self.folders(tmp, "o'brien")
            result = repr(['File "%s", line 1' % (tree / "m.py")])
            self.assertIn("\\'", result)
            self.assertTrue(any(form in result for form in common.path_forms(tree)))
            got = common.snapshot_result(result, tree, src)
            self.assertEqual(got, repr(['File "%s", line 1' % (src / "m.py")]))
            # Near inputs keep their old result: the apostrophe without a double quote is not escaped.
            self.assertEqual(common.snapshot_result(str(tree / "m.py"), tree, src), str(src / "m.py"))
            self.assertEqual(common.snapshot_result(repr([str(tree / "m.py")]), tree, src), repr([str(src / "m.py")]))

    def test_a_non_ascii_path_in_a_bytes_repr_is_mapped(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, src = self.folders(tmp, "caf\xe9")
            got = common.snapshot_result(repr(os.fsencode(str(tree / "m.py"))), tree, src)
            self.assertEqual(got, repr(os.fsencode(str(src / "m.py"))))
            # On Windows the text with slashes is another text, so its bytes need a form of their own.
            got = common.snapshot_result(repr(os.fsencode((tree / "m.py").as_posix())), tree, src)
            self.assertEqual(got, repr(os.fsencode((src / "m.py").as_posix())))
            # Near inputs keep their old result: a text result and a bytes result without a path.
            self.assertEqual(common.snapshot_result(str(tree / "m.py"), tree, src), str(src / "m.py"))
            self.assertEqual(common.snapshot_result("b'1'", tree, src), "b'1'")

    def test_an_escaped_apostrophe_and_a_non_ascii_byte_in_a_bytes_repr_are_mapped(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            tree, src = self.folders(tmp, "caf\xe9 o'brien")
            for tree_path, src_path in ((str(tree / "m.py"), str(src / "m.py")),
                                        ((tree / "m.py").as_posix(), (src / "m.py").as_posix())):
                result = repr(b'File "' + os.fsencode(tree_path) + b'", line 1')
                self.assertIn("\\'", result)
                got = common.snapshot_result(result, tree, src)
                self.assertEqual(got, repr(b'File "' + os.fsencode(src_path) + b'", line 1'))


class FailedStrOfAnExceptionTest(unittest.TestCase):
    """Bug 15465643763695692738: an exception whose __str__ fails was reported as "no output"."""
    MOD = "class Bad(%s):\n    def __str__(self):\n        return self.missing\n\ndef f():\n    raise Bad()\n"
    SNIPPET = "import mod\n\ndef run():\n    return mod.f()\n"

    def test_the_exception_class_is_the_result(self):
        # A TypeError passes the tracer of binding errors first, which calls str() too.
        for base in ("Exception", "TypeError"):
            got = run_repro(self.MOD % base, self.SNIPPET)
            self.assertEqual((got.get("ok"), got.get("error")), (False, "Bad"), got)
            self.assertNotIn("not_bound", got)
            self.assertEqual(repro_state(got, "'value'"), "new")

    def test_an_exception_with_a_working_str_keeps_its_message(self):
        got = run_repro("def f():\n    raise ValueError('bad value')\n", self.SNIPPET)
        self.assertEqual((got.get("error"), got.get("message")), ("ValueError", "bad value"), got)


class QuotesOfTheSnapshotPathTest(unittest.TestCase):
    """Bug 13058284598635763116: a repr that holds a path in `'` keeps its quotes when the snapshot path has an
    apostrophe, although repr() puts that path in `"`."""

    def test_a_list_repr_gets_the_quotes_of_the_snapshot_path(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            tree, src = root / "tree", root / "O'Brien" / "src"
            # An earlier apostrophe, in a word or in a literal in `"`, does not pair with the quote of the path.
            for make in (lambda p: repr([str(p / "m.py")]), lambda p: repr((str(p / "m.py"), 1)),
                         lambda p: repr([os.fsencode(str(p / "m.py"))]), lambda p: repr(["it's", str(p / "m.py")]),
                         lambda p: "can't load " + repr([str(p / "m.py")])):
                self.assertEqual(common.snapshot_result(make(tree), tree, src, make(src)), make(src), make(tree))

    def test_near_inputs_keep_their_old_result(self):
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            tree, src = root / "tree", root / "O'Brien" / "src"
            old = repr([str(tree / "m.py")])
            # Another stored result, or none, gives the plain mapping. The path is compared in the form that it has
            # in a repr: on Windows, repr() doubles each backslash.
            plain = old.replace(repr(str(tree))[1:-1], repr(str(src))[1:-1])
            self.assertIn("O'Brien", plain)
            self.assertEqual(common.snapshot_result(old, tree, src, repr([str(src / "n.py")])), plain)
            self.assertEqual(common.snapshot_result(old, tree, src), plain)
            # A path that holds a double quote too stays in `'`.
            line = repr(['say "hi" %s' % (tree / "m.py")])
            self.assertEqual(common.snapshot_result(line, tree, src, repr(['say "hi" %s' % (src / "m.py")])),
                             repr(['say "hi" %s' % (src / "m.py")]))


class StrayApostropheTest(unittest.TestCase):
    """Bug 16887156953548197633: an apostrophe that opens no literal ("the '90s") was read as an opening quote."""

    def spans(self, text: str) -> list:
        return common.quoted_kinds(text, [(m, m + 4) for m in (text.index("/t/a"), text.rindex("/t/a"))])

    def test_a_stray_apostrophe_opens_no_literal(self):
        self.assertEqual(self.spans("the '90s log /t/a and ['/t/a']"), [0, 2])
        self.assertEqual(self.spans("the '90s log /t/a and /t/a"), [0, 0])
        self.assertEqual(self.spans("rock 'n roll: /t/a and /t/a"), [0, 0])
        # An apostrophe in a word closes no literal.
        self.assertEqual(self.spans("the '90s log /t/a isn't /t/a"), [0, 0])
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            tree, src = root / "tree", root / "my\xa0audit" / "src"
            for line in ("the '90s log %s and %r", "the '90s log %s isn't %r", "the '90s log %s of Bob's %r",
                         "the '90s log %s path=%r", "the '90s log %s Cfg(path=%r)", "the '90s log %s file:%r"):
                old, new = line % (tree / "m.py", [str(tree / "m.py")]), line % (src / "m.py", [str(src / "m.py")])
                self.assertEqual(common.snapshot_result(old, tree, src, new), new, line)
                # The repr of the text itself, as in the repr of a dataclass.
                old, new = line % (tree / "m.py", str(tree / "m.py")), line % (src / "m.py", str(src / "m.py"))
                self.assertEqual(common.snapshot_result(old, tree, src, new), new, line)

    def test_real_literals_keep_their_kind(self):
        self.assertEqual(self.spans("cannot open '/t/a' or '/t/a'."), [2, 2])
        self.assertEqual(self.spans("['x', '/t/a', b'/t/a']"), [2, 4])
        self.assertEqual(self.spans("{'k': \"it's /t/a\", 'v': \"/t/a\"}"), [1, 0])
        # A literal that ends in a letter or a slash closes before any text that is not a word.
        for after in ("=1", "->x", "/x", "(1)", "|x"):
            self.assertEqual(self.spans("'/t/a'%s '/t/a/'%s" % (after, after)), [2, 2], after)
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            tree, src = root / "tree", root / "my\xa0audit" / "src"
            for after in ("=1", "->x", "/x", "(1)", "|x"):
                for name in ("m.py", ""):
                    old = repr(str(tree / name) + ("/" if not name else "")) + after
                    new = repr(str(src / name) + ("/" if not name else "")) + after
                    self.assertEqual(common.snapshot_result(old, tree, src, new), new, old)
        # The mapping of a message with a stray apostrophe stays the raw path, as before.
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            tree, src = root / "tree", root / "my\xa0audit" / "src"
            line = "rock 'n roll: %s"
            self.assertEqual(common.snapshot_result(line % (tree / "m.py"), tree, src, line % (src / "m.py")),
                             line % (src / "m.py"))


class QuoteOfALiteralTest(unittest.TestCase):
    """Bug 15070727805956286660: a literal in `"` with an apostrophe kept its quotes when the snapshot path has a
    double quote, although repr() then puts it in `'` with the apostrophe escaped."""

    def test_a_literal_gets_the_quote_that_repr_gives_it(self):
        # A folder name with a double quote is only text here, as Windows cannot hold it.
        root = Path(tempfile.gettempdir()).resolve()
        tree, src = root / "tree", root / 'au"dit' / "src"
        for make in (lambda p: repr("can't open %s" % (p / "m.py")), lambda p: repr(["can't", "it's %s" % p]),
                     lambda p: repr(os.fsencode("can't open %s" % (p / "m.py")))):
            self.assertEqual(common.snapshot_result(make(tree), tree, src, make(src)), make(src), make(tree))

    def test_many_bytes_paths_are_mapped_without_the_search(self):
        # The quotes of each literal are written after the mapping, so the first reading is right.
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            tree, src = root / "tree", root / "o'br\xa0n" / "src"
            for count in (1, 13, 300):
                make = lambda p: repr([os.fsencode(str(p / ("m%d.py" % k))) for k in range(count)])  # noqa: E731
                self.assertEqual(common.snapshot_result(make(tree), tree, src, make(src)), make(src), count)
                start = time.monotonic()
                self.assertEqual(common.snapshot_result(make(tree), tree, src, "1"),
                                 common.snapshot_result(make(tree), tree, src))
                # A wide limit for a slow CI machine: a search of the combinations takes minutes here.
                self.assertLess(time.monotonic() - start, 20.0, count)

    def test_near_inputs_keep_their_old_result(self):
        root = Path(tempfile.gettempdir()).resolve()
        tree, src = root / "tree", root / 'au"dit' / "src"
        # Without an apostrophe the literal is in `'` both times.
        old = repr("open %s" % (tree / "m.py"))
        self.assertEqual(common.snapshot_result(old, tree, src, repr("open %s" % (src / "m.py"))),
                         repr("open %s" % (src / "m.py")))
        # Another stored result gives the plain mapping.
        old = repr("can't open %s" % (tree / "m.py"))
        self.assertEqual(common.snapshot_result(old, tree, src, "1"), common.snapshot_result(old, tree, src))


class StrayApostropheAndShortLiteralTest(unittest.TestCase):
    """Bug 11224362675272261462: a stray apostrophe was closed by the opening quote of a later ' ' or '.'."""

    spans = StrayApostropheTest.spans

    def test_a_short_literal_does_not_close_a_stray_apostrophe(self):
        self.assertEqual(self.spans("the '90s log /t/a sep ' ' '/t/a'"), [0, 2])
        self.assertEqual(self.spans("the '90s log /t/a sep '.' '/t/a'"), [0, 2])
        with tempfile.TemporaryDirectory(prefix="hpflow-") as tmp:
            root = Path(tmp).resolve()
            for name in ("my\xa0audit", "o'brien"):
                tree, src = root / "tree", root / name / "src"
                for line in ("the '90s log %s sep ' ' %r", "the '90s log %s sep '.' %r"):
                    old, new = line % (tree / "m.py", str(tree / "m.py")), line % (src / "m.py", str(src / "m.py"))
                    self.assertEqual(common.snapshot_result(old, tree, src, new), new, (name, line))
            # This line stays ambiguous to the quote rule, so the search over the forms of the path maps it.
            tree, src = root / "tree", root / "my\xa0audit" / "src"
            line = "the '90s log %s sep ', ' %r"
            old, new = line % (tree / "m.py", str(tree / "m.py")), line % (src / "m.py", str(src / "m.py"))
            self.assertEqual(common.snapshot_result(old, tree, src, new), new)

    def test_short_literals_keep_their_kind(self):
        self.assertEqual(self.spans("[' ', '/t/a', '.', '/t/a']"), [2, 2])
        self.assertEqual(self.spans("['a ', '/t/a'] and ['(','/t/a']"), [2, 2])
        self.assertEqual(self.spans("('/t/a:','/t/a')"), [2, 2])
        self.assertEqual(self.spans("the '90s log /t/a and /t/a"), [0, 0])


if __name__ == "__main__":
    unittest.main()
