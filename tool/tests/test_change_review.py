"""Tests of the change review (`hpf change`). A fake runner writes the files of the worker. No test makes a model call."""
from __future__ import annotations

import json
import sys
import types
from pathlib import Path
from typing import Any, Dict

TOOL = Path(__file__).resolve().parent.parent
for entry in (str(TOOL), str(TOOL / "tests")):
    if entry not in sys.path:
        sys.path.insert(0, entry)

from test_hpflow import FakeRunner, FlowCase  # noqa: E402

# `add` gives a + b before the change and a - b after it. `sub` gives a - b on the two sources.
SURVEY_REPROS = {
    1: "def run():\n    from pkg.mod import add\n    return repr(add(2, 3))\n",
    2: "def run():\n    from pkg.mod import sub\n    return repr(sub(5, 3))\n",
}
SURVEY = [
    {"n": 1, "file": "project/pkg/mod.py", "function": "add", "claim": "add subtracts after the change", "expected": "5",
     "reached": "the command `sum`, pkg/cli.py:3", "confidence": "high"},
    {"n": 2, "file": "pkg/mod.py", "function": "sub", "claim": "sub changed", "expected": "2", "confidence": "medium"},
    {"n": 3, "file": "tests/test_mod.py", "function": "SubTest.test_sub", "claim": "in a test file", "expected": "x"},
]
PROMISES = [{"p": 1, "promise": "add returns the sum", "from": "pkg/mod.py:2"},
            {"p": 2, "promise": "sub  does not\nchange", "from": "docs/CHANGELOG.md:3"},
            {"p": 3, "promise": "add returns the sum", "from": "a second place"}]
# The reports of the session of a statement, by the text of the statement.
PROMISE_REPROS = {
    1: "def run():\n    from pkg.mod import add\n    return repr(add(1, 1))\n",
    2: "import os\n\ndef run():\n    return repr(os.getpid())\n",
    3: "def run():\n    from pkg.mod import add\n    return repr(add(2, 2))\n",
    4: "def run():\n    from pkg.mod import add\n    return repr(add(3, 3))\n",
}
PROMISE_FINDINGS = {
    "add returns the sum": [
        {"n": 1, "file": "pkg/mod.py", "function": "add", "claim": "add(1, 1) is 0", "expected": "2", "confidence": "high"},
        {"n": 2, "file": "pkg/mod.py", "function": "add", "claim": "a repro with a result that is not stable", "expected": "x"},
        {"n": 3, "file": "pkg/mod.py", "function": "no_such_function", "claim": "names no function", "expected": "x"},
        # One more than the limit of a session: the gate does not read it.
        {"n": 4, "file": "pkg/mod.py", "function": "add", "claim": "over the limit", "expected": "x"}],
    "sub does not change": [],
}


class ChangeRunner(FakeRunner):
    """The workers of the change review write their reports. Each other worker is that of `FakeRunner`."""

    def run(self, graph: Dict[str, Any], folder: Path) -> Dict[str, Any]:
        if not (folder / "change.diff").exists():
            return super().run(graph, folder)
        assert (folder / "base" / "pkg" / "mod.py").read_text() != (folder / "project" / "pkg" / "mod.py").read_text()
        part = "promise" if (folder / "promise.json").exists() else "survey"
        if part == "survey" and not self.no_report:
            (folder / "promises.json").write_text(json.dumps(PROMISES))
            (folder / "findings.json").write_text(json.dumps(SURVEY))
            for n, text in SURVEY_REPROS.items():
                (folder / f"finding_{n}.py").write_text(text)
        elif part == "promise":
            text = json.loads((folder / "promise.json").read_text())["promise"]
            (folder / "findings.json").write_text(json.dumps(PROMISE_FINDINGS[text]))
            for n in [f["n"] for f in PROMISE_FINDINGS[text]]:
                (folder / f"finding_{n}.py").write_text(PROMISE_REPROS[n])
        with self.lock:
            self.calls.append({"kind": "change", "part": part, "model": graph["defaults"]["model"],
                               "adapter": graph["defaults"]["adapter"], "folder": str(folder), "graph": graph})
        return {"status": "done", "steps": [{"node": "work", "ok": True, "verdict": "PASS", "seconds": 7, "cost_usd": 0.5}],
                "jobs": ["j"], "cost_usd": 0.5, "seconds": 7}

    def parts(self, part: str) -> list:
        return [c for c in self.calls if c["kind"] == "change" and c["part"] == part]


class ChangeCase(FlowCase):
    def setUp(self) -> None:
        super().setUp()
        self.runner = ChangeRunner()

    def change(self, *extra: str) -> tuple:
        return self.hpf("change", "--changed", "HEAD~1..HEAD", "--repro-timeout", "10", *extra)

    def rows(self, kind: str) -> Dict[int, Dict[str, Any]]:
        return {f["n"]: f for f in json.loads((self.out / "change.json").read_text())["findings"] if f["kind"] == kind}


class ChangeReviewTest(ChangeCase):
    def test_one_survey_session_then_one_session_for_each_statement(self):
        self.init()
        code, r = self.change()
        self.assertEqual(code, 0, r)
        # Three entries of promises.json, two texts: the space of a text does not make a second statement.
        self.assertEqual((r["runs"], r["worker_runs"], r["promises"], r["findings"]), (3, 3, 2, 6), r)
        self.assertEqual((len(self.runner.parts("survey")), len(self.runner.parts("promise"))), (1, 2))
        self.assertEqual(r["cost_usd_api_equivalent"], 1.5)
        survey = self.runner.parts("survey")[0]
        self.assertIn("-    return a + b", (Path(survey["folder"]) / "change.diff").read_text())
        task = survey["graph"]["nodes"][0]["task"]
        for text in ("`base/`", "promises.json", "regression", "less than 5 seconds"):
            self.assertIn(text, task)
        tasks = [c["graph"]["nodes"][0]["task"] for c in self.runner.parts("promise")]
        self.assertTrue(any("> sub does not change" in t and "`docs/CHANGELOG.md:3`" in t for t in tasks), tasks)
        stored = json.loads((self.out / "change.json").read_text())
        self.assertEqual([(q["p"], q["promise"], q["tried"], q["findings"]) for q in stored["promises"]],
                         [(1, "add returns the sum", True, 3), (2, "sub does not change", True, 0)])

    def test_the_script_gate_of_a_regression(self):
        self.init()
        self.change()
        rows = self.rows("regression")
        # Another result on the source before the change.
        self.assertEqual((rows[1]["grade"], rows[1]["result"], rows[1]["result_base"]), (1, "-1", "5"))
        self.assertEqual((rows[1]["file"], rows[1]["function"], rows[1]["source"]), ("pkg/mod.py", "add", "hpf change"))
        # The old source gives the same result, so the change lost nothing.
        self.assertEqual(rows[2]["grade"], 0)
        self.assertIn("same result on the source before the change", rows[2]["reason"])
        self.assertEqual(rows[3]["grade"], 0)
        self.assertIn("a test file", rows[3]["reason"])

    def test_the_script_gate_of_a_broken_statement(self):
        self.init()
        code, r = self.change()
        rows = self.rows("promise")
        self.assertEqual((rows[1]["grade"], rows[1]["result"], rows[1]["result_base"]), (1, "0", "2"))
        self.assertEqual((rows[1]["promise"], rows[1]["promise_from"]), ("add returns the sum", "pkg/mod.py:2"))
        self.assertEqual(rows[2]["grade"], 0)
        self.assertIn("two results on one source", rows[2]["reason"])
        self.assertEqual(rows[3]["grade"], 0)
        self.assertIn("names no function of the audit", rows[3]["reason"])
        self.assertNotIn(4, rows)
        self.assertEqual(r["grade_1"], 2)

    def test_a_long_statement_of_two_passes_is_one_statement(self):
        long_text = "add returns the sum " * 40
        global PROMISES
        saved = PROMISES
        PROMISES = [{"p": 1, "promise": long_text, "from": "pkg/mod.py:2"}]
        key = long_text.strip()[:600]
        PROMISE_FINDINGS[key] = []
        try:
            self.init()
            code, r = self.change("--passes", "2")
        finally:
            PROMISES = saved
            PROMISE_FINDINGS.pop(key, None)
        self.assertEqual((len(self.runner.parts("survey")), r["promises"], len(self.runner.parts("promise"))), (2, 1, 1), r)

    def test_max_promises_limits_the_sessions(self):
        self.init()
        code, r = self.change("--max-promises", "1")
        self.assertEqual((code, r["runs"], r["promises"], r["promises_not_tried"]), (0, 2, 2, ["sub does not change"]), r)
        stored = json.loads((self.out / "change.json").read_text())
        self.assertEqual([q["tried"] for q in stored["promises"]], [True, False])

    def test_max_promises_zero_runs_only_the_survey(self):
        self.init()
        code, r = self.change("--max-promises", "0")
        self.assertEqual((code, r["runs"], r["findings"]), (0, 1, 3), r)
        self.assertEqual(self.runner.parts("promise"), [])

    def test_verify_reads_a_finding_of_the_change_review(self):
        self.init()
        self.assertEqual(self.change()[0], 0)
        code, r = self.hpf("verify")
        self.assertEqual(code, 0, r)
        self.assertEqual((r["claims"], r["confirmed_bugs"]), (2, 1), r)
        call = next(c for c in self.runner.calls if c["kind"] == "verify")
        claims = json.loads((Path(call["folder"]) / "claims.json").read_text())
        self.assertEqual([c["from_the_change_review"] for c in claims], [True, True])
        self.assertEqual(sorted(c["result_before_the_change"] for c in claims), ["2", "5"])
        # The way from normal use that the reviewer named goes to the verifier. A finding with none has no such key.
        self.assertEqual([c.get("reached_as_the_review_says") for c in sorted(claims, key=lambda c: c["result_before_the_change"])],
                         [None, "the command `sum`, pkg/cli.py:3"])
        self.assertIn("review of the whole change", call["graph"]["nodes"][0]["task"])
        bug = json.loads((self.out / "confirmed.json").read_text())[0]
        self.assertEqual(bug["sources"], ["hpf change"])
        self.assertIn("hpf change", (self.out / "REPORT.md").read_text())
        code, s = self.hpf("status")
        self.assertEqual(s["steps"]["change"]["runs"], 3)
        self.assertNotIn("targets: not run", s["not_done"])
        self.assertNotIn("review: not run", s["not_done"])

    def test_a_claim_of_the_review_has_no_change_keys(self):
        self.through_verify()
        call = next(c for c in self.runner.calls if c["kind"] == "verify")
        claims = json.loads((Path(call["folder"]) / "claims.json").read_text())
        self.assertTrue(all("from_the_change_review" not in c for c in claims))
        self.assertNotIn("review of the whole change", call["graph"]["nodes"][0]["task"])
        code, s = self.hpf("status")
        self.assertNotIn("change", s["steps"])

    def test_the_findings_of_the_two_reviews_go_to_one_verify(self):
        self.init()
        self.hpf("targets", "--changed", "HEAD~1..HEAD")
        self.assertEqual(self.hpf("review", "--repro-timeout", "2")[0], 0)
        self.assertEqual(self.change()[0], 0)
        code, r = self.hpf("verify")
        self.assertEqual(code, 0, r)
        sources = {c["source"] for c in json.loads((self.out / "verify.json").read_text())["claims"]}
        self.assertEqual(sources, {"hpf review", "hpf change"})

    def test_a_second_call_reuses_the_runs(self):
        self.init()
        self.change()
        code, r = self.change()
        self.assertEqual((code, r["worker_runs"], r["reused"]), (0, 0, 3), r)
        self.assertEqual(len(self.runner.parts("survey")), 1)

    def test_a_range_that_does_not_end_at_the_audit_is_a_usage_error(self):
        self.init()
        code, r = self.hpf("change", "--changed", "HEAD~1..HEAD~1")
        self.assertEqual(code, 2, r)
        self.assertIn("ends at", r["usage_error"])
        code, r = self.hpf("change", "--changed", "HEAD")
        self.assertEqual((code, r["usage_error"]), (2, "--changed takes A..B"))
        self.assertEqual(self.runner.calls, [])

    def test_a_range_with_no_change_starts_no_worker(self):
        self.init()
        code, r = self.hpf("change", "--changed", "HEAD..HEAD")
        self.assertEqual((code, r["runs"], r["findings"]), (0, 0, 0), r)
        self.assertEqual(self.runner.calls, [])

    def test_a_survey_with_no_report_is_a_failed_run(self):
        self.init()
        self.runner.no_report = True
        code, r = self.change()
        self.assertEqual(code, 1, r)
        self.assertEqual((len(r["failed_runs"]), r["promises"]), (1, 0))
        code, s = self.hpf("status")
        self.assertIn("change: 1 runs failed", s["not_done"])


class CommitTreeTest(ChangeCase):
    def test_a_commit_with_none_of_the_paths_gives_an_empty_folder(self):
        from hpflow import commands
        self.init()
        ctx = types.SimpleNamespace(out=self.out)
        tree = commands.commit_tree(ctx, self.repo, "HEAD", ["no_such_dir"], "base")
        self.assertTrue(tree.is_dir())
        self.assertEqual(list(tree.iterdir()), [])
        tree = commands.commit_tree(ctx, self.repo, "HEAD~1", ["pkg", "no_such_dir"], "base")
        self.assertEqual(sorted(x.name for x in tree.iterdir()), ["pkg"])


    def test_a_file_with_export_ignore_is_in_the_folders(self):
        from hpflow import commands
        from hpflow.common import git
        (self.repo / ".gitattributes").write_text("pkg/mod.py export-ignore\n")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "attributes")
        self.init()
        # The snapshot of init and the folders of the change review and of the gate.
        self.assertTrue((self.out / "src" / "pkg" / "mod.py").is_file())
        ctx = types.SimpleNamespace(out=self.out)
        tree = commands.commit_tree(ctx, self.repo, "HEAD", ["pkg"], "gate")
        self.assertEqual(sorted(x.name for x in (tree / "pkg").iterdir()), ["__init__.py", "mod.py"])
        self.assertEqual(sorted(x.name for x in self.out.iterdir() if x.suffix == ".index"), [])


class AuditChangeReviewTest(ChangeCase):
    def audit(self, *extra: str) -> tuple:
        return self.hpf("audit", "--repo", str(self.repo), "--ref", "HEAD", "--python", sys.executable,
                        "--test-cmd", "{python} -m unittest {tests}", "--repro-timeout", "10", *extra)

    def test_the_audit_runs_the_change_review_on_request(self):
        code, r = self.audit("--changed", "HEAD~1..HEAD", "--change-review", "--change-model", "opus")
        self.assertEqual([s["command"] for s in r["steps"]], ["init", "targets", "review", "change", "verify"], r)
        self.assertEqual({c["model"] for c in self.runner.calls if c["kind"] == "change"}, {"claude-opus-5-5"})
        self.assertEqual(len(self.runner.parts("promise")), 2)

    def test_the_audit_has_no_change_review_by_default(self):
        code, r = self.audit("--changed", "HEAD~1..HEAD")
        self.assertEqual([s["command"] for s in r["steps"]], ["init", "targets", "review", "verify"], r)
        self.assertEqual(self.runner.count("change"), 0)
        self.assertFalse((self.out / "change.json").exists())

    def test_the_audit_passes_max_promises(self):
        code, r = self.audit("--changed", "HEAD~1..HEAD", "--change-review", "--max-promises", "0")
        self.assertEqual(code, 0, r)
        self.assertEqual((len(self.runner.parts("survey")), len(self.runner.parts("promise"))), (1, 0))

    def test_the_audit_passes_the_passes_to_the_change_review(self):
        code, r = self.audit("--changed", "HEAD~1..HEAD", "--change-review", "--passes", "2", "--max-promises", "0")
        self.assertEqual(code, 0, r)
        self.assertEqual(len(self.runner.parts("survey")), 2)

    def test_the_change_review_needs_a_range(self):
        code, r = self.audit("--file", "pkg/mod.py", "--change-review")
        self.assertEqual(code, 2, r)
        self.assertIn("--change-review needs --changed", r["usage_error"])
        self.assertEqual(self.runner.calls, [])
