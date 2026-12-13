"""A live demo of the regression ledger and the mutation check, with a scripted agent (no model call).

    python3 tests/fixtures/ledger_demo/run_demo.py WORK_DIR

1. An audit finds and confirms one bug in clamp().
2. `fix` with a weak regression test: the test kills no mutant, so the fix check fails.
3. `fix --redo` with a strong test: it kills mutants, the fix is accepted, and the ledger gets a row.
4. The fix is merged, and the gate passes.
5. An edit of clamp() makes the row stale, and the gate fails and names it.
6. `hpf ledger run --stale` makes the row hold again, and the gate passes.
"""
from __future__ import annotations

import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict

HERE = Path(__file__).resolve().parent
TOOL = HERE.parent.parent.parent
PY = sys.executable
AGENT = f"{shlex.quote(PY)} {shlex.quote(str(HERE / 'agent.py'))} {{folder}} {{prompt_file}}"


def hpf(*args: str, test: str = "strong") -> Dict[str, Any]:
    env = dict(os.environ, PYTHONPATH=str(TOOL), DEMO_TEST=test)
    p = subprocess.run([PY, "-m", "hpflow", *args], capture_output=True, text=True, env=env)
    report = json.loads(p.stdout)
    report["exit_code"] = p.returncode
    return report


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=demo", "-c", "user.email=demo@localhost", *args],
                          check=True, capture_output=True, text=True).stdout.strip()


def show(title: str, report: Dict[str, Any], *paths: str) -> None:
    print(f"== {title}")
    for path in ("exit_code", *paths):
        v: Any = report
        try:
            for part in path.split("."):
                v = v[int(part)] if isinstance(v, list) else (v or {}).get(part)
        except (IndexError, ValueError, AttributeError):
            raise SystemExit("the report has no " + path + ":\n" + json.dumps(report, indent=1)[-3000:])
        print(f"  {path} = {json.dumps(v)}")


def logs(out: Path) -> None:
    """The logs of each worker run, for a reader of a failed demo."""
    for f in sorted((out / "direct").rglob("*")):
        if f.is_file() and not f.name.endswith("prompt.txt"):
            print(f"--- {f.relative_to(out)}\n{f.read_text(errors='replace')[-1500:]}")


def main() -> int:
    work = Path(sys.argv[1]).resolve()
    repo, out = work / "repo", work / "audit"
    for p in (repo, out):
        if p.exists():
            shutil.rmtree(p)
    (repo / "pkg").mkdir(parents=True)
    (repo / "tests").mkdir()
    (repo / "pkg" / "__init__.py").write_text("")
    (repo / "pkg" / "mod.py").write_text("def clamp(x, lo, hi):\n    return x\n")
    (repo / "tests" / "test_mod.py").write_text("import unittest\n\nfrom pkg.mod import clamp\n\n\n"
                                                "class T(unittest.TestCase):\n    def test_inside(self):\n"
                                                "        self.assertEqual(clamp(5, 0, 10), 5)\n")
    git(repo, "init", "-q", "-b", "main")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "first clamp")
    shutil.copy(HERE / "mod_buggy.py", repo / "pkg" / "mod.py")
    git(repo, "commit", "-q", "-am", "clamp: limit at the bottom")

    r = hpf("audit", "--repo", str(repo), "--ref", "HEAD", "--changed", "HEAD~1..HEAD", "--adapter", "command",
            "--agent-cmd", AGENT, "--model", "demo", "--models", "demo-a", "demo-b", "--python", PY,
            "--test-cmd", "{python} -m unittest {tests}", "--out", str(out))
    if not r.get("ok"):
        logs(out)
    show("audit", r, "ok", "steps.3.confirmed_bugs")

    fix = ("fix", "--out", str(out), "--model", "demo", "--judge-model", "demo", "--seed", "1")
    r = hpf(*fix, test="weak")
    show("fix with a weak test (expect a reject)", r, "ok", "worktrees.0.check", "worktrees.0.check_problems",
         "worktrees.0.test_strength")

    r = hpf(*fix, "--redo", test="strong")
    if not r.get("ok"):
        logs(out)
    show("fix --redo with a strong test", r, "ok", "worktrees.0.check", "worktrees.0.judge",
         "worktrees.0.test_strength", "worktrees.0.ledger_rows")

    tree = Path(r["worktrees"][0]["worktree"])
    git(tree, "add", "-A")
    git(tree, "commit", "-q", "-m", "fix clamp at the top")
    git(repo, "merge", "-q", "--ff-only", r["worktrees"][0]["branch"])
    row = json.loads((repo / ".hpflow" / "ledger.json").read_text())["rows"][0]
    print("== ledger row after the merge")
    print(json.dumps(row, indent=1))

    show("gate on the merged fix", hpf("gate", "--out", str(out), "--ref", "HEAD"), "verdict", "closed",
         "ledger.counts")

    mod = repo / "pkg" / "mod.py"
    mod.write_text(mod.read_text().replace("if x < lo:", "if lo > x:"))
    git(repo, "commit", "-q", "-am", "clamp: write the bottom test the other way")
    show("edit clamp, then gate (expect a fail)", hpf("gate", "--out", str(out), "--ref", "HEAD"), "verdict",
         "ledger.failing", "ledger.fix")
    show("hpf ledger status", hpf("ledger", "status", "--repo", str(repo)), "ok", "counts")
    show("hpf ledger run --stale", hpf("ledger", "run", "--stale", "--repo", str(repo), "--python", PY), "ok", "ran",
         "counts")
    git(repo, "commit", "-q", "-am", "ledger: run the regression tests again")
    show("gate after the ledger run", hpf("gate", "--out", str(out), "--ref", "HEAD"), "verdict", "closed",
         "ledger.counts")
    return 0


class Demo(unittest.TestCase):
    """The same demo as a test case: `python3 -m unittest fixtures.ledger_demo.run_demo` in `tests`. Not collected by
    the suite (the file name does not start with `test_`)."""

    def test_demo(self) -> None:
        # A fixed folder in the temp folder, so the audit folder and the repository stay for a reader.
        sys.argv[1:] = [os.environ.get("HPF_DEMO_DIR") or str(Path(tempfile.gettempdir()) / "hpf-ledger-demo")]
        self.assertEqual(main(), 0)


if __name__ == "__main__":
    sys.exit(main())
