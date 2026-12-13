"""A scripted agent for the ledger demo. No model call.

hpflow starts it through `--adapter command --agent-cmd "python3 agent.py {folder} {prompt_file}"`. It reads the
prompt, finds its role, and writes the files that a worker of that role writes. The environment variable
`DEMO_TEST` (weak or strong) picks the regression test that the fix worker writes.
"""
from __future__ import annotations

import json
import os
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

REPRO = "def run():\n    from pkg.mod import clamp\n    return repr(clamp(20, 0, 10))\n"


def main() -> int:
    folder, prompt = Path(sys.argv[1]), Path(sys.argv[2]).read_text(encoding="utf-8")
    # The build prompt also shows the judge rubric (the gate preview), so the build role comes first.
    if "Write regression tests in the new file" in prompt:
        test_file = re.search(r"Write regression tests in the new file `([^`]+)`", prompt).group(1)
        mod = folder / "pkg" / "mod.py"
        mod.write_text((HERE / "mod_fixed.py").read_text(encoding="utf-8"), encoding="utf-8")
        kind = os.environ.get("DEMO_TEST", "strong")
        (folder / test_file).parent.mkdir(parents=True, exist_ok=True)
        (folder / test_file).write_text((HERE / f"regression_{kind}.txt").read_text(encoding="utf-8"), encoding="utf-8")
        print(f"VERDICT: PASS - fixed clamp and wrote the {kind} test")
    elif "Rubric." in prompt:
        print("VERDICT: PASS - the fix is at the cause and the tests follow the rules")
    elif "verdicts.json" in prompt:
        claims = json.loads((folder / "claims.json").read_text(encoding="utf-8"))
        out = [{"k": c["k"], "verdict": "real", "duplicate_of": None,
                "what_goes_wrong": "a value above hi is not limited", "caller": "pkg/mod.py:1",
                "evidence": [{"file": "pkg/mod.py", "line": 2, "quote": "Return x limited to the range lo..hi."}],
                "severity": "medium", "fix_idea": "return hi for x > hi"} for c in claims]
        (folder / "verdicts.json").write_text(json.dumps(out), encoding="utf-8")
        print("VERDICT: PASS - verdicts written")
    else:
        findings = [{"n": 1, "claim": "clamp(20, 0, 10) returns 20, above hi", "expected": "10", "confidence": "high"}]
        (folder / "findings.json").write_text(json.dumps(findings), encoding="utf-8")
        (folder / "finding_1.py").write_text(REPRO, encoding="utf-8")
        print("VERDICT: PASS - report written")
    return 0


if __name__ == "__main__":
    sys.exit(main())
