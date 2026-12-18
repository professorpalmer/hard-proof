"""`targets` runs one repro that only loads each file with a target. When it does not run, the file is not reviewed.

A function whose repros cannot run counted as reviewed: the reviewer could show no claim, and the gate saw no open
bug. Static checks (a package, a crate, a vitest) do not see each cause: a missing package of the project, a crate
that does not build, a Rust file that is no module of a test target, an import that does not resolve. The probe runs
in the real runner, so each such cause gives a not-reviewed row. No model call.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from hpflow import commands, rust  # noqa: E402
from hpflow.common import UsageError  # noqa: E402

CARGO = shutil.which("cargo")
DEPS = os.environ.get("HPFLOW_TEST_NODE_MODULES")
HAVE_TS = bool(DEPS and shutil.which("node") and (Path(DEPS) / "typescript" / "package.json").is_file()
               and (Path(DEPS) / "vitest" / "vitest.mjs").is_file())
LOADS = "no repro can run for this file: a repro that only loads the file did not run"


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@localhost", *args],
                          check=True, capture_output=True, text=True).stdout


class ProbeTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        root = Path(self._tmp.name).resolve()
        self.repo, self.out = root / "repo", root / "out"
        self.repo.mkdir()
        git(self.repo, "init", "-q", "-b", "main")
        self.base = None

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write(self, rel: str, text: str) -> None:
        p = self.repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")

    def commit(self) -> str:
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "c")
        return git(self.repo, "rev-parse", "HEAD").strip()

    def targets(self, files: dict, changed: dict, paths) -> dict:
        for rel, text in files.items():
            self.write(rel, text)
        base = self.commit()
        for rel, text in changed.items():
            self.write(rel, text)
        self.commit()
        ctx = commands.Context(self.out, None)
        commands.cmd_init(ctx, str(self.repo), "HEAD", list(paths), sys.executable, None)
        return commands.cmd_targets(ctx, f"{base}..HEAD", None, None, 150, None)

    def gate(self) -> str:
        (self.out / "review.json").write_text(json.dumps({"runs": [], "findings": []}), encoding="utf-8")
        return commands.cmd_gate(commands.Context(self.out, None), None, 60, False)["verdict"]

    def test_a_python_module_whose_import_fails_is_not_reviewed(self):
        got = self.targets({"pkg/__init__.py": "", "pkg/ok.py": "def f(x):\n    return x\n",
                            "pkg/bad.py": "import no_such_package_of_hpflow\n\n\ndef g(x):\n    return x\n"},
                           {"pkg/ok.py": "def f(x):\n    return x + 1\n",
                            "pkg/bad.py": "import no_such_package_of_hpflow\n\n\ndef g(x):\n    return x + 1\n"},
                           ["pkg"])
        self.assertEqual(got["targets"], ["pkg/ok.py:f"])
        [row] = got["skipped"]
        self.assertEqual(row["file"], "pkg/bad.py")
        self.assertTrue(row["reason"].startswith(LOADS), row["reason"])
        self.assertIn("no_such_package_of_hpflow", row["reason"])
        self.assertEqual(self.gate(), "fail")

    def test_a_named_function_whose_file_does_not_load_is_refused(self):
        self.write("pkg/__init__.py", "")
        self.write("pkg/bad.py", "import no_such_package_of_hpflow\n\n\ndef g(x):\n    return x\n")
        self.commit()
        ctx = commands.Context(self.out, None)
        commands.cmd_init(ctx, str(self.repo), "HEAD", ["pkg"], sys.executable, None)
        with self.assertRaises(UsageError) as e:
            commands.cmd_targets(ctx, None, ["pkg/bad.py:g"], None, 150, None)
        self.assertIn("no repro can run for pkg/bad.py: a repro that only loads the file did not run", str(e.exception))

    @unittest.skipUnless(CARGO, "cargo is not installed")
    def test_a_rust_file_that_is_no_module_is_not_reviewed(self):
        # `src/orphan.rs` is in the crate folder, but no `mod` line makes it a module: no test target builds it.
        manifest = '[package]\nname = "c"\nversion = "0.1.0"\nedition = "2021"\n'
        got = self.targets({"rust/Cargo.toml": manifest,
                            "rust/src/lib.rs": "pub fn b(x: i32) -> i32 {\n    x\n}\n",
                            "rust/src/orphan.rs": "pub fn o(x: i32) -> i32 {\n    x\n}\n"},
                           {"rust/src/lib.rs": "pub fn b(x: i32) -> i32 {\n    x + 1\n}\n",
                            "rust/src/orphan.rs": "pub fn o(x: i32) -> i32 {\n    x + 1\n}\n"},
                           ["rust"])
        # The crate is in a folder, and the root has no Cargo.toml: before, each repro of it failed to build.
        self.assertEqual(got["targets"], ["rust/src/lib.rs:b"])
        [row] = got["skipped"]
        self.assertEqual(row["file"], "rust/src/orphan.rs")
        self.assertTrue(row["reason"].startswith(LOADS), row["reason"])

    @unittest.skipUnless(CARGO, "cargo is not installed")
    def test_a_repro_runs_in_a_crate_in_a_folder(self):
        # The root of the tree has no Cargo.toml: cargo must run from the folder of the crate.
        self.write("rust/Cargo.toml", '[package]\nname = "c"\nversion = "0.1.0"\nedition = "2021"\n')
        self.write("rust/src/lib.rs", "fn b(x: i32) -> i32 {\n    x + 1\n}\n")
        snippet = self.repo.parent / "finding_1.rs"
        snippet.write_text("fn run() -> String {\n    b(1).to_string()\n}\n", encoding="utf-8")
        got = rust.run_repro(self.repo, snippet, "rust/src/lib.rs", self.repo.parent / "home", 60,
                             self.repo.parent / "cargo")
        self.assertEqual(got, {"ok": True, "result": "2"})

    @unittest.skipUnless(HAVE_TS, "HPFLOW_TEST_NODE_MODULES with typescript and vitest is not set")
    def test_a_typescript_file_whose_import_does_not_resolve_is_not_reviewed(self):
        with mock.patch.dict(os.environ, {"HPFLOW_TYPESCRIPT": str(Path(DEPS) / "typescript")}):
            got = self.targets({"web/package.json": "{}",
                                "web/ok.ts": "export function f(x: number) {\n  return x;\n}\n",
                                "web/bad.ts": 'import pad from "no-such-package-of-hpflow";\n'
                                              "export function g(x: number) {\n  return pad(x);\n}\n"},
                               {"web/ok.ts": "export function f(x: number) {\n  return x + 1;\n}\n",
                                "web/bad.ts": 'import pad from "no-such-package-of-hpflow";\n'
                                              "export function g(x: number) {\n  return pad(x + 1);\n}\n"},
                               ["web"])
        self.assertEqual(got["targets"], ["web/ok.ts:f"])
        [row] = got["skipped"]
        self.assertEqual(row["file"], "web/bad.ts")
        self.assertTrue(row["reason"].startswith(LOADS), row["reason"])


if __name__ == "__main__":
    unittest.main()
