"""TypeScript and JavaScript for hpflow: targets, repros, mutants and test runs.

The parse uses the `typescript` package of the repository under audit (`ts_helper.cjs`, run with node), so JSX,
template strings and regular expressions parse as the compiler parses them. A repro and a regression test run with
the vitest of the package of the file, with the vitest settings of that package (aliases, JSX, the test
environment), as `cargo test` runs a Rust repro. The installed dependencies come from the repository: each tree that
hpflow makes (the slot, a fix worktree, a copy of the fix check) gets a `node_modules` folder of links to the
`node_modules` folder of the repository.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .common import clean_text, digest, run_group, snippet_env

HELPER = Path(__file__).with_name("ts_helper.cjs")
# The suffixes of the files that this module reads. A `.d.ts` file holds no code (see `lang.unread_language`).
SUFFIXES = (".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs")
# The time of a vitest start (config, transform) that a test command adds to its own limit.
START_TIMEOUT = float(os.environ.get("HPFLOW_VITEST_START_TIMEOUT") or 300)
# The exit code of a test run that found no test file. pytest gives 5 for the same case.
NO_TESTS = 5
# The most mutants of one function: each mutant is a new vitest start.
MUTANT_LIMIT = 12
# The names of the vitest and vite config files, in the order that vitest reads them.
CONFIG_NAMES = [f"{base}.config.{ext}" for base in ("vitest", "vite") for ext in ("ts", "mts", "cts", "js", "mjs", "cjs")]
# The cache folders of node tools. A tree gets its own: a link would write into the repository.
CACHE_NAMES = {".vite", ".vitest", ".cache", ".tmp"}
# The prefix of each file that hpflow adds to a tree for one run, and removes after it.
PREFIX = "__hpflow_"


class Unavailable(Exception):
    """No node, or no `typescript` package for a file: hpflow cannot read the file."""


# ---------------------------------------------------------------- the parse

def find_typescript(repo: Optional[Path], file: str = "") -> Path:
    """The folder of the `typescript` package that parses `file` of `repo`: HPFLOW_TYPESCRIPT, else the nearest
    `node_modules/typescript` from the folder of the file up to the repository root."""
    env = os.environ.get("HPFLOW_TYPESCRIPT")
    if env:
        if not (Path(env) / "package.json").is_file():
            raise Unavailable(f"HPFLOW_TYPESCRIPT is {env}, a folder with no typescript package")
        return Path(env)
    if repo is not None:
        # A git worktree (a fix worktree) has no installed packages: then the main worktree of its repository.
        for root in dict.fromkeys([Path(repo).resolve(), main_worktree(Path(repo))]):
            if root is None:
                continue
            here = (root / file).parent if file else root
            for d in [here, *here.parents]:
                candidate = d / "node_modules" / "typescript" / "package.json"
                if candidate.is_file():
                    return candidate.parent
                if d == root:
                    break
    raise Unavailable("no `typescript` package: install the dependencies of the package of the file (npm ci), or "
                      "set HPFLOW_TYPESCRIPT to the folder of a typescript package")


def main_worktree(path: Path) -> Optional[Path]:
    """The main worktree of the git repository of `path`, or None."""
    try:
        p = subprocess.run(["git", "-C", str(path), "rev-parse", "--path-format=absolute", "--git-common-dir"],
                           capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return None
    common = Path(p.stdout.strip()) if p.returncode == 0 and p.stdout.strip() else None
    return common.parent.resolve() if common is not None and common.name == ".git" else None


def node() -> str:
    found = shutil.which("node")
    if not found:
        raise Unavailable("no `node` on PATH")
    return found


def helper(request: Dict[str, Any], ts_dir: Path) -> Any:
    """The answer of `ts_helper.cjs` to one request."""
    env = dict(os.environ, HPFLOW_TS_MODULE=str(ts_dir))
    p = subprocess.run([node(), str(HELPER)], input=json.dumps(request).encode("utf-8"), capture_output=True,
                       env=env, timeout=120)
    if p.returncode != 0:
        raise Unavailable("the TypeScript parse failed: " + p.stderr.decode("utf-8", "replace")[-500:])
    return json.loads(p.stdout.decode("utf-8"))


def to_index(text: str) -> List[int]:
    """The Python index of each UTF-16 offset of `text` (one more entry for the end). A character above U+FFFF is
    two UTF-16 units and one Python character."""
    out: List[int] = []
    for i, ch in enumerate(text):
        out.append(i)
        if ord(ch) > 0xFFFF:
            out.append(i)
    out.append(len(text))
    return out


def to_offset(text: str, index: int) -> int:
    """The UTF-16 offset of the Python index `index` of `text`."""
    return index + sum(1 for ch in text[:index] if ord(ch) > 0xFFFF)


def functions_of(text: str, name: str, ts_dir: Path) -> List[Dict[str, Any]]:
    """The functions of a TypeScript or JavaScript file, as `commands.functions_of` gives them for Python: name
    (`f`, `Cls.m`, `obj.m`, `ns.f`, `default`), first and last line (lines of git), `nth` and `of`, plus the offsets
    `at`, `to`, `body` and `body_end` (Python indexes). A function in a function is a part of the outer function."""
    index = to_index(text)
    out = []
    for fn in helper({"cmd": "functions", "name": name, "text": text}, ts_dir):
        at, to, body = index[fn["at"]], index[fn["to"]], index[fn["body"]]
        out.append({"function": fn["function"], "start": text.count("\n", 0, at) + 1,
                    "end": text.count("\n", 0, max(at, to - 1)) + 1, "at": at, "to": to, "body": body,
                    "body_end": index[fn["bodyEnd"]], "test": False})
    out.sort(key=lambda fn: fn["at"])
    count: Dict[str, int] = {}
    for fn in out:
        count[fn["function"]] = count.get(fn["function"], 0) + 1
        fn["nth"] = count[fn["function"]]
    for fn in out:
        fn["of"] = count[fn["function"]]
    return out


def parses(text: str, name: str, ts_dir: Path) -> bool:
    return bool(helper({"cmd": "parses", "name": name, "text": text}, ts_dir))


def find(text: str, name: str, fn_name: str, nth: int, ts_dir: Path) -> Optional[Dict[str, Any]]:
    fns = [f for f in functions_of(text, name, ts_dir) if f["function"] == fn_name]
    return fns[nth - 1] if 0 < nth <= len(fns) else None


def function_source(text: str, name: str, fn_name: str, nth: int, ts_dir: Path) -> Optional[str]:
    """The text of definition `nth` of `fn_name`, from its first decorator or `export` to its end, with plain line
    ends. None when the file has no such definition."""
    fn = find(text, name, fn_name, nth, ts_dir)
    return None if fn is None else text[fn["at"]:fn["to"]].replace("\r\n", "\n") + "\n"


def mutant_files(text: str, name: str, fn_name: str, limit: int, seed: int, nth: int,
                 ts_dir: Path) -> Tuple[List[Dict[str, Any]], int]:
    """The mutants of a function: (mutants, number of sites), as `mutation.mutant_files` gives them. The sites come
    from the syntax tree, so each mutant parses: `<` of a type is no site. The sites are in the body of the function,
    not in the other arguments of a call that wraps it (`useCallback(f, [deps])`)."""
    fn = find(text, name, fn_name, nth, ts_dir)
    if fn is None:
        raise ValueError(f"no function {fn_name}" + (f" (definition {nth})" if nth != 1 else ""))
    index = to_index(text)
    sites = [(index[s["a"]], index[s["b"]], s["old"], s["new"]) for s in
             helper({"cmd": "sites", "name": name, "text": text, "at": to_offset(text, fn["body"]),
                     "to": to_offset(text, fn["body_end"])}, ts_dir)]
    rng = random.Random(seed)
    chosen = sites if len(sites) <= limit else rng.sample(sites, limit)
    chosen.sort()
    out = []
    for a, b, old, new in chosen:
        line = text.count("\n", 0, a) + 1
        out.append({"desc": f"line {line}: {old} -> {new.strip() or '(none)'}", "source": text[:a] + new + text[b:]})
    return out, len(sites)


# ---------------------------------------------------------------- packages and node_modules

def no_runner(tree: Path, repo: Optional[Path], file: str) -> Optional[str]:
    """Why no repro can run for a function of `file` in `tree`: no vitest for it (see `runner`). None when one can."""
    try:
        if runner(tree, repo, file)[1] is not None:
            return None
    except Unavailable as e:
        return str(e)
    return (f"no vitest for {file}: add vitest to its package, or set HPFLOW_VITEST to the folder of a vitest "
            "package")


def runner(tree: Path, repo: Optional[Path], file: str) -> Tuple[Path, Optional[Path]]:
    """The folder in which the tests of `file` run, and the vitest command for them (None: no vitest).

    The folder is the package of the file, or the root of `tree` when no package.json holds the file. The command is
    the vitest of that folder or a folder above it, in `tree` or in the same folder of `repo` (see
    `link_node_modules`). When there is none (a package with another test tool, or a file in no package), it is the
    vitest of hpflow (see `own_vitest`), so a repro can run for each file that hpflow reads."""
    root = tree.resolve()
    pkg = package_dir(root, file) or root
    return pkg, package_vitest(root, repo, pkg) or own_vitest(repo or root, file)


def package_vitest(root: Path, repo: Optional[Path], pkg: Path) -> Optional[Path]:
    """The vitest of the package `pkg` of the tree `root`: `node_modules/vitest/vitest.mjs` in `pkg` or a folder
    above it, in the tree or in the same folder of `repo`."""
    found = vitest_bin(pkg, root)
    if found is not None or repo is None:
        return found
    repo = Path(repo).resolve()
    for d in [pkg, *pkg.parents]:
        candidate = repo / d.relative_to(root) / "node_modules" / "vitest" / "vitest.mjs"
        if candidate.is_file():
            # The run links the node_modules of `repo` into the tree: then `vitest_bin` finds the same file there.
            return d / "node_modules" / "vitest" / "vitest.mjs"
        if d == root:
            return None
    return None


def own_vitest(repo: Optional[Path], file: str = "") -> Optional[Path]:
    """The vitest of hpflow: HPFLOW_VITEST (the folder of a vitest package), else the vitest beside the `typescript`
    package that hpflow reads `file` with (see `find_typescript`). None when there is none."""
    env = os.environ.get("HPFLOW_VITEST")
    if env:
        candidate = Path(env) / "vitest.mjs"
        if not candidate.is_file():
            raise Unavailable(f"HPFLOW_VITEST is {env}, a folder with no vitest package")
        return candidate
    candidate = find_typescript(repo, file).parent / "vitest" / "vitest.mjs"
    return candidate if candidate.is_file() else None


def package_dir(tree: Path, file: str) -> Optional[Path]:
    """The nearest folder of `file` in `tree` with a package.json, or None."""
    root = tree.resolve()
    here = (root / file).parent
    for d in [here, *here.parents]:
        if (d / "package.json").is_file():
            return d
        if d == root:
            break
    return None


def link_node_modules(tree: Path, repo: Optional[Path], pkg: Path) -> None:
    """Give each folder from `pkg` up to the root of `tree` the `node_modules` of the same folder of `repo`: a real
    folder of links, so a cache that a tool writes (`.vite`) stays in the tree. A folder that has its own
    `node_modules` keeps it."""
    if repo is None:
        return
    root, repo = tree.resolve(), Path(repo).resolve()
    if root == repo:
        return
    for d in [pkg, *pkg.parents]:
        source = repo / d.relative_to(root) / "node_modules"
        target = d / "node_modules"
        if source.is_dir() and not target.exists() and not target.is_symlink():
            target.mkdir()
            for entry in source.iterdir():
                if entry.name not in CACHE_NAMES:
                    os.symlink(entry, target / entry.name, target_is_directory=entry.is_dir())
        if d == root:
            break


def vitest_bin(pkg: Path, root: Path) -> Optional[Path]:
    """The vitest command of the package: the nearest `node_modules/vitest/vitest.mjs` from `pkg` up."""
    for d in [pkg, *pkg.parents]:
        candidate = d / "node_modules" / "vitest" / "vitest.mjs"
        if candidate.is_file():
            return candidate
        if d == root:
            break
    return None


def user_config(pkg: Path) -> Optional[Path]:
    return next((pkg / n for n in CONFIG_NAMES if (pkg / n).is_file()), None)


def config_module(exe: Path) -> str:
    """The import specifier of `vitest/config` of the vitest package of `exe` (its `vitest.mjs`): a file URL, so a
    package with no vitest of its own can use the vitest of hpflow."""
    folder = exe.parent
    try:
        entry = json.loads((folder / "package.json").read_text(encoding="utf-8"))["exports"]["./config"]
        target = entry if isinstance(entry, str) else entry.get("import") or entry.get("default")
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        target = None
    path = folder / (target if isinstance(target, str) else "dist/config.js")
    return path.resolve().as_uri()


def write_config(pkg: Path, include: Optional[Sequence[str]], key: str, exe: Optional[Path] = None) -> Path:
    """A vitest config in `pkg` that takes the config of the package and adds `include` (paths from `pkg`) to its
    test files, so a test file outside the test folders of the package runs too. None: the config of the package as
    it is. `exe` is the vitest that runs it, when it is not the vitest of the package. The file is removed after the
    run."""
    base = user_config(pkg)
    extra = json.dumps({"test": {"include": list(include)}} if include else {})
    merge = config_module(exe) if exe is not None else "vitest/config"
    if base is None:
        body = f"export default {extra};\n"
    else:
        body = (f'import base from {json.dumps("./" + base.name)};\n'
                f'import {{ mergeConfig }} from {json.dumps(merge)};\n'
                f"const extra = {extra};\n"
                "export default typeof base === \"function\"\n"
                "  ? async (env) => mergeConfig(await base(env), extra)\n"
                "  : mergeConfig(await base, extra);\n")
    path = pkg / f"{PREFIX}{key}.vitest.config.mts"
    path.write_text(body, encoding="utf-8")
    return path


def run_vitest(pkg: Path, root: Path, args: Sequence[str], include: Optional[Sequence[str]], timeout: float,
               env: Dict[str, str], exe: Optional[Path] = None) -> Tuple[Optional[int], str, str]:
    """Run `vitest <args>` in `pkg` with the config of `write_config`: with `exe` (a `vitest.mjs`, see `runner`),
    else the vitest of the package. (exit code or None at the time limit, stdout, stderr). The exit code is NO_TESTS
    when vitest found no test file."""
    own = vitest_bin(pkg, root)
    exe = exe or own
    if exe is None:
        return 127, "", f"no vitest in the package {pkg.relative_to(root).as_posix() or '.'}: hpflow runs TypeScript tests with vitest"
    config = write_config(pkg, include, digest("cfg", *args)[:12], None if exe == own else exe)
    try:
        code, out, err = run_group([node(), str(exe), *args, "--config", config.name],
                                   pkg, timeout, env=env)
    finally:
        config.unlink(missing_ok=True)
    if code not in (0, None) and "No test files found" in out + err:
        code = NO_TESTS
    return code, out, err


def test_env(home: Optional[Path] = None, ts_dir: Optional[Path] = None) -> Dict[str, str]:
    """The environment of a vitest run. `ts_dir` (the `typescript` package that hpflow uses) goes in
    HPFLOW_TS_MODULE, so a repro of a function of `ts_helper.cjs` can load that file."""
    env = snippet_env(home) if home is not None else dict(os.environ)
    env.setdefault("NODE_ENV", "test")
    env["CI"] = "1"
    if ts_dir is not None:
        env["HPFLOW_TS_MODULE"] = str(ts_dir)
    return env


# ---------------------------------------------------------------- repros

def repro_files(file: str, key: str) -> Tuple[str, str]:
    """(the module of the repro, its test) beside `file`, as names."""
    tsx = PurePosixPath(file).suffix.lower() in (".tsx", ".jsx")
    return f"{PREFIX}repro_{key}.{'tsx' if tsx else 'ts'}", f"{PREFIX}repro_{key}.test.ts"


# In plain Node, `electron` is only the path of the Electron program, so a file of an Electron app stops at its first
# use of `app`. The repro gets this stand-in for it: each property, call and `new` gives another stand-in, a property
# keeps the value that the repro sets, and `app.whenReady()` never ends. A project that brings its own stand-in (an
# alias of its vitest config) keeps it.
ELECTRON = '''
const ELECTRON_NAMES = ["app", "autoUpdater", "BaseWindow", "BrowserView", "BrowserWindow", "clipboard", "contentTracing", "contextBridge",
  "crashReporter", "desktopCapturer", "dialog", "globalShortcut", "inAppPurchase", "ipcMain", "ipcRenderer", "Menu", "MenuItem",
  "MessageChannelMain", "MessagePortMain", "nativeImage", "nativeTheme", "net", "netLog", "Notification", "powerMonitor",
  "powerSaveBlocker", "protocol", "pushNotifications", "safeStorage", "screen", "session", "ShareMenu", "shell",
  "systemPreferences", "TouchBar", "Tray", "utilityProcess", "View", "webContents", "WebContentsView", "webFrame", "webUtils"];

function standIn(known: Record<PropertyKey, any> = {}): any {
  const kept = new Map<PropertyKey, any>(Object.entries(known));
  return new Proxy(function () {}, {
    get(_t, key) {
      if (key === "then") return undefined; // No promise: `await` gives the stand-in itself.
      if (key === Symbol.toPrimitive) return () => "";
      if (key === Symbol.iterator) return function* () {};
      if (!kept.has(key)) kept.set(key, standIn());
      return kept.get(key);
    },
    set(_t, key, value) { kept.set(key, value); return true; },
    apply: () => standIn(),
    construct: () => standIn(),
  });
}

async function standInForElectron() {
  const name = "electron";
  const real: any = await import(/* @vite-ignore */ name).catch(() => null);
  if (typeof real?.default !== "string") return;
  const electron: Record<string, any> = Object.fromEntries(ELECTRON_NAMES.map((n) => [n, standIn()]));
  electron.app = standIn({
    isPackaged: false, name: "app", whenReady: () => new Promise(() => {}), isReady: () => false,
    requestSingleInstanceLock: () => true, getVersion: () => "0.0.0", getName: () => "app",
    getPath: () => tmpdir(), getAppPath: () => process.cwd(), getLocale: () => "en-US",
  });
  electron.default = electron;
  const load = (Module as any)._load;
  (Module as any)._load = function (request: string, ...rest: any[]) {
    return request === name || request === "electron/main" || request === "electron/renderer" ? electron : load.call(this, request, ...rest);
  };
  vi.doMock("electron", () => electron);
}
'''


def wrapper(module: str, imports: List[Dict[str, Any]]) -> str:
    """The test that calls `run()` of the repro and writes the result to HPF_RESULT_FILE, as JSON, in the form of
    `common.run_snippet`. A throw of `run()` is `{"ok": false, "error": <class>, "message": ...}`. Before the run it
    checks each named import of the repro (`imports`): a transform gives `undefined` for a name that the module does
    not export, as after a rename, so that is a failed import (`not_imported`), not a result. An error while the repro
    loads is `before_run`."""
    stem = module.rsplit(".", 1)[0]
    return f'''import {{ test, vi }} from "vitest";
import {{ writeFileSync }} from "node:fs";
import {{ tmpdir }} from "node:os";
import Module from "node:module";
{ELECTRON}
const IMPORTS: {{ spec: string; names: string[] }}[] = {json.dumps(imports)};

function text(e: any): string {{
  return String(e && e.message !== undefined ? e.message : e).slice(0, 300);
}}

// A value that JSON loses: it gives "null" for NaN and Infinity and "0" for -0, and it cannot write a bigint.
function keep(v: any): any {{
  if (typeof v === "number" && (!Number.isFinite(v) || Object.is(v, -0))) return Object.is(v, -0) ? "-0" : String(v);
  if (typeof v === "bigint") return String(v) + "n";
  return v;
}}

// The text of a result. Each number that JSON loses keeps its text, also inside an array or an object.
function show(r: any): string {{
  if (typeof r === "string") return r;
  if (typeof r === "number" || typeof r === "bigint") return String(keep(r));
  try {{
    const j = JSON.stringify(r, (_k, v) => keep(v));
    if (j !== undefined) return j;
  }} catch (e) {{
    // A cycle or a bigint inside: the plain text form.
  }}
  return String(r);
}}

function kind(e: any): string {{
  return (e && e.constructor && e.constructor.name) || "Error";
}}

test("hpflow repro", async () => {{
  await standInForElectron();
  let out: Record<string, unknown> | null = null;
  for (const {{ spec, names }} of IMPORTS) {{
    let mod: any;
    try {{
      mod = await import(spec);
    }} catch (e: any) {{
      out = {{ ok: false, error: kind(e), message: text(e), before_run: true, not_imported: spec }};
      break;
    }}
    const gone = names.find((n) => !(n in mod));
    if (gone !== undefined) {{
      out = {{ ok: false, error: "ImportError", message: `${{spec}} exports no ${{gone}}`, before_run: true, not_imported: `${{spec}}:${{gone}}` }};
      break;
    }}
  }}
  if (out === null) {{
    let m: any;
    try {{
      m = await import({json.dumps("./" + stem)});
    }} catch (e: any) {{
      out = {{ ok: false, error: kind(e), message: text(e), before_run: true, not_imported: "the repro" }};
    }}
    if (out === null && typeof (m && m.run) !== "function") {{
      out = {{ ok: false, error: "no run", message: "the repro file exports no run() function", before_run: true }};
    }}
    if (out === null) {{
      try {{
        const r = await m.run();
        out = {{ ok: true, result: show(r) }};
      }} catch (e: any) {{
        out = {{ ok: false, error: kind(e), message: text(e) }};
      }}
    }}
  }}
  writeFileSync(process.env.HPF_RESULT_FILE as string, JSON.stringify(out));
}});
'''


def export_line(text: str, name: str, ts_dir: Path) -> str:
    """The line that exports each top-level name of the file that the file does not export, as `__hpflow_<name>`."""
    names = helper({"cmd": "exports", "name": name, "text": text}, ts_dir)
    if not names:
        return ""
    return "\nexport { " + ", ".join(f"{n} as {PREFIX}{n}" for n in names) + " };\n"


def run_repro(tree: Path, snippet: Path, file: Optional[str], home: Path, timeout: float = 60,
              repo: Optional[Path] = None) -> Dict[str, Any]:
    """Run `run()` of the TypeScript repro `snippet` beside the file of its function, with the vitest of its
    package. The result has the form of `common.run_snippet`.

    hpflow copies the repro beside `file` (so `./<name>` imports the file), adds a line at the end of `file` that
    exports its other top-level names as `__hpflow_<name>`, runs one test, and puts the files back. A repro that does
    not load is `before_run`, as a Python repro that does not import."""
    if not file:
        return {"ok": False, "error": "no run", "message": "a TypeScript repro needs the file of its function", "before_run": True}
    root = tree.resolve()
    source_file = root / file
    try:
        original = source_file.read_bytes()
        text = original.decode("utf-8")
        ts_dir = find_typescript(repo or root, file)
        pkg, exe = runner(root, repo, file)
        line = export_line(text, file, ts_dir)
        imports = helper({"cmd": "imports", "name": snippet.name, "text": snippet.read_text(encoding="utf-8")}, ts_dir)
    except (OSError, UnicodeDecodeError, Unavailable) as e:
        return {"ok": False, "error": "no run", "message": f"{file}: {e}", "before_run": True, "not_bound": True}
    if exe is None:
        return {"ok": False, "error": "no run", "message": no_runner(root, repo, file), "before_run": True}
    link_node_modules(root, repo, pkg)
    key = digest("repro", str(snippet.resolve()))[:12]
    module, test = repro_files(file, key)
    folder = source_file.parent
    home.mkdir(parents=True, exist_ok=True)
    try:
        shutil.copy(snippet, folder / module)
        (folder / test).write_text(wrapper(module, imports), encoding="utf-8")
        if line:
            source_file.write_bytes(original + line.encode("utf-8"))
        with tempfile.TemporaryDirectory(prefix="hpflow-ts-") as tmp:
            result_file = Path(tmp) / "result.json"
            env = test_env(home, ts_dir)
            env["HPF_RESULT_FILE"] = str(result_file)
            rel = (folder / test).relative_to(pkg).as_posix()
            code, out, err = run_vitest(pkg, root, ["run", rel], [rel], timeout + START_TIMEOUT, env, exe)
            if code is None and not result_file.exists():
                return {"ok": False, "error": "time limit", "message": f"run() did not return in {timeout} seconds"}
            if not result_file.exists():
                # The repro or the file did not load (a syntax or import error), or vitest did not start.
                return {"ok": False, "error": "no build", "message": (err or out)[-1500:], "before_run": True}
            try:
                result = clean_text(json.loads(result_file.read_text(encoding="utf-8")))
            except (OSError, ValueError) as e:
                return {"ok": False, "error": "no output", "message": f"{type(e).__name__}: {e}"}
        if not isinstance(result, dict) or not isinstance(result.get("ok"), bool):
            return {"ok": False, "error": "no output", "message": "the repro wrote no result"}
        return result
    finally:
        source_file.write_bytes(original)
        for name in (module, test):
            (folder / name).unlink(missing_ok=True)


# ---------------------------------------------------------------- regression tests of a fix

def test_file_for(file: str) -> str:
    """The regression test file of a fix of `file`: `<name>.hpfix.test.ts` (`.tsx` for a JSX file) beside the file,
    with the full file name, so `util.ts` and `util.js` in one folder get two test files. hpflow runs it with its own
    include, so the test folders of the package do not matter."""
    p = PurePosixPath(file)
    ext = "tsx" if p.suffix.lower() in (".tsx", ".jsx") else "ts"
    return str(p.with_name(f"{p.name}.hpfix.test.{ext}"))


def test(tree: Path, repo: Optional[Path], file: str, tests: Sequence[str], related: bool, timeout: float,
         whole: bool = False) -> int:
    """Run the tests `tests` (paths from the tree root) with the vitest of the package of `file`. With `related`,
    the tests of the package that import the files `tests` (`vitest related`), with the config of the package as
    it is. With `whole`, each test of the package. The exit code: 0, NO_TESTS, or a failure."""
    root = tree.resolve()
    try:
        ts_dir = find_typescript(repo or root, file)
        pkg, exe = runner(root, repo, file)
    except Unavailable as e:
        print(f"hpflow: {e}", file=sys.stderr)
        return 2
    if exe is None:
        print(f"hpflow: {no_runner(root, repo, file)}", file=sys.stderr)
        return 2
    outside = [t for t in tests if pkg not in (root / t).resolve().parents]
    if outside:
        print(f"hpflow: {', '.join(outside)} is not in the package of {file}", file=sys.stderr)
        return 2
    link_node_modules(root, repo, pkg)
    rel = [(root / t).relative_to(pkg).as_posix() for t in tests]
    args = ["run"] if whole else ["related", "--run", *rel] if related else ["run", *rel]
    code, out, err = run_vitest(pkg, root, args, None if related or whole else rel, timeout, test_env(None, ts_dir),
                                exe)
    sys.stdout.write(out[-20000:])
    sys.stderr.write(err[-20000:])
    if code is None:
        print(f"hpflow: the tests did not end in {timeout} seconds", file=sys.stderr)
        return 124
    return code


def ledger_command(file: str, test_file: str) -> str:
    """The ledger command of a fix of `file`: the test command of the fix check, with the include of hpflow, so the
    regression test file runs also when the vitest config of the package does not include it. `hpf ledger run`
    puts its own Python in place of `{hpflow_python}` and runs it in the repository."""
    from .common import shell_quote
    return " ".join(["{hpflow_python}", "-m", "hpflow.ts", "test", "--repo", ".", shell_quote(file),
                     shell_quote(test_file)])


def main(argv: Optional[List[str]] = None) -> int:
    """`python -m hpflow.ts test [--repo R] [--related] [--timeout S] FILE [TESTS...]`: the test command of a fix
    check, run in the current folder (the tree)."""
    ap = argparse.ArgumentParser(prog="hpflow.ts")
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("test")
    t.add_argument("--repo")
    t.add_argument("--related", action="store_true")
    t.add_argument("--all", action="store_true", help="run each test of the package of FILE")
    t.add_argument("--timeout", type=float, default=1500)
    t.add_argument("file")
    t.add_argument("tests", nargs="*")
    a = ap.parse_args(argv)
    # The vitest output has characters such as U+2713. A Windows console code page cannot write them, and a ledger
    # row runs this command with no `-X utf8`.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    tests = a.tests or ([] if not a.related else [a.file])
    return test(Path.cwd(), Path(a.repo) if a.repo else None, a.file, tests, a.related, a.timeout + START_TIMEOUT,
                whole=a.all)


if __name__ == "__main__":
    sys.exit(main())
