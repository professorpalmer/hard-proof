# hpflow: a proof gate and an audit ladder for Python code

This package has two commands.

- `hpf` is the audit ladder. It takes the Python functions that changed in a
  git range up a ladder of evidence: a review finding with a runnable repro,
  a script run of the repro, two verifier agents, a fix with a test, and a
  gate before the release. See the section "hpflow" below.
- `hp` is the proof gate. It is one proof gate for one Python function, with
  Lean 4. The first sections of this file are about `hp`.

The two come from the study "Proved is not finished"
(https://puppetmaster.gg/labs/hard-proof/). The study has the data, the costs
and the limits. Source: https://github.com/professorpalmer/hard-proof

`hp` replaces the hand-written gate scripts of the study
(`study/exp12/base/gate12.py` and the scripts before it) with one command set and
one domain contract. A new Python function gets a proof gate with no new gate
code.

The tool uses Lean 4.36.0 with no Mathlib. `lake comparator` does the
statement match, the axiom audit and the kernel replay. The tool is Python 3.9+
with the standard library only. It makes no model call.

## Install

```sh
pip install hpflow
```

This gives three commands: `hp` (the proof gate), and `hpf` and `hpflow` (the
audit ladder). The package has no Python dependency. From a checkout of the
repository, `./hp` and `./hpf` in the folder `tool` do the same with no
install.

The name of the package is `hpflow`. The name `hardproof` on PyPI is a
different project, and it is not related to these tools.

| Command | Needs |
| --- | --- |
| `hp` | Lean 4.36.0 through `elan`. No model call. |
| `hpf audit`, `hpf fix` | One agent command line with a login: Claude Code (the default), the Codex CLI, or any other agent tool through `--adapter command`. No orchestrator. These steps make model calls. |
| `hpf gate`, `hpf waive`, `hpf status` | git and Python only. No model call. |

## What the gate shows

A domain has a Lean mirror `ref` of the Python function and a set of laws
written from the documentation. The gate accepts certificates that untrusted
agents write:

- The link test shows that `ref` and the real function give the same output on
  many random legal inputs, and that the test kills mutants of the function.
- A `ref` certificate proves that `ref` passes each law.
- A `conflict` certificate proves that `ref` breaks one law on a legal input.
  The law or the code is wrong. A human decides.
- A `gap` certificate gives two designs that pass each law and differ on a
  legal input. The laws do not decide that input. A human decides.
- A `complete` certificate proves that two designs that pass each law agree on
  each legal input. Then the laws pin the behavior down.

## The domain contract

A domain is one folder for one function under test. The function has the type
`Impl := Input → Output` in Lean. A stateful system is out of scope; put the
state into `Input`.

Author files (an agent or a human writes them; then `pin` records them):

| File | Content |
| --- | --- |
| `hardproof.json` | `{"name": "...", "namespace": "HP", "python": {"module": "pkg.mod", "function": "name"}, "banned_in_laws": ["ref", ...]}` |
| `Types.lean` | namespace `HP`: `Input`, `Output` (each with `DecidableEq`), `abbrev Impl := Input → Output`, `def legal : Input → Bool`, `def Legal (x : Input) : Prop := legal x = true`, and the words that a law can use. No `ref` here. |
| `Ref.lean` | imports `Types`. `def HP.ref : HP.Impl`, the mirror of the Python code, and its helper functions. |
| `Codec.lean` | imports `Types`. `HP.decodeInput : String → Option Input`, `HP.encodeInput`, `HP.encodeOutput`, `HP.showInput`, `HP.showOutput`. One line of text for each value. |
| `link_adapter.py` | `gen(rng)`, `encode(case)`, `decode(line)`, `call(func, case)`, `encode_result(result)`, `is_legal(case)`. |
| `DESCRIPTION.md` | The sentences of the documentation, each an exact quote with its source file. Then a map from the model words to the documentation words. |
| `Laws.lean` | imports `Types` only. One `def <Name> (f : Impl) : Prop` for each law, `def Passes (f : Impl) : Prop` (the conjunction of all laws), and `theorem some_design_fails : ∃ f : Impl, ¬ Passes f`. |

Solution files (an untrusted agent writes them; the comparator checks them):

| File | Challenge statement |
| --- | --- |
| `RefPassesSolution.lean` | `theorem HPRef.ref_passes : Passes ref` |
| `ConflictSolution.lean` | first line `-- hardproof-law: <Law>`; `def HPConflict.input : Input`, `theorem HPConflict.input_legal : Legal input`, `theorem HPConflict.ref_breaks : ¬ <Law> ref` |
| `GapSolution.lean` | `def HPGap.designA`, `def HPGap.designB : Impl`, `def HPGap.input : Input`, `theorem HPGap.a_passes : Passes designA`, `theorem HPGap.b_passes : Passes designB`, `theorem HPGap.input_legal : Legal input`, `theorem HPGap.differ : designA input ≠ designB input` |
| `CompleteSolution.lean` | `theorem HPComplete.laws_complete : ∀ f g : Impl, Passes f → Passes g → ∀ x : Input, Legal x → f x = g x` |

Tool-owned files are in `hp/`: `lakefile.toml`, `lean-toolchain`,
`lake-manifest.json`, the challenge modules, the comparator configs,
`Runner.lean`, `QuestionGap.lean` and `QuestionConflict.lean`. The tool writes
them again before each check, so an edit to one of them has no effect. The
lakefile has one `lean_lib` for each solution, so a broken solution of one kind
does not stop the check of another kind.

## Quick start (on `examples/clamp`)

`examples/clamp` is a pure function `clamp(x, lo, hi)` in
`examples/clamp/pycode/clampmod.py`. It needs no outside repository. The examples are in the
repository, not in the installed package.

1. Copy the example to a new folder and go to it:

   ```sh
   cp -R examples/clamp /tmp/clamp-demo
   cd /tmp/clamp-demo
   ```

2. Set `HP` to the command: `HP=hp` after an install, or the full path of
   the launcher `hp` in the folder `tool` of a checkout.
3. Check the model (types, mirror, codec, runner and the codec round trip):

   ```sh
   $HP check model
   ```

4. Run the link test against the real function:

   ```sh
   $HP link --repo pycode --cases 5000
   ```

5. Check the laws and the `ref` certificate:

   ```sh
   $HP check laws ref
   ```

6. Pin the files, and check the pins:

   ```sh
   $HP pin
   $HP verify-pins
   $HP status
   ```

Each command prints one JSON report. The exit code is 0 for accept (or
`agree`), 1 for reject, and 2 for a usage error.

## Commands

All commands take `--dir PATH` (the domain folder; the default is the current
folder) and `--actor NAME` (the name in the run log). Run them as
`python3 -m hpflow.proof <command>` with `PYTHONPATH` set to this folder, or as
`./hp <command>`.

- `new DIR --name NAME --module PKG.MOD --function NAME`: make a domain folder
  with author stubs (each holds short instructions) and the tool-owned files.
- `generate`: write the tool-owned files again.
- `check model`: `Types`, `Ref`, `Codec` and `Runner` build. No `sorry`, no
  `axiom`, no `native_decide`, no `implemented_by`. The declarations have the
  types of the contract. The codec round trip holds on 200 cases from
  `link_adapter.gen`: `decode(encode(c)) == c`, and the Lean runner decodes
  each line.
- `link --repo PATH [--cases N] [--seed N] [--mutants N] [--function-file PATH]`:
  the link test. For each generated legal case, the Lean `ref` and the real
  function give the same output line. Then up to N mutants of the function
  source run on the same cases. The report gives the cases, the differences
  (must be 0), the first difference, the mutants made and killed, the kill
  rate, and each mutant that survives. The verdict is `agree` only when the
  differences are 0. The kill rate is reported, not judged. With
  `--function-file`, the function comes from that file and not from the module
  in `hardproof.json`.
- `check laws`: the text rules (imports `Types` only; no banned word of
  `hardproof.json` before `theorem some_design_fails`; no `sorry`, `axiom` or
  `native_decide`), the build, the types of `Passes` and `some_design_fails`,
  and the axiom audit (`propext`, `Quot.sound`, `Classical.choice` only). The
  report lists the law names.
- `check ref`, `check conflict`, `check gap`, `check complete`: build the
  solution, check that each required name exists, then run
  `lake comparator`. `--paranoid` runs the five extra kernels.
  `--inadvisably-no-sandbox` is added when `bwrap` is absent (macOS). For
  `conflict`, the named law must be a law of `Laws.lean`. You can name more
  than one kind; the check accepts when one kind is accepted.
- `question [gap|conflict]`: for an accepted gap, the encoded and shown input
  and the outputs of design A, design B and `ref`. For an accepted conflict,
  the law, the input and the output of `ref`.
- `pin`: write `hardproof.lock.json` with the SHA-256 of each author file and
  each generated file.
- `verify-pins [--expect FILE=SHA ...]`: reject when a pinned file differs.
  With `--expect`, check the given values (for example from a flow graph).
- `status`: what exists, and what the last check of each kind said.

Each `check` and each `link` appends one line to `hardproof_runs.jsonl` in the
domain folder: time, actor, command, verdict and seconds.

## The mutator

`link` mutates the source of the function with its own AST mutator. Each
mutant changes one place:

- negate the condition of an `if`, `while`, conditional expression or `assert`,
- swap `and` and `or`,
- change a comparison operator,
- change an integer constant by one,
- replace a `return` value by `None`,
- delete one statement,
- swap two positional arguments, or the values of two keyword arguments, of one call.

A mutant is killed when one case gives a different line, or when it raises or
runs for more than 30 seconds. The report also says if the unchanged source,
compiled the same way, agrees (`identity_copy_agrees`).

## Examples

- `examples/clamp`: `clamp(x, lo, hi)` over integers, with four laws and a
  `ref` certificate.
- `examples/sync`: `puppetmaster models sync` from experiment 12. `Input` holds
  the `--enable` flag, the locked adapters, the starter list and the registry.
  `Legal` is the corrected rule: the starter ids are pairwise distinct. The
  seven laws have no law for the order of the new rows, so `GapSolution.lean`
  shows a gap. `variants/order` adds an order law and a completeness proof.
  `variants/false_law` adds a false law and a conflict certificate. The link
  test needs a Puppetmaster clone:

  ```sh
  ./hp --dir examples/sync link --repo ~/Projects/hp-work/Puppetmaster
  ```

## Tests

```sh
python3 -m unittest discover tests
```

The tests make no model call. The Puppetmaster link test is skipped with a
message when the clone at `~/Projects/hp-work/Puppetmaster` is absent.

## hpflow

`hpflow` is the second package of this folder. It runs agent workers with the
agent command line that you have (Claude Code, Codex, or any other agent
tool) and takes a set of Python, Rust, TypeScript, JavaScript or Blood functions up an evidence ladder. It needs no
orchestrator. The proof gate `hp` makes no model call. `hpflow` does.

| Grade | Evidence | Who gives it |
| --- | --- | --- |
| 0 | A finding with a runnable repro | a reviewer agent |
| 1 | The repro runs on the source under audit and gives the result that the finding states | a script |
| 2 | Two verifier agents on different models each say `real`, and name a caller that reaches it | two agents |
| 3 | A fix with a regression test, a script check and an independent judge | agents and a script |

### Quick start

```sh
./hpf audit --repo . --ref HEAD --changed main..HEAD --out /tmp/audit
./hpf fix --out /tmp/audit
./hpf status --out /tmp/audit
```

Then read `/tmp/audit/REPORT.md` and the worktrees in `/tmp/audit/fix/`.

### Rust

`hpf` reads Rust files with its own reader (`hpflow/rust.py`). A target is a
free function, a method (`Type::method`, `<Type as Trait>::method`), a provided
trait method or a function of an inline module (`m::f`). Test code is not a
target. A repro is a file `finding_<n>.rs` with `fn run() -> String`. hpflow
adds it as a test module (`use super::*;`) at the end of the file of the
function, so the repro can call private items. Then it runs
`cargo test -p <crate> --no-run` (with `--locked` when the crate has a
`Cargo.lock`), runs the one test, and puts the file back. The build of a crate can need settings of your shell (for example
the path of a prebuilt library): hpflow passes the environment of its own
process to cargo. A changed Rust file that no crate (`Cargo.toml` with
`[package]`) holds is a not-reviewed row, because no repro can build in it.

Each build of an audit uses the target folder `<out>/cargo`. The first build
of a large workspace takes minutes. Delete the folder when the audit is done.

A fix of a Rust file writes its tests in `<stem>_hpfix_test.rs` beside the file
and adds a `#[path]` module at the end of the file. The fix check builds the
crate and runs those tests, the tests of each crate that the fix changed, the
red run on the old code, and up to 8 mutants of each fixed function. A mutant
that does not build is invalid.

### TypeScript and JavaScript

`hpf` reads `.ts`, `.tsx`, `.js`, `.jsx` and the module forms (`.mts`,
`.cts`, `.mjs`, `.cjs`) with the TypeScript compiler (`hpflow/ts_helper.cjs`,
run with `node`). It uses the `typescript` package of the repository, so
install the packages first (`npm ci`), or set `HPFLOW_TYPESCRIPT` to the
folder of a `typescript` package. A target is a function, a method
(`Cls.method`, getters and setters by `nth`), a function in a `const`
(`const f = () => ...`, also inside a wrapper call such as `memo(...)`, so a
React component is a target), a method of an object literal (`obj.m`), a
function of a namespace (`ns.f`) or a default export (`default`). A function
in a function is a part of the outer function. A `.d.ts` file holds no code.
When `node` or `typescript` is not there, a changed file is a not-reviewed
row, and the gate fails on it.

A repro is a file `finding_<n>.ts` that exports `run()` (it can be `async`).
hpflow copies it into the folder of the file of the function and runs it with
the vitest of the package of that file, with the vitest config of the package
(path aliases, JSX, the test environment). A package with no vitest (a jest
package) and a file that no `package.json` holds (a script, a `.cjs` helper of
a Python project) use the vitest of hpflow: `HPFLOW_VITEST` (the folder of a
vitest package), else the vitest beside the `typescript` package that hpflow
uses. A file in no package runs from the root of the tree. When there is no
vitest at all, a changed file is a not-reviewed row, because no repro can run
for it. The repro imports the file as
`./<name>`. A top-level name that the file does not export is there as
`__hpflow_<name>`: hpflow adds one export line at the end of the file for the
run, and puts the file back. hpflow checks each named import of the repro
before the run. A name that the module does not export (as after a rename) is
a failed import, not a result.

The snapshot of an audit has no `node_modules`. Each tree of an audit (the
slot, a fix worktree, a copy of the fix check) gets a `node_modules` folder of
links to the `node_modules` of the same folder of the repository, without the
cache folders (`.vite`, `.vitest`), so a cache stays in the tree. `init` adds
the build files of each package (`package.json`, the lock file, `tsconfig*`,
the vitest and vite config) to the snapshot, also when `--paths` names only a
`src` folder.

A fix writes its tests in `<name>.hpfix.test.ts` (`.tsx` for a JSX file),
for example `util.ts.hpfix.test.ts`,
beside the file. hpflow runs that file with its own include, so the test
folders of the package config do not matter. The fix check runs the red run
on the old code, the tests of the package that import a changed file
(`vitest related`; each test of the package when the fix deleted or renamed a
file), and up to 12 mutants of each fixed function. The mutants come from the
syntax tree, so the `<` of a type is not a site, and a mutant that does not
parse is left out. A ledger row has the command
`{hpflow_python} -m hpflow.ts test --repo . <file> <test file>`: the test run of
the fix check, with the include of hpflow. `hpf ledger run` puts its own Python
in place of `{hpflow_python}`.

hpflow runs tests with vitest only. A package with no vitest gives a repro
result `no build`, so its findings do not get grade 1.

### Blood

`hpf` reads `.blood` files with the Blood compiler (`blood` on `PATH`), so the
names and the lines are those of the compiler (`blood lsp`), not of a parser
of hpflow. A target is a function by its declared name: `clamp`,
`Box.area` (a method), `a.b.total` (a name with dots). Two functions with one
name in two namespaces of a file differ by `nth`. The compiler does not list
the functions in a block (`impl`, `layer`, `trait`, `service`), so the whole
block is one target. A closure is a part of its function. A `test` block and
the files `tests.blood`, `*_tests.blood` and `*_spec.blood` are test code.

The compiler gives definitions only when the whole package loads. So hpflow
reads a file in a temporary copy of the package, as it is at the commit. These
cases are a not-reviewed row with the reason: no `blood` on `PATH`, a file
that no `package.blood` holds, a file with a syntax or type error, a package
that does not load, and a pinned compiler version (`toolchain`) that is not
installed. hpflow does not download a compiler. When only the package before
the change does not load, each function of a changed file is a target.

A repro is a file `finding_<n>.blood` with `fn hpf_run() -> str` (it can have
`needs`). hpflow puts it in a test file of its own beside the file, in the
same namespace, so the repro can call private functions. A `namespace` line in
the repro selects another namespace. Then it runs that one test with
`blood test --engine native` and removes the file. Blood cannot catch a trap,
so a trap is a result: `trap: bounds_check`.

A finding that names a cause (a setting, a file, a state) needs a control: the
repro also makes the same call without the cause, and that call must succeed.
In the first audit of a real Blood program, a repro failed because its folder
was not a git repository, and two verifiers took that for the effect of a git
setting.

A worker can run a repro itself: `python3 run_repro.py FILE finding_1.blood` in
its folder prints the result, or the errors of the compiler.

A native build needs each C file that a `package.blood` names. When git
ignores such a file (for example a source that a script downloads), hpflow
takes it from the work tree of the repository, or from its main worktree. When
it is not there, the file is a not-reviewed row that names the C file: get it
first, then run `targets` again.

A fix writes its tests in `<stem>_hpfix_tests.blood` beside the file. The fix
check runs those tests, the tests that reach the changed files, the red run on
the old code, and up to 8 mutants of each fixed function. The build of a
package can take 30 minutes. `HPFLOW_BLOOD_TIMEOUT` (seconds) changes that.

### What it needs

Python 3.9 or later, git, and one agent command line with a login. `hpflow`
starts that command itself in the folder of each worker.

- Claude Code (the default adapter, `npm install -g @anthropic-ai/claude-code`).
  A sign-in on the machine works. For a job with no browser, set
  `ANTHROPIC_API_KEY` (named in `claude --help`), or `CLAUDE_CODE_OAUTH_TOKEN`
  with a token from `claude setup-token` on a machine with a Claude
  subscription (the messages of the `claude` 2.1.316 binary name the two
  together).
- Codex (`--adapter codex`, `npm install -g @openai/codex`). A sign-in on the
  machine works. For a job with no browser, log in once:
  `printenv OPENAI_API_KEY | codex login --with-api-key`, or
  `printenv CODEX_ACCESS_TOKEN | codex login --with-access-token` (both from
  `codex login --help`, codex-cli 0.160.0).
- Any other agent tool (`--adapter command --agent-cmd "..."`, see below).

The Python of the project runs each repro and each test command, not the
Python of `hpflow`. It is also `python3` and `python` in the shell of each
worker, so a reviewer or a verifier that runs a claim again can import the
dependencies of the project. So `hpflow` can be a tool install (`uv tool
install hpflow` or `pipx install hpflow`). `init` finds the Python of the
project in this order:

1. `--python PATH`. A bare name is found on `PATH`.
2. The venv `.venv` of the repository: `.venv/bin/python`, or
   `.venv\Scripts\python.exe` on Windows.
3. The Python that runs `hpflow`.

`init` stores the absolute path in `audit.json` (key `python`) and checks that
it runs Python 3. A later command that runs repros or workers (`review`,
`import`, `verify`, `fix`, `gate --ref`) stops with a usage error when that
Python is gone. There is no fallback to the Python of `hpflow`, because that
Python often cannot import a dependency of the project, and a repro that
cannot import its code counts as no answer. To repair an audit folder, run
`init` again with the same options and `--python`.

For the shell of a worker, `hpflow` writes the folder `bin` in the audit
folder. It holds two small scripts, `python3` and `python`, that start the
Python of the project. This folder is first on the `PATH` of each worker. So
the briefs and the allow lists keep the name `python3`. A repro runs with the
system folders (`/usr/bin`, `/bin`, or `System32` on Windows) first on its
`PATH`, then the `PATH` of `hpflow`, so a repro finds the tools that `hpflow` finds. When the Python of
the project is the Python of `hpflow`, there is no such folder, and a worker
gets the `python3` of the machine. On Windows the scripts are `python3.cmd`
and `python.cmd`. We tested their text, but we did not run a worker on
Windows with them.

A CI job:

```sh
pip install hpflow
hpf audit --repo . --ref HEAD --changed "origin/main..HEAD" --out audit
hpf gate --out audit --ref HEAD
```

A bug that `REPORT.md` confirms makes `hpf gate` exit 1, so the job fails
until the bug is fixed or waived.

### Use another agent tool

With an adapter other than `claude-code`, give each model option: the
defaults are Claude Code models.

With Codex:

```sh
hpf audit --repo . --ref HEAD --changed v1.2.3..HEAD --out ~/audits/next \
  --adapter codex --model gpt-6.1-sol --models gpt-6.1-sol gpt-5.6-sol
hpf fix --out ~/audits/next --model gpt-6.1-sol --judge-model gpt-5.6-sol
```

The `fix` command has no `--adapter` here: it uses the adapter of the audit
folder (see the rule below).

With any other agent tool, give its command line as a template:

```sh
hpf audit --repo . --ref HEAD --changed v1.2.3..HEAD --out ~/audits/next \
  --adapter command --agent-cmd "mytool run --model {model} --cwd {folder} --task-file {prompt_file}" \
  --model big-model --models big-model other-model
```

The contract of a tool is short. It reads the task (the file `{prompt_file}`,
and the same text on its standard input), works in its current folder (also
`{folder}`), writes the files that the task names, prints its answer, and
ends the answer with the line `VERDICT: PASS - <reason>` (or `FAIL`,
`PARTIAL`). hpflow splits the template as a shell does and puts in the
values. No shell runs it, so a value cannot add a command. There is no second
template for a repair: a repair visit starts the tool again with the full
task and the feedback (the output of the failed check), as a Puppetmaster
flow did for a worker that it could not resume. So any tool works, also one
with no sessions. The cost of a command tool is unknown (`null`).

A provider with an API key bills each call. Plan billing of Codex or Claude
Code does not.

### Same workers as hpflow 0.4

Until 0.4, a Puppetmaster flow started the workers. 0.5 starts them itself,
with the arguments and the prompt text that Puppetmaster 1.52.0 gave them.
The source is the dispatch receipts of 0.4.2 audits (2026-11-19), and a test
compares the command line of a reviewer with such a receipt.

| What Puppetmaster gave a worker | 0.5 |
| --- | --- |
| Claude Code: `--print --output-format stream-json --verbose --session-id <id>`, the model, `--permission-mode acceptEdits` (a judge: `dontAsk` with `Edit`, `Write`, `NotebookEdit` disallowed), `--allowedTools`, `--disallowedTools`, the lean arguments of hpflow | kept |
| Claude Code: `--effort medium` | kept, as the option `--effort` (default `medium`) |
| Claude Code: `--settings ~/.claude/settings.json` (lean profile of 1.52.0, only when the file is a JSON object) | kept |
| Claude Code: a repair with `--resume <id> --fork-session --session-id <new id>` | kept |
| Codex: `codex exec --json -c approval_policy="never" --sandbox workspace-write --skip-git-repo-check -C <folder> -m <model>`, the no-network arguments, `-c model_reasoning_effort=medium`, and `--disable memories --disable multi_agent` (also on a resumed session) | kept |
| Codex: a repair with `codex exec resume <thread>` and `-c sandbox_mode=...` | kept |
| Codex: a lean `CODEX_HOME` (the config of the user without MCP servers, plugins, hooks and memories; the global `AGENTS.md`; a copy of `auth.json` that goes back after a refresh; the builtin skills) | kept: `~/.hpflow/codex-worker-home` (`HPFLOW_CODEX_HOME` moves it). With the home of the user, the first request was 21,974 input tokens; with the lean home, 14,490 (codex-cli 0.160.0, one start each). `--user-settings` gives the home of the user |
| The prompt: the orientation line, the build contract with the `finish: criteria` text, the write scope, the task, the gate preview (the check command), the verdict line | kept, word for word, except one word: "Puppetmaster persists that report as a durable artifact" is now "hpflow stores that report with the run" |
| The prompt of a judge: the review contract and the judge verdict line | kept |
| A repair prompt: "Revision N of your task ..." with the output of the failed check | kept |
| CodeGraph context and memory in the prompt (`enrich_prompt_with_codegraph`, `prompt_with_memory`) | dropped: the run folders have no CodeGraph index and no memory, and the receipts show no such text |
| Environment `PUPPETMASTER_WORKER=1` and the job ids | dropped: no Puppetmaster to read them |

What a Puppetmaster flow had that hpflow does not have:

- The write-scope gate. Puppetmaster failed a worker that wrote outside the
  `files` of its node (`puppetmaster/gates.py`, `_gate_write_scope`). hpflow
  names the files in the prompt. What covers it: a reviewer and a verifier
  work on a copy (`runs/<id>/project/`), and the repro runs on a copy of the
  snapshot in the slot `src/`, so a stray write cannot change a grade. For a fix, the script check
  rejects a change outside the audit paths and the tests (`hpflow/fixcheck.py`),
  and the worker gets one visit to put it right.
- Durable resume of a flow. Puppetmaster saved a run after each step, and
  `flow resume` continued a run whose walker died (`docs/FLOWS.md`;
  `puppetmaster/flow.py`, `save_run`). What covers it: the record of each
  finished worker run. A later call does not repeat a stored run; a run that
  stopped in the middle runs again from its start.
- Retry of a transport failure (`flow.py`, `_execute_with_retries`). What
  covers it: a run with a launch error runs again on the next call; a failed
  run runs again with `--redo`.
- File claims between workers that write at one time (`docs/ADAPTERS.md`,
  "Universal runtime contracts"). What covers it: each worker has its own run
  folder or its own git worktree, so two workers never write the same files.
- The shared Codex host (one `codex app-server` for all Codex workers,
  `docs/FLOWS.md`, opt-in). Nothing covers it: each Codex worker starts its
  own `codex exec`. hpflow never turned the host on.
- The other adapters of Puppetmaster (`agentic`, `hermes`, `antigravity`,
  `fx`, `docs/ADAPTERS.md`). What covers it: `--adapter command` with the
  command line of that tool.
- The model registry check, routing, job receipts and the dashboard. Nothing
  covers it: the model goes to the command line of the tool as it is, and the
  tool reports a bad name. The logs of each run (prompt, command line,
  output) are in `direct/<run>/` of the audit folder.

### Use it as a gate before a release or a merge

The audit looks only at the functions that changed in a git range, so its cost
follows the size of the change. The gate is the last step. It makes no model
call, and its exit code is 0 for a pass and 1 for a fail.

```sh
hpf audit --repo . --ref HEAD --changed v1.2.3..HEAD --out ~/audits/next
hpf fix   --out ~/audits/next      # only when REPORT.md has confirmed bugs
# Review each worktree in ~/audits/next/fix/, then commit and merge the fixes yourself.
hpf gate  --out ~/audits/next --ref HEAD
```

`gate --ref REF` runs the repro of each confirmed bug on the commit `REF`. A
bug is closed when each of its repros gives a new result there. So the gate
checks the code that you will release, not the worktree of a fix worker. With
no `--ref`, a bug is closed when it has a fix with an accepted check and a
PASS judge.

When the owner decides that a confirmed bug stays as it is, record it:

```sh
hpf waive --out ~/audits/next --bug ID --reason "why the behavior stays" --by NAME
```

The gate fails when a review or a verifier run is absent, when a finding
came after the last `verify` and has no verdict, when a confirmed bug is
open, or when a repro does not run on `REF`. A range with no changed
function passes with no worker run.

What we measured on our two products (API-equivalent cost, Claude models):
about 0.47 US dollars for each changed function for the review and the
verifiers with the defaults of today (9.44 US dollars for 20 functions, 8 confirmed
bugs). The first form of the tool cost 28.53 US dollars for the same range and
confirmed 7 bugs: each worker loaded the settings of the user, and each
function with a finding had two verifier runs. One reviewer session for each
file (`--group file`) cost 8.94 US dollars and confirmed 3 bugs, so it is not the
default. On that audit, `gate --ref` failed on the audited release with 7
open bugs and passed on the next release with 7 closed.

### Findings of another reviewer

`hpf` can take the findings of another review tool, of a person, or of an
agent workflow. A finding of another tool has no repro, so it enters the
ladder as a claim. A worker must show each claim with a repro. A claim with a
repro that runs is a finding of grade 1, and the two verifiers and the gate
then handle it like a finding of the review step.

```sh
hpf audit --repo . --ref HEAD --findings other-review.json --out ~/audits/next
hpf gate  --out ~/audits/next --ref HEAD
```

With `--changed A..B` and `--findings FILE` in one call, the audit has the
two sources. On an audit folder that is there, `hpf import --findings FILE`
adds the claims, and `hpf verify` then judges them.

The findings file is a JSON list. Each entry names one function of a Python
file in the audited paths:

```json
[
  {"file": "pkg/mod.py", "function": "Class.method", "claim": "what is wrong"},
  {"file": "pkg/mod.py", "line": 120, "claim": "what is wrong", "source": "tool name"}
]
```

- `file`: the path in the repository. A full path below the repository is
  also read.
- `function` or `line`, or the two: the qualified name of the function, or a
  line inside it. A method name with no class name is read when the file has
  one such method.
- `claim`: the text of the finding.
- `source`: the name of the tool. `--source NAME` gives it for each entry
  that has none.

An object with the key `findings` is the same list. A SARIF 2.1.0 file is
also read: each result gives its message, the file and the start line of its
first location, and the name of its tool.

An entry that the ladder cannot take is skipped, and the report gives the
reason for each one: the place is not in a function, the file is not Python,
it is a test file, it is not in the audited paths, or the name fits two
functions. A file that is not JSON in one of these forms is a usage error.

The worker gives one answer for each claim: a repro, or a reason why it
cannot show the claim (`not_shown` in the report). A claim with no answer
makes the run a failed run, and the gate then fails. `REPORT.md` and
`confirmed.json` name the source of each claim.

What we measured (Claude models, `study/v2/import_live.json`): the 12
findings of two review tools on one release range of Puppetmaster, 10 from
Claude Code review and 2 from Codex review. One entry was about a test file
and was skipped. A worker showed 7 of the 11 claims with a repro and gave a
reason for the other 4 (style, speed, or behavior by design). The two
verifiers confirmed 4 claims, which are 3 distinct bugs. They are the 3 bugs
that a blind judge confirmed among the same 12 findings in an earlier test.
The run cost 2.19 US dollars and took 3.2 minutes.

A first run with an earlier brief found 2 of those 3 bugs. The third fault
shows only in a caller of the named function, and the worker said that the
function gives no wrong result. The brief now tells the worker to show such
a claim through the caller. This is the limit of the step: a claim that the
worker does not show does not reach a verifier. Read the `not_shown` list of
the report.

### A review of the change as a whole

`hpf review` reads one changed function at a time. Some faults do not show
there: a statement of the changelog that breaks in code that the change did
not touch, or a behavior that the old code had and the new code lost. The
change review looks for these two kinds. It is an option:

```sh
hpf audit --repo . --ref HEAD --changed v1.2.3..HEAD --change-review --out ~/audits/next
```

On an audit folder that is there, `hpf change --changed A..B` adds the
findings, and `hpf verify` then judges them. `B` must be the commit of the
audit.

Each worker of the change review has three things in its folder: the source
after the change (`project/`), the source before it (`base/`) and the diff
(`change.diff`).

1. The first session writes `promises.json`: each statement that the change
   makes about the product, from the changelog, the documentation, the
   docstrings and the names of the new tests. It also looks for a
   regression: it runs one check on `base/` and on `project/`.
2. Then one session for each statement tries to break it with a run
   (`--max-promises`, default 12). The brief tells the worker to run the code
   that reads what the changed code writes, and, for a statement that a thing
   does not change, to get that thing from the product before and after the
   changed code runs.

A finding names the function where the fix belongs, so the two verifiers, the
fix step and the gate handle it like a finding of `review`. It also names
how normal use reaches the fault (`reached`), because a verifier says `real`
only when it finds that way. A repro of this step can start a command of the
product. So the script gate is stricter than for `review`:

- the repro must give the same result on two runs;
- the script also runs it on the source before the change and stores that
  result (`result_base`), and the verifier gets it;
- a finding of the first session whose repro gives the same result on the
  source before the change is not a regression, and stays at grade 0.

What we measured (Claude models, the default model and effort,
`study/v2/change_review/result.json`). The step was written after another
review tool found two faults in one release range of Puppetmaster
(v1.50.0..v1.51.1, 17 files, 20 changed functions) that three audits with
`review` did not find: a child process that stays alive after a stop of its
caller, and a changed routing result after a command that says it changes
none. So that range is not a fair test of the step. On it:

- 13 sessions (1 and 12 statements) cost 2.43 US dollars and took 3.9
  minutes. They gave 10 findings, and each repro ran.
- The two verifiers cost 2.39 US dollars and confirmed 4 findings as 4 bugs.
  A blind judge step with two models (the method of `study/v2/h2h`)
  confirmed the same 4. One is the routing fault. 3 of the 4 are not among
  the 6 bugs that two `review` passes of the range confirmed for 10.71 US
  dollars.
- The first session found the child process fault, and its repro gave
  another result on the source before the change. The verifiers did not
  confirm it: the finding named no way from normal use. The key `reached`
  came after this run. A second run of the first session (0.20 US dollars)
  named `flow.py:2302`, and the two verifiers confirmed the finding (0.40).

On a range that the briefs were not written on (v1.52.0..v1.53.0, 23 files),
with the briefs before the key `reached`: 13 sessions cost 3.46 US dollars
and took 8.6 minutes, with 6 findings. The verifiers cost 1.30 US dollars and
confirmed 2 bugs. Each of the 2 is about a flow run that an older release
left on the disk.

These are two ranges of one product, with one run each. We did not measure
the step on the 95 known bugs, so it has no detection rate, and it is off by
default.

### Commands

All commands take `--out DIR` (the audit folder), `--redo`,
`--concurrency N` (default 5: the most workers that run at one time) and
`--user-settings`. A worker is lean by default. A Claude Code worker does not
load the Claude Code rules, MCP servers and personal skills of the user. That
start text was most of the cost of a worker run on our machine (about 83,000
tokens for each session). The lean arguments are `--setting-sources ""` and
`--strict-mcp-config`, `--settings` with the settings file of the user (so
the sign-in environment and the hooks stay), and since 0.5 a tool list:
`--tools Bash,Read,Grep,Glob,Write,Edit`. The schemas of all built-in tools
were about 25,000 tokens, and a worker reads them again on each turn: the
first request went from 33,500 to 8,800 tokens. On 95 known bugs a review
session then cost 26 percent less and found the same bugs (see "Limits" for
the numbers). An audit of 20 functions cost 5.38 US dollars against 8.25
with all tools (the mean of three audits against one), with 12 findings and
6 confirmed bugs against 13 and 8. A Codex worker runs in the lean Codex home. `--user-settings`
gives each worker the full profile of the user.

`review --short-prompt` (Claude Code only) also gives the reviewer a short
system prompt and one line that tells it to read less. A review then cost
about 25 percent less again, and it found fewer bugs in our test (see
"Limits"), so it is off by default.

`init` and `audit` take `--import-root DIR` for a repository whose top-level package is not at the
repository root: `--import-root src` for a `src/` layout, or the folder of the package in a larger
repository. A repro then imports the package with that folder first on the import path.

The commands that start workers (`review`, `change`, `import`, `verify`, `fix`, `audit`) also take
`--adapter claude-code|codex|command`, `--agent-cmd TEMPLATE` and
`--effort low|medium|high|xhigh` (default `medium`; not for `command`).

Each command that `hpflow` starts (an agent, a check, a repro, a test run,
git) runs in its own process group with a timeout. At the timeout the whole
group ends. Run them as `./hpf <command>` or as `python3 -m hpflow <command>`
with `PYTHONPATH` set to this folder. Each command prints one JSON report. The
exit code is 0 on success, 1 on a failed step, and 2 on a usage error.

All state is in the audit folder, as JSON files. A command can run again: it
does not repeat a worker run that has a stored result. `--redo` makes the
runs again. A stored run with a launch error runs again. `review
--redo-function FILE:NAME` runs again only the review runs that hold that
function, and keeps the other stored runs.

- `init --repo PATH --ref REF [--paths ...] [--python PATH] [--test-cmd "..."]`:
  write `audit.json` and the snapshot `snapshot/` (the files of the paths at the
  commit of `REF`, as a checkout writes them, also a file with
  `export-ignore`), and put a copy of the snapshot in the slot `src/` (see
  "The fixed path of a repro run"). The default paths are each top-level folder with an
  `__init__.py`, and `tests`, `docs`, `README.md` and `pyproject.toml` when
  they are present. `--python` is the Python of the project: it runs each
  repro and the test command, and it is `python3` in the shell of each
  worker. The default is `.venv/bin/python` of the
  repository (`.venv\Scripts\python.exe` on Windows), else the Python that
  runs `hpflow`. A second `init` of the same commit without `--python` keeps
  the stored Python if it still runs. `init --redo` with another commit moves
  the result files of the steps to `old/<commit>/` in the audit folder, so
  `status` and `gate` do not count them for the new commit. The test command is a
  template with `{python}` and `{tests}`; the default is
  `{python} -m pytest -q -p no:cacheprovider {tests}`. In a repository with
  a Cargo workspace, the default paths also have each top-level folder with a
  crate (`src` for a crate at the root), and the snapshot has the cargo files
  at the root (`Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `.cargo`).
  These files are not targets. In a repository with a `package.blood`, the
  default paths and the snapshot have the folders and files of its packages.
- `targets (--changed A..B | --function FILE:NAME ... | --file FILE ...) [--max-lines 150] [--max N]`:
  write `targets.json`. `--changed` takes the functions and methods (from the
  `B` side) of non-test Python, Rust, TypeScript, JavaScript and Blood files
  that overlap a hunk of `git diff A..B` (see "Rust" and "Blood").
  The report lists the skipped functions with the reason: too long, test
  file, removed, or over `--max`. The functions are taken in the order of
  the file names, so `--max` keeps the first files. A function that is
  skipped for a reason other than a test file or a removed function is not
  reviewed, and `gate` fails until it is (see `gate`). A changed file in a
  programming language that hpflow does not read (Go, C and others,
  `hpflow/lang.py`) in the audit paths is one such row, with the reason
  "hpflow does not read this language" and the changed lines.
  Before it writes the file, `targets` runs one probe repro for each file
  with a target: a repro that only loads the file (Python: imports the
  module, Rust: a test module of the file in its crate, TypeScript: imports
  the file with vitest, Blood: a test in the namespace of the file). It runs as each repro of the review runs, in the
  same slot and runner. When it does not run (a package of the project that
  the Python of the audit cannot import, a crate that does not build, a Rust
  file that no `mod` line makes a module, an import that does not resolve),
  no repro of the file can run: the file is a not-reviewed row with the
  error of the probe, and its functions are not targets. With `--function`
  or `--file` that is a usage error. A Python file with no module name from
  the import root (`my-tool.py`) gets no probe.
  Data, documentation, pictures, lock files, `.d.ts` files and test files
  give no row. An option that takes
  a list (`--function`, `--file`, `--paths`, `--only`, `--models`,
  `--findings`) keeps the values of each time that it is given.
- `review [--adapter NAME] [--model sonnet] [--shell | --no-shell] [--passes 1] [--repro-timeout 60] [--group file|function] [--group-size 6] [--redo-function FILE:NAME ...]`:
  one reviewer run for the changed functions of each file (at most
  `--group-size` functions in one run), and for each pass. `--group function`
  gives one run for each function. Each finding has a repro file
  `finding_<n>.py` with `run()`. A script runs each repro on the snapshot in
  the slot `src/`, in a separate process. A finding has grade 1 when `run()` returns, and a second
  run gives the same result. Else it stays
  at grade 0 with the reason (no repro file, a repro file with no `run()`, an
  import error, a run past `--repro-timeout` (the error `time limit`), an
  exception, or two results on one source). Each repro runs with a fixed hash
  seed, so the text of a set of strings is the same on each run. The report
  lists each finding that was dropped because it names a function that is
  not in the list of the run (`dropped_findings`).
- `change --changed A..B [--adapter NAME] [--model sonnet] [--passes 1] [--max-promises 12] [--repro-timeout 60]`:
  the review of the change as a whole (see the section with that name) and
  write `change.json`. One session lists the statements of the change and
  looks for a regression. Then one session for each statement tries to break
  it, at most `--max-promises` (0: only the first session). A script runs each
  repro two times on the snapshot and one time on the source before the change,
  each time in the slot `src/`.
  A range that changes no file of the audited paths starts no worker.
- `import --findings FILE ... [--source NAME] [--adapter NAME] [--model sonnet] [--repro-timeout 60]`:
  read the findings of another reviewer (see "Findings of another reviewer")
  and write `imports.json`. One worker run for the claims about each function
  (at most 8 claims in one run). The script that grades a review finding
  grades each repro. The files of the last call are the import of the audit
  folder. A stored worker result is used again.
- `verify [--adapter NAME] [--models sonnet opus] [--group file|function] [--all-verifiers]`:
  one verifier run for each file with grade-1 findings, from `review`, from
  `change` and from `import`. The first model runs
  for each group. The other models run only for a group in which the first
  model says `real` for one claim or more, because a claim that the first
  verifier does not call `real` cannot be confirmed. `--all-verifiers` runs
  each model for each group. The default grouping is the grouping of the
  stored review. A finding has grade 2 when each verifier says `real`. Duplicates fold into one bug (the `duplicate_of` field of the
  first model). Writes `verify.json`, `confirmed.json` and `REPORT.md` (one
  table for each class: confirmed, real but not reachable, by design, mixed).
  Each repro in `confirmed.json` has the digest of its file. When a repro
  file no longer has that digest (`review --redo` wrote another file there),
  `gate --ref` keeps the bug open and `fix` refuses it: run `verify` again.
- `fix [--adapter NAME] [--base REF] [--only BUG ...] [--model opus] [--judge-model sonnet] [--rules TEXT] [--mutants 24] [--seed 1] [--mutant-timeout 60]`:
  for each source file with confirmed bugs, a git worktree `fix/<slug>` on a
  new branch `hpfix/<slug>` from `--base` (default: the audited commit), in
  the audited repository. A build worker writes the fix and the test file
  `tests/test_hpfix_<slug>.py`. When the base commit already holds that file
  (an earlier fix that was committed), the test file gets the first free name
  `test_hpfix_<slug>_2.py`, `_3` and so on. A name is not free when it is the
  test file name of another file with a confirmed bug. A script check (`python3 -m hpflow.fixcheck`)
  runs each repro (it must give a new result), the new test file and the
  related tests. The repros run with the home folder of the audit, in the
  slot `src/` of the audit folder, on a copy that holds only the audit paths of
  the worktree, as the snapshot holds them. `spec.json` stores the audit paths
  (`paths`) and the snapshot (`src`), whose parent is the audit folder. A
  `spec.json` with no `src` cannot put the worktree at the path of the audit,
  so each of its repros is a problem of the check. Related
  tests come from the tests folder of the audit (else `tests`), from a
  `tests`, `test` or `testing` folder in each package folder above the changed file, and from the
  test files that are directly in the folders above the changed file (such as
  `pkg/test_mod.py`), and from each test file in the folder of the top package
  (such as `pkg/sub/tests`), when they name or import the changed module. The search
  runs for the file of the bug and for each other source file that the worker
  changed, deleted or renamed. A name match does not count the `test_` prefix
  or the `_test` suffix of the test file. Each folder
  that holds related test files, a subfolder also, runs in its own commands. Exit code 5 (no test ran) from a related
  test command is not a failure. A related test file of more than 400 KB is not run, and the
  report names it: such a file can run for a long time, and the CI of the
  repository runs it. A judge reviews the diff with a rubric. A failed check or a
  FAIL or PARTIAL review goes back to the builder. `hpflow` never commits,
  pushes or merges. If the branch of a worktree has commits that are not in
  the base, `fix` does not delete the branch: the report gives an error for
  that worktree. The report lists each worktree, its diff stat, its new
  files, the check verdict and the judge verdict. Since 0.9 the check also
  runs the new test file on the code before the fix and on mutants of each
  fixed function, and an accepted fix adds rows to the regression ledger
  (see "Regression ledger and mutation check"). The report gives the numbers
  of the mutation check (`test_strength`) and the new ledger rows.
- `audit ...`: `init`, `targets`, `review` and `verify` in one call, with the
  options of each. It stops at the first step that fails. With
  `--changed A..B --change-review`, the call also has the `change` step after
  `review` (`--change-model`, default: the reviewer model, and
  `--max-promises`; `--passes` applies to the two reviews). With
  `--findings FILE`, the call also has the `import` step, and it needs no
  targets: then it is `init`, `import` and `verify`.
- `status`: the adapter of the audit folder, the count of findings at each
  grade, the adapters, cost and time of each step, and what is not done.
- `waive --bug ID --reason TEXT [--by NAME]`: record in `waivers.json` that a
  confirmed bug stays as it is. A waiver needs a reason.
  `waive --skipped FILE[:NAME] --reason TEXT [--by NAME]`: record that one
  not-reviewed row (a file, or one function) needs no review. The gate does
  not count it, and lists it under `waived_not_reviewed`.
- `gate [--ref REF] [--repro-timeout 60] [--allow-partial]`: pass only when the audit is
  complete and each confirmed bug is closed or waived. The report lists each
  bug with its state and the reason. The audit is not complete when
  `targets` left code unreviewed: a function over `--max`, a function over
  `--max-lines`, a file that does not parse, a file in a language that
  hpflow does not read, or a file in which no repro can run (no
  `package.json` or crate holds it). The report gives the coverage
  (`coverage`, `not_reviewed`), and `REPORT.md` has a section "Not reviewed".
  With `--allow-partial`, the gate can pass with code unreviewed, and the
  report still lists it. No model call. With `--ref`, each repro runs on the
  tree of that commit in the slot `src/`. A repro that gives a new result also
  runs on the snapshot of the audited commit. When it does not give the stored
  result there, the result changes from run to run, and it does not close the
  bug. A repro that raises an error on the checked commit has the same check:
  an error of the environment also comes on the snapshot. The fix check has
  the same rule. An audit folder with no snapshot gets a
  second run on the commit of `--ref`, and two results there do not close the bug.
  The gate also reads the regression ledger of the repository: at the commit
  of `--ref`, else in the work tree of the repository. Each `stale` or
  `broken` row fails the gate, and the report names it (`ledger.failing`).
- `ledger status [--repo DIR]` and `ledger run [--stale] [--repo DIR] [--python PATH] [--timeout 600]`:
  read or run the regression ledger of a repository (default: the current
  folder). These two commands take no `--out`. See "Regression ledger and
  mutation check".

### Regression ledger and mutation check

The idea comes from DeadInternetStudios/100x-engineer-skill (MIT). The code
is ours.

An audit checks one release range at one time. The ledger keeps each repro
of a fixed bug as a regression guard after that range.

**Mutation check.** After the fix worker writes the regression test, the fix
check does two runs of the test file:

1. Red run. The changed source files go back to the code before the fix, in a
   copy of the worktree. The test must fail there. If it passes, it does not
   show the bug, and the check fails.
2. Kill run. `proof/mutate.py` makes mutants of each fixed function: a
   negated condition, a changed comparison, a constant off by one, a return
   of None, a deleted statement, two swapped arguments. The test runs on each
   mutant in a copy of the worktree, with a time limit (`--mutant-timeout`).
   A failure or a timeout kills the mutant. A mutant that does not compile is
   invalid.

The check fails when the test kills no mutant. The report gives the counts
(killed, survived, invalid, timeouts), the seed, the score with and without
the timeouts, and each survivor. A survivor can be an equivalent edit, so it
does not fail the check. Read the list: a survivor often shows an output that
no test asserts. `--mutants N` sets the most mutants of one function
(default 24, a sample with `--seed` when the function has more). `--mutants
0` turns off the two runs, and then the fix adds no ledger row: a row needs
the red evidence.

**Ledger.** An accepted fix (check accepted, judge PASS) adds one row for
each fixed bug to `.hpflow/ledger.json` in the worktree of the fix, so the
ledger goes into the commit of the fix. A row has:

- `id`: the audited commit (12 characters) and the id of the bug.
- `function`: `FILE:NAME`, and `source_hash`: the SHA-256 of the source of
  the function (decorators included, dedented).
- `test_command`: the test command with `{python}` in place of the Python.
- `red`: the command, the exit code and an output digest of the red run.
- `mutation` and `first_killed_mutant`: the counts, the survivors, and the
  first killed mutant with its exit code and output digest.
- `status` (`holds`, `stale` or `broken`), `checked_at` and `commit`.

A row is `stale` when the hash of its function changes, or when the function
is gone. `hpf ledger run` runs the test of each row in the repository. A pass
makes the row `holds` with the new hash. A failure makes it `broken` until
the source changes or a run passes. `--stale` runs only the rows that do not
hold.

```sh
hpf ledger status --repo .
hpf ledger run --stale --repo .
git add .hpflow/ledger.json && git commit -m "ledger: run the regression tests again"
```

Each operation is idempotent. A second `fix` or `ledger run` with the same
result writes the same file.

### The fixed path of a repro run

A repro result can hold the path of the code that it ran: a file name in a
message, the repr of a `Path`, a path in bytes. So each repro runs with the
tree under test at one fixed path, the slot `src/` of the audit folder, and
two results are compared as plain text. hpflow does not change a path in a
result. The rule is the same for each step:

| Step | Tree in the slot |
| --- | --- |
| `review`, `import`, `change` (grade) | the snapshot of the audited commit |
| `change` (the source before the change) | the tree of the base commit |
| `fix` (script check) | the audit paths of the fix worktree, then the snapshot |
| `gate --ref` | the tree of the `--ref` commit, then the snapshot |

The audit folder holds these entries:

- `snapshot/`: the snapshot of the audited commit. Nothing moves it after
  `init`. A reviewer copy and each other read come from it.
- `src/`: the slot. At rest it holds a copy of the snapshot. A run replaces
  its entries, and the folder itself stays.
- `slot/holds.json`: what the slot holds (`"snapshot"`, the path of another
  tree, or null while it changes), and a stamp of the entries of the slot when
  it got the snapshot. The stamp holds the name, kind, size and modification
  time of each entry, and on POSIX the inode change time too.
- `slot/lock`: the lock of the slot. Each run holds it alone, so the fix
  checks of parallel worktrees, the runs of `change` and the repro runs of a
  review wait in turn.

A repro, or the code that it calls, can write in the slot. Each hold compares
the slot with its stamp, and a slot that changed gets a copy of the snapshot
again. So a write of one run does not change the tree of a later run. The
second run of a repro (the check for a result that changes from run to run)
has a hold of its own for the same reason.

On POSIX a repro process ends when the hpflow process that started it stops,
for example at the time limit of a fix check: nothing runs in the slot after
its lock is free. A small watcher process starts the repro as its child, in a
process group that the repro leads. It reads a pipe whose other end only
hpflow holds, and when the pipe ends it ends the group of the repro. The repro
does not get the pipe, so it cannot close it. A signal of the repro to its own
group does not reach the watcher. The watcher keeps the time limit of the
repro and ends its group there. It also writes the id of the group to a file,
so hpflow can end the group when the watcher itself is stopped. Windows does
not have this watch. The watch ends only the group of the repro. A process
that the repro starts in a session or group of its own (`setsid`) can stay
after the repro ends, and it can then write in the slot. The next hold then
finds a changed slot and fills it again, but a run that holds the slot at
that time can see the write.

A repro sees the command line `python <repro file>`: `sys.argv` holds only the
path of the repro file.

hpflow sees a failed import only in the repro process. A repro that starts the
product as a child process and returns only its exit status cannot show that
the child did not import the code. On the source before a change, the same
exit status then counts as the same result. So a repro of a regression must
return text that tells a failed import apart from other failures.

A fix worker can run the script check itself, and the check writes `src/`,
`slot/` and the home folder `home/` of the repros. `fix` makes the three
folders before the first worker starts. A Codex fix worker gets them with
`--add-dir`, which adds them to the writable roots of its sandbox and keeps the
roots of the configuration of the user. The sandbox lets a worker write in a
folder but not remove the folder, so the slot is filled in place. A check that
cannot write the slot rejects the fix and names the error.

A symbolic link is copied as a link, as a git checkout writes it, also when
its target is missing.

`init --redo` writes the new snapshot to `snapshot.new/`, and it takes the
place of `snapshot/` only when it is complete. Before the swap, the marker says
that the slot holds no snapshot, so the next hold fills the slot again.

After a run on another tree, the slot gets a copy of the snapshot again. If
a process stops in the middle, the system releases its lock. The next hold
then finds a slot that does not hold the snapshot and fills it again. A second
recovery changes nothing. A lost `snapshot/` is copied from a slot that holds
the snapshot, else written again from the audited commit.

An audit folder of hpflow 0.7 or older has the snapshot only in `src/`, and
its stored results have that path. Its repros ran in `src/` and could change
files there. So the first command writes `snapshot/` from the commit of
`audit.json`, not from `src/`. The stored results stay valid, as each run is
still at `src/`. Only when git cannot write that commit (the repository
moved) is `src/` copied, as it is then the only copy of the source.

Model names: on the `claude-code` adapter, `haiku`, `sonnet` and `opus` map to
`claude-haiku-5-5`, `claude-sonnet-5-5` and `claude-opus-5-5`. A full model id
passes through. On another adapter, a short Claude name is a usage error, and
each model option (`--model`, `--models`, `--judge-model`) must be given. The
model goes to the command line of the tool, which checks it. For a command
tool whose template has no `{model}`, the name is only a label (the two
verifiers need two labels).

The adapter rule: an `--adapter` option wins, and the command stores it as the
adapter of the audit folder (the key `adapter` of `audit.json`; `--agent-cmd`
goes to the key `agent_cmd`). A command with no `--adapter` uses the adapter
of the audit folder, else `claude-code`. So `verify`, `fix` and `status` after
`review --adapter codex` use Codex with no repeat of the option. A command
that stops on a usage error stores nothing. You can verify the findings of
one adapter with another: give `--adapter` to `verify`. The id of each stored
worker run has the adapter (and the template) when it is not `claude-code`,
and the effort when it is not `medium`. So the results of two adapters do not
mix, and the stored runs of hpflow 0.4 stay valid.

What each adapter gets (the file `hpflow/adapters.py` is the one table):

| Adapter | Write files in the run folder | Shell | No network | Lean start |
| --- | --- | --- | --- | --- |
| `claude-code` | `Read`, `Write`, `Edit`, `Glob`, `Grep` | `Bash` with a list of allowed commands; `--no-shell` removes it | `WebFetch`, `WebSearch`, `Task`, `Agent` are disallowed | `--settings`, `--setting-sources ""`, `--strict-mcp-config`, `--tools`, `--exclude-dynamic-system-prompt-sections` |
| `codex` | the `workspace-write` sandbox (a judge: `read-only`) | always: Codex reads files with its shell, so `--no-shell` is a usage error. No list of commands | `-c sandbox_workspace_write.network_access=false`, `-c web_search="disabled"` | the lean Codex home |
| `command` | what the tool does | what the tool does; `--no-shell` is a usage error | not set | not set |

The report of `review`, `verify` and `fix` has `adapter`, `effort` and
`adapter_notes`: what hpflow does not limit for that adapter.

Workers get a snapshot of the source, never the repository of the user. Each
run folder is `runs/<digits>`, and each worker gets a copy of `snapshot/` as
`project/`. The name holds no word and no function name.

Cost is API-equivalent, as the agent tool reports it. Plan billing can apply.
`hpflow` reads the field `total_cost_usd`, and only Claude Code reports it.
For another adapter the cost is `null` (unknown), never 0. When some runs of
a step have no cost, the total is `null`, and the report adds
`cost_unknown_runs` and `cost_usd_of_the_other_runs`. A resumed Claude Code
session reports the cost of the session so far. So the cost of a node is the
largest value of its visits, and the cost of one visit is the difference from
the visit before it.

### Limits

- Grade 2 is the agreement of two agents. It is not a proof.
- A human owner of the code decides what is a bug, and reviews and commits
  each fix.
- Grade 1 shows only that the repro runs and gives a result. It does not show
  that the result is wrong.
- A pass of the gate says that each confirmed bug is closed or waived. It
  does not say that the code has no bug: in our study the best review arm
  found 44 of 95 known bugs.
- The fix step can make a wrong fix that passes its check and its judge (5 of
  45 in our study). Review each fix before you merge it.
- Python, Rust, TypeScript, JavaScript and Blood only. Another language gives a
  not-reviewed row. `change` is Python only.
- What we measured for 0.5 on 95 known bugs of our two products (a finding
  counts when its repro gives a different result before and after the fix,
  so no agent is the judge; the second number adds other findings whose
  result changed in a later release): the old worker arguments on 48 of the
  bugs, 17 and 33 for 7.24 US dollars; the defaults of 0.5 on the same 48, 18
  and 34 for 5.25; the defaults of 0.5 on all 95, 36 and 66. The runner of 0.5
  against Puppetmaster with one set of arguments on all 95: 36 and 60 against
  34 and 59 (58 in one of three score runs: one repro has no stable result). `--short-prompt` on all 95: 35 and 56, and 29 and 51
  in a second run. Haiku as the reviewer found 4 of 48, and a lower effort
  found 15 of 48 against 19, so neither is a default.
- One pass finds about a third of the known bugs, and each pass finds other
  ones: two passes with one set of arguments found 34 and 36, and 45 of 95
  together. `--passes 2` costs twice the
  review.
- Live runs of 0.5 with no Puppetmaster: `audit`, `fix` and `gate` on Claude
  Code (20 functions, 5 confirmed bugs, 5 accepted fixes, gate pass); `review`
  and `verify` on Codex; `review` and `verify` through `--adapter command`
  with opencode on OpenRouter (3 confirmed bugs on two functions). `fix` has
  no live run on Codex or on the `command` adapter.
- The audit of 0.5 on its own release (`hpf` on `hpflow-v0.4.2..HEAD`, then on
  each set of fixes): 7 rounds, 55 confirmed bugs, 52 closed by their repro
  and 3 with a waiver, 34.54 US dollars. The last round confirmed nothing.
  Confirmed bugs for each round: 23, 10, 7, 5, 6, 4, 0. A reviewer reads the
  whole function each time a line of it changes, so a round on fixes also
  finds older gaps. Three findings of the last round have no caller that
  reaches them and are open: an escape for a surrogate in a quoted key of the
  Codex configuration becomes a character, and a relative home folder of a
  repro is relative to the source tree.
- Windows: the tests of the ladder run there in CI. No live agent run was made
  on Windows. A child process that outlives its parent is not ended there.
- Lean certificates (the proof gate `hp`) are not part of the ladder. Use
  `hp` for a small rule that the owner states, for example a decision table.
