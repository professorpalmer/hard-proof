# Changelog of hpflow

## 0.12.1 (2026-12-25)

- The main file of an Electron app gets an audit. In plain Node, `electron` is only the path of the program, so such
  a file stopped at its first use of `app`, and the gate failed on it. A repro gets a stand-in for `electron` now. A
  project that brings its own stand-in keeps it.

## 0.12.0 (2026-12-23)

- `hpf` reads Blood (`.blood`). The definitions come from the Blood compiler
  (`blood lsp`), not from a parser of hpflow. Repros, probes, fix tests, the
  suite check, mutants and the ledger use `blood test`. A trap is a result.
  It needs `blood` on `PATH`. See "Blood" in the README. Tried on macOS with
  Blood 0.0.21 only.
- A Blood file in which no repro can run is a not-reviewed row that names the
  reason: no compiler, no package, a type error, a pinned compiler that is
  absent, or a C file that git does not track and that nobody downloaded.
- A Blood finding that names a cause needs a control: the same call without
  that cause must succeed. The first audit of a real Blood program confirmed
  a false finding, because the folder of its repro was not a git repository.
- The folder of a Blood worker has `run_repro.py`: one command that runs a
  repro as hpflow runs it, with the C files that git does not track. Before,
  no worker could run Blood: the shell list refused `blood` and `cp -r`.
  hpflow deletes the build of a worker when the worker ends.
- The ledger reads a file of a commit through symbolic links, as it does in a
  work tree. Before, the text was the target of the link.

## 0.11.2 (2026-12-19)

- A review or verify worker gets `PUPPETMASTER_RATE_LIMIT_PATH` set to
  `<out>/state/rate_limits.sqlite3`. A worker runs commands of its own, and
  code under audit can write user-global state. On 2026-12-18 a reviewer
  script of a Puppetmaster audit wrote a fake plan hold, with a reset four
  weeks ahead, into the quota file of the owner, and each Claude worker of
  the owner then failed. Repros already run with a small environment and a
  home of their own.

## 0.11.1 (2026-12-18)

- `targets` runs one probe repro for each file with a target: a repro that
  only loads the file, in the same slot and runner as the repros of the
  review. When it does not run, the file is a not-reviewed row with the
  error of the probe, so the gate fails on it. Before, a function whose
  repros could not run (a missing package of the project, a crate that does
  not build, a Rust file that is no module, an import that does not
  resolve) counted as reviewed. `--function` and `--file` refuse such a
  file.
- A Rust repro builds from the folder of its crate. Before, cargo ran in the
  root of the tree, so in a repository whose root has no `Cargo.toml` (a
  crate in a folder) each Rust repro failed to build. Found by the probe.

- A repro runs for each TypeScript or JavaScript file that hpflow reads. A
  package with no vitest of its own (a jest package) and a file that no
  `package.json` holds use the vitest of hpflow: `HPFLOW_VITEST`, else the
  vitest beside the `typescript` package that hpflow uses. Before, each repro
  of such a file failed before `run()`. The fix check and `hpf ledger run`
  use the same runner. `ts_helper.cjs` reads stdin only when node runs it as a
  program, so a repro can load it. The CI audit job of this repository
  installs typescript and vitest for it.
- A changed file in which no repro can run is a not-reviewed row, so the gate
  fails on it: a TypeScript or JavaScript file when there is no vitest at all,
  or a Rust file that no crate holds. Before, `targets` made a target of each
  of its functions, each repro failed before `run()`, no claim could reach
  grade 1, and the gate counted the code as reviewed. `targets --function` or
  `--file` on such a file is a usage error. The owner can accept a row with
  `waive --skipped`. Found on hpflow itself (`hpflow/ts_helper.cjs`).

## 0.11.0 (2026-12-18)

- One `Language` interface in `hpflow/lang.py` for each language that hpflow
  reads (targets, repro runner, briefs, fix spec, test command, red run,
  mutants, suite check, ledger command). Python and Rust use it. The ladder
  steps have no language branches of their own.
- TypeScript and JavaScript (`.ts`, `.tsx`, `.mts`, `.cts`, `.js`, `.jsx`,
  `.mjs`, `.cjs`). `targets` reads them with the TypeScript compiler of the
  repository (`hpflow/ts_helper.cjs`, run with `node`): functions, methods,
  getters and setters, `const` functions (also in a wrapper call such as
  `memo(...)`), object literal methods, namespace functions and default
  exports. A `.d.ts` file holds no code. When `node` or the `typescript`
  package is not there, a changed file is a not-reviewed row, so the gate
  fails on it. A repro is a file `finding_<n>.ts` that exports `run()`. hpflow
  runs it with the vitest of the package of the file, beside the file, with
  the vitest config of the package. A top-level name that the file does not
  export is there as `__hpflow_<name>` for the run. A named import that the
  module does not export is a failed import. Each tree of an audit gets a
  `node_modules` folder of links to the repository. A fix writes its tests in
  `<name>.hpfix.test.ts` (`util.ts.hpfix.test.ts`). The fix check runs the red run, `vitest related`
  and up to 12 mutants from the syntax tree. `init` adds the top-level node
  packages to the review paths and the build files of each package to the
  snapshot. hpflow runs tests with vitest only.
- The ledger reads a TypeScript function with the `typescript` package of
  the repository, also in a git worktree with no `node_modules`.
- A repro gets `HPFLOW_TYPESCRIPT`, as it gets `PATH`.
- Fixes from the self-audit of this change (16 rounds until 0 confirmed;
  tests in `tests/test_hpfix_lang_ts.py`). Older faults that the audit found:
  - `verify`: a staged run reads only the verdicts of the claims of its
    group, and a `duplicate_of` of JSON `true` is no claim number.
  - `fix`: the run id includes `--mutants`, `--seed` and `--mutant-timeout`,
    so a fix with `--mutants 0` is not reused for a fix with mutants.
  - The ledger row of a file in a declared encoding holds at once.
  - The suite check finds the tests of a helper of the `tests` folder and a
    test beside a module of a `testing` folder.
  - A numbered test file stays a test file (`a.ts.hpfix_2.test.ts`).
  - `is_source` reads an upper-case suffix (`Mod.PY`).
  - Rust: no loop on a file that ends in `macro_rules! name`; a CRLF line end
    after an operator is a mutant site, and `||` of a closure is not; the
    test module line of a CRLF file is found; the type name of an impl keeps
    an array length, a qualified path (`<A as Tr>::X`) and a const
    expression in braces as written, a turbofish and a `for<'a>` bound are
    read correctly, and two words keep a space (`extern fn()`).
  - The briefs of Rust and TypeScript name doc comments, not docstrings.
  - The grade text of a repro that cannot run gives the cause of the runner
    (`no package.json holds FILE`), not "defines no run() function".
- Faults of the TypeScript helper from the same self-audit:
  - A method with a number name keeps the name as written (`A.0x10`).
  - An object in parentheses, `as` or `satisfies` is read for its methods.
  - Each name of a destructured constant, a name that only a type-only
    export names, and the name of `export default function foo` get an
    `__hpflow_<name>` line. A `declare` statement gets none.
  - Mutants: a type gives no mutant, the sites of a wrapped function end at
    its body (not in `useCallback(f, [deps])`), and a swapped operator or a
    removed `!` gets a space beside a word or an operator (`a*/x/` does not
    become a comment).

## 0.10.1 (2026-12-18)

- A repro that puts the copy of the audited source beside it first on
  `sys.path` now runs on the tree under check. A worker can write
  `sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "project"))`.
  `<out>/runs/<id>/project` is a copy of the audited commit, so before, such a
  repro read the old source on each tree: `hpf gate --ref` showed a fixed bug
  as open ("the repro gives the old result"), and a fix check could not see a
  fix. The repro runner now reads a `sys.path` entry at or below `project` (or
  `base` of a change review) beside the repro as the same entry below the
  tree. This holds for each form of the change (`insert`, `append`, a new
  list). Found on the Marionette v0.9.715 release: 2 of 11 repros had the line.
  Limit: a repro that puts its own folder on `sys.path` and imports
  `project.<module>`, or that reads a file of the copy with `open`, still
  reads the copy.

## 0.10.0 (2026-12-13)

- No pass on code that hpflow does not read. Before, `targets --changed`
  skipped each file whose name does not end in `.py`, so a range that changed
  only Rust or TypeScript gave 0 targets, and `hpf gate` passed with nothing
  reviewed. Now a changed file in another programming language in the audit
  paths is a not-reviewed row ("hpflow does not read this language", with the
  language and the changed lines), and the gate fails on it as on an
  unreviewed function. The list of languages is in `hpflow/lang.py`. Data,
  documentation, pictures, lock files, `.d.ts` files and test files (by the
  test names of each language) give no row.
- `hpf waive --skipped FILE[:NAME]`: the owner accepts one not-reviewed row.
  The gate does not count it and lists it under `waived_not_reviewed`.
  `--allow-partial` still accepts all rows.
- `FILE:NAME` options split at the last colon that is not a part of `::`.
- Rust. `targets` reads `.rs` files (`hpflow/rust.py`, no dependency): free
  functions, methods (`Type::method`, `<Type as Trait>::method`), provided
  trait methods and functions in inline modules (`m::f`). A nested function
  is a part of its outer function. A test function (`#[test]`, `#[x::test]`,
  or in a `#[cfg(test)]` module) is skipped as "test code". A Rust repro is a
  file `finding_<n>.rs` with `fn run() -> String`. hpflow adds it as a test
  module at the end of the file of the function, builds the crate with
  `cargo test -p <crate> --no-run` (with `--locked` when the crate has a
  `Cargo.lock`), runs the one test, and puts the file back. A repro that does not build is not grade 1. Review, import,
  verify, fix, the fix check (red run and mutants), the ledger and the gate
  use the same steps as for Python. A fix of a Rust file writes its
  regression tests in `<stem>_hpfix_test.rs` beside the file and declares it
  with a `#[path]` module at the end of the file. A ledger row of a Rust fix
  has a plain `cargo test` command. A Rust mutant that does not build is
  invalid, not killed, and a Rust function gets at most 8 mutants.
- `init` of a repository with a Cargo workspace adds each top-level folder
  with a crate to the default paths, and the cargo files at the root
  (`Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `.cargo`) to the
  snapshot. The cargo files are not targets (`review_paths` of
  `audit.json`). A crate at the root adds `src`.
- Each build of an audit uses the cargo target folder `<out>/cargo`, and
  hpflow gives the time of now to each file whose bytes are not the bytes of
  the last build of that tree. The slot keeps old file times, so without
  this step cargo can take changed code as fresh. Delete `<out>/cargo` when
  the audit is done: it holds a full build.
- `change` (the change review) stays Python only.
- The extra paths of `init` (`docs`, `tests`, `README.md`,
  `pyproject.toml`) give no unread-language row. They are context of the
  audit. Before this, a release that changed the site script
  `docs/assets/site.js` failed the gate.

## 0.9.0 (2026-12-12)

Idea from DeadInternetStudios/100x-engineer-skill, MIT; code ours.

- Regression ledger. An accepted fix adds one row for each fixed bug to
  `.hpflow/ledger.json` in the worktree of the fix. A row has the id, the
  function `FILE:NAME`, the hash of the function source, the test command,
  the red evidence (command, exit code, output digest), the status (`holds`,
  `stale` or `broken`), `checked_at` and the commit. A row is `stale` when the
  hash of its function changes.
- New commands `hpf ledger status` and `hpf ledger run [--stale]`. They take
  `--repo DIR`, not `--out`.
- `hpf gate` reads the ledger (at the commit of `--ref`, else in the work
  tree of the repository). It fails on each stale or broken row and names it.
- Mutation check of the regression test. The fix check runs the new test file
  on the code before the fix (it must fail) and on mutants of each fixed
  function from `proof/mutate.py`, with a time limit. The check fails when the
  test kills no mutant. The report gives the killed, survived, invalid and
  timeout counts, the seed, the score with and without timeouts, and each
  survivor. A survivor is not a miss: it can be an equivalent edit. New `fix`
  options: `--mutants N` (default 24, 0 turns the check off), `--seed`,
  `--mutant-timeout`.
- Three rules in the verifier, fix and judge briefs: try boundary values,
  assert each field and output that the function changes, and say how a
  refusal looks (a quiet return is not a refusal). An outside test planted 92
  bugs, and 7 passed for these reasons.
- All ledger operations are idempotent: the same result writes the same file.
- Audit of the change before the release: 6 rounds (CI and local), 15
  confirmed bugs in the new code (method in a decorated or nested function,
  source with a declared encoding or a byte order mark, multi-line strings in
  a mutant, a relative `--python`, ledger rows of a second function with the
  same name, and more), 15 closed, 0 waived. Each fix has a test that fails on
  the code before it.
