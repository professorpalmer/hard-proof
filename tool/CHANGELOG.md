# Changelog of hpflow

## Unreleased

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
