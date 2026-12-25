"""The briefs of the workers. The texts come from the study scripts in `hard-proof/v2`, except the texts of the
change review (`CHANGE`)."""
from __future__ import annotations

# The rule for a repro file. Each brief that asks for a repro has this text.
RUN_FILE = ("a file `finding_<n>.py` that defines `run()` with no arguments. `run()` imports the function from the project (the folder `{root}` is the first entry of `sys.path`, so `import {top}` works), calls it on the input of your finding, and returns a short string that shows the result (use `repr`). If the function needs small state, build it inside `run()` with the standard library only. `run()` must be deterministic: no real time, no random values, no network, no paths outside a `tempfile.TemporaryDirectory()`. If the result is an exception, catch it and return its class name.")

REVIEW = """The folder `project/` has the Python source of a tool. Please review one function: `{function}` in `project/{file}`, with the helper functions that it calls.

Look for inputs for which this function gives a wrong result: a result that conflicts with its docstring, its comments, the documentation in `project/docs` or `project/README.md`, the name of the function, or what its callers in the project need. Only report a problem that you are sure about. If you find no problem, report none. Do not report style, speed, or missing features.

Write your report into the current folder:
- `findings.json`: a JSON list, the most certain finding first, at most 5 entries. Each entry: {{"n": 1, "claim": "what is wrong, in one or two sentences", "expected": "the result that a correct function gives for the input of the repro", "confidence": "high | medium"}}. An empty list when you find no problem.
- For each finding `n`, """ + RUN_FILE + """

{arm_text}Do not change `project/`. End with VERDICT: PASS when the report is written."""

REVIEW_FILE = """The folder `project/` has the Python source of a tool. Please review these functions in `project/{file}`, each with the helper functions that it calls:

{functions}

Look for inputs for which one of these functions gives a wrong result: a result that conflicts with its docstring, its comments, the documentation in `project/docs` or `project/README.md`, the name of the function, or what its callers in the project need. Give each function in the list the same care. Only report a problem that you are sure about. If you find no problem in a function, report none for it. Do not report style, speed, or missing features.

Write your report into the current folder:
- `findings.json`: a JSON list, the most certain finding first, at most {per_function} entries for each function. Each entry: {{"n": 1, "function": "the name of the function, exactly as in the list above", "claim": "what is wrong, in one or two sentences", "expected": "the result that a correct function gives for the input of the repro", "confidence": "high | medium"}}. `n` counts from 1 over all entries. An empty list when you find no problem.
- For each finding `n`, """ + RUN_FILE + """

{arm_text}Do not change `project/`. End with VERDICT: PASS when the report is written."""

REVIEW_FILE_CHECK = "python3 -c \"import json;d=json.load(open('findings.json'));names=json.load(open('functions.json'));assert isinstance(d,list) and all(x.get('function') in names for x in d)\""
PER_FUNCTION = 4

REVIEW_ARM = {"plain": "You have no shell in this task. Read the code.\n\n",
              "shell": "You have a shell. You can run Python on the project to check a finding, for example `cd project && python3 -c \"...\"`.\n\n"}
REVIEW_CHECK = "python3 -c \"import json;d=json.load(open('findings.json'));assert isinstance(d,list) and len(d)<=5\""

# The rule for a repro of the change review. Such a repro can go through an entry point of the product.
CHANGE_RUN_FILE = ("a file `finding_<n>.py` that defines `run()` with no arguments. `run()` shows the wrong result and returns a short string (use `repr`). The folder `{root}` is the first entry of `sys.path`, so `import {top}` works, and the current folder is the root of the source. `run()` can call the function, a caller of it, or a command of the product (start it with `subprocess` and `sys.executable`, and give the child `PYTHONPATH=sys.path[0]`, so that the same `run()` works on each copy of the source). Build all state inside a `tempfile.TemporaryDirectory()`: set `HOME` and each path variable of the product to a place in it. No network. `run()` can start a child process and wait some seconds for it. It must end each process that it started before it returns, it must return in less than {seconds} seconds, and it must give the same string each time on the same source. Write the string so that it changes when the fault is fixed, for example `'child alive after the stop: True'`. When `run()` starts a command, put in the string what the command did, not only its exit status: on the source before the change, a command that cannot import the code ends with an exit status too. If the result is an exception, catch it and return its class name.")

CHANGE_HEAD = "The folder `project/` has the Python source of a tool after a change. The folder `base/` has the same source before the change. The file `change.diff` is the change (it can be large: read it in parts)."

CHANGE_RULES = "Only report a problem that a run showed you. Do not report style, speed, a missing feature, or a risk that needs a later change to matter."

CHANGE_FINDINGS = """- `findings.json`: a JSON list, the most certain finding first, at most {limit} entries. Each entry: {{"n": 1, "file": "the Python file of `project/` where the fix belongs, as a path below `project/`, not a test file", "function": "the function of that file where the fix belongs, exactly as its `def` names it (`Class.method` for a method)", "claim": "what is wrong, in one or two sentences", "reached": "how normal use of the product gets to the wrong result: the command that a user runs, or the caller in the product as `path:line`. For a signal, a timeout or a stop, name the code of the product that sends it as `path:line`, or the tool around the product that sends it", "expected": "the result that a correct product gives for the run of the repro", "confidence": "high | medium"}}. An empty list when you find no problem. A later reader takes a finding as real only when normal use reaches it, so check `reached` in the source before you write it.
- For each finding `n`, """ + CHANGE_RUN_FILE + """

You have a shell. You can run Python on the two copies, for example `cd project && python3 -c "..."` and `cd base && python3 -c "..."`.

Do not change `project/` or `base/`. End with VERDICT: PASS when the report is written."""

# The first session of the change review: the statements of the change, and the behavior that the change lost.
CHANGE = CHANGE_HEAD + """ Please review the change as a whole.

A second review reads each changed function alone. Your work is what that review cannot see: a behavior that the product had before the change and does not have now.

Do these steps:
1. Write `promises.json`: each statement that the change makes about the behavior of the product. Read the changelog, the documentation, the docstrings, the comments and the names of the new tests in `change.diff`. Each entry: {{"p": 1, "promise": "one sentence, as the change says it, that a reader can check with no other text", "from": "path:line"}}. A sentence such as "X does not change" or "Y always stays Z" is a statement of this kind. Give one entry for each statement, at most {promises} entries, the statements about what a user sees first. A later step tries to break each statement, so do not try that here.
2. For each changed function, find what the old code did that the change does not name: what it gave back, what it left on the disk, which processes it started, and how those processes end when the product gets a signal, a timeout or an error. Run the same check on `base/` and on `project/`. A behavior that the old source had, that the new source does not have, and that the change does not name is a regression.

""" + CHANGE_RULES + """ If you find no regression, report none.

Write your report into the current folder:
- `promises.json`, from step 1.
""" + CHANGE_FINDINGS

# One later session of the change review for each statement of `promises.json`.
PROMISE = CHANGE_HEAD + """

The change makes this statement about the product (it is from `{origin}`, and `promise.json` has the same text):

> {promise}

Please try to break this one statement with a run on `project/`.

How to work:
- Use the product as a user does: its commands and its public functions, with the state that an older release left on the disk. Build such state in a temporary folder.
- Find the code that the change did not touch and that reads what the changed code writes: the same files, the same records, the same processes. Run that code after the changed code. A statement often breaks there, and a review of the changed functions alone cannot see it.
- When the statement says that a thing does not change, or always stays as it is: get that thing from the product one time before the changed code runs and one time after it, with the same inputs, and compare the two. The values that the changed code writes are not the evidence. The evidence is the result of the code that reads them.
- Try the edges of the statement: no state, the state of an old release, two entries for one thing, an option that the statement does not name.

""" + CHANGE_RULES + """ If the statement holds in each run, report none.

Write your report into the current folder:
""" + CHANGE_FINDINGS

# The most findings of one session of the change review, and the most statements that the review tries.
CHANGE_LIMIT = 5
PROMISE_LIMIT = 3
PROMISES = 12
CHANGE_CHECK = ("python3 -c \"import json;d=json.load(open('findings.json'));p=json.load(open('promises.json'));"
                "assert isinstance(d,list) and isinstance(p,list);"
                "assert all(isinstance(x,dict) and x.get('promise') for x in p);"
                "assert all(isinstance(x,dict) and x.get('file') and x.get('function') for x in d)\"")
PROMISE_CHECK = ("python3 -c \"import json;d=json.load(open('findings.json'));assert isinstance(d,list);"
                 "assert all(isinstance(x,dict) and x.get('file') and x.get('function') for x in d)\"")
# The line that the head of a verify brief gets when a claim of the group comes from the change review.
VERIFY_CHANGE_NOTE = (" A claim with `from_the_change_review` comes from a review of the whole change: its `run()` can start a "
                      "command of the product in place of a call of the function, `result_before_the_change` is what the "
                      "same `run()` gives on the source before the change (absent when it did not run there), and "
                      "`reached_as_the_review_says` is the way from normal use that the review names: check it in the source.")

IMPORT = """The folder `project/` has the Python source of a tool. A reviewer outside this audit made {n} claims about one function: `{function}` in `project/{file}`. The file `outside_claims.json` lists the claims. A claim can be wrong, and a claim can be about something that is not a wrong result.

Your work: decide for each claim if you can show it. To show a claim, you need an input for which the project gives a wrong result because of this function: a result that conflicts with a docstring, a comment, the documentation in `project/docs` or `project/README.md`, the name of the function, or what a caller in the project needs. The wrong result can be the result of this function. It can also be the result of a caller in the project that uses this function, for example when the function cannot give a correct result with the arguments that its callers have: then `run()` calls that caller. Read the function, the helper functions that it calls, and its callers (use grep). Do not report a problem that is not in `outside_claims.json`.

Write your report into the current folder:
- `findings.json`: a JSON list with one entry for each claim that you can show. Each entry: {{"n": the `n` of the claim, "claim": "what is wrong, in one or two sentences, as you checked it", "expected": "the result that a correct function gives for the input of the repro", "confidence": "high | medium"}}. An empty list when you can show no claim.
- For each entry `n` of `findings.json`, """ + RUN_FILE + """
- `not_shown.json`: a JSON list with one entry for each other claim. Each entry: {{"n": the `n` of the claim, "reason": "one sentence: the claim is false (give the evidence), or it is about style, speed or a missing feature and no result is wrong, or a repro needs something that `run()` cannot build"}}. An empty list when you can show each claim.

Each claim must be in exactly one of the two lists.

{arm_text}Do not change `project/`. End with VERDICT: PASS when the report is written."""

IMPORT_CHECK = ("python3 -c \"import json;c=json.load(open('outside_claims.json'));d=json.load(open('findings.json'));"
                "s=json.load(open('not_shown.json'));assert isinstance(d,list) and isinstance(s,list);"
                "assert sorted([x['n'] for x in d]+[x['n'] for x in s])==sorted(x['n'] for x in c)\"")
# The most outside claims about one function in one worker session.
IMPORT_PART = 8

# Three rules for the verifier, the fix worker and the judge. An outside test planted 92 bugs, and 7 of them passed
# for these reasons. The idea comes from DeadInternetStudios/100x-engineer-skill (MIT). The text is ours.
EDGE_RULES = """Three rules for each check of a function:
- Try boundary values: zero, a negative value, a fraction, a value past each limit, an empty value, and None.
- Assert each field and each output that the function changes, not only the one that the claim names.
- Say how a refusal looks: the function raises, or it returns the input unchanged. A quiet return (None, an empty value, or a default) is not a refusal, and it must not pass as one."""

VERIFY = """The folder `project/` has the current source of the product `{repo}` (Python package, tests and documentation). {head}

`claims.json` lists the claims. For claim `k`, the file `claim_<k>.py` defines `run()`, which calls the function on the input of the claim, and `claims.json` has the result that `run()` gives on the current source (`result_now`). You can run a claim again: `cd project && python3 -c "import sys; sys.path.insert(0, '{imp}'); exec(open('../claim_1.py').read()); print(run())"`.

Your work: decide for each claim what it is. Read the function, its docstring and comments, the documentation, the tests in `project/tests` that cover it, and each caller of the function in the product (use grep). Then give one verdict:

- `real`: the result is wrong, and the product can hit it. You must name a caller (file and line) that can pass such an input in normal use, and say in one sentence what goes wrong for the user or for the product.
- `real_unreachable`: the result conflicts with the docstring, the documentation or the clear contract of the function, but no caller in the product can pass such an input today.
- `intended`: the behavior is by design. You must quote the comment, the documentation, the test, or the caller that depends on it.
- `unclear`: the evidence does not decide it. Say what decision the owner must make.

Be strict. A claim is `real` only when you can show the path from normal use of the product to the wrong result. A test in `project/tests` that asserts the current behavior is strong evidence for `intended`, unless the test itself conflicts with the documentation.

""" + EDGE_RULES + """ A claim that the function refuses an input is `real` when the function returns quietly where its contract says that it refuses.

Write one file, `verdicts.json`, in the current folder: a JSON list with one entry for each claim:
{{"k": 1, "verdict": "real | real_unreachable | intended | unclear", "duplicate_of": null or the k of an earlier claim that states the same fault, "what_goes_wrong": "one sentence, or null", "caller": "path:line of the caller that reaches it, or null", "evidence": [{{"file": "path", "line": 12, "quote": "exact text"}}], "severity": "high | medium | low", "fix_idea": "one or two sentences, or null"}}

Do not change `project/`. Do not write other files, except scratch files in `.lake/`. End with `VERDICT: PASS` when `verdicts.json` has one entry for each claim."""

VERIFY_FILE_HEAD = "A code review made {n} claims about functions in `project/{file}`. Each claim in `claims.json` names its function. Some claims can be wrong, and some can be the same claim two times."
VERIFY_ONE_HEAD = "A code review made {n} claims about one function: `{function}` in `project/{file}`. Some claims can be wrong, and some can be the same claim two times."

VERIFY_CHECK = "python3 -c \"import json;d=json.load(open('verdicts.json'));c=json.load(open('claims.json'));assert {x['k'] for x in d}=={x['k'] for x in c};assert all(x['verdict'] in ('real','real_unreachable','intended','unclear') for x in d)\""
VERDICTS = ("real", "real_unreachable", "intended", "unclear")

DEFAULT_RULES = ("Keep the style of the repository. Do not add a dependency. "
                 "Tests have no network.")

BUILD = """This folder is a git worktree of the product `{repo}`, at the commit `{base}`. A code review found {n} bugs in `{file}`. Two independent reviewers confirmed each one on this source: the result is wrong, and a caller in the product can reach it.

The bugs:

{bugs}

For bug `<id>` and claim `<k>`, the file `{info}/<id>_claim_<k>.py` defines `run()`, which shows the wrong result on this source (the listed "result now"). Read these files with `cat`.

Your work:
1. Read the function, its callers and its tests. Make sure that you understand each bug. If you find that one is not a bug (the behavior is by design), do not change the code for it: say so in your report with the evidence, and end with `VERDICT: PARTIAL - <id> is by design`. The check below fails for that bug while its repro gives the listed result, and the owner of the code decides with `hpf waive`.
2. Fix each bug with the smallest change that corrects it. Do not change behavior that the bugs do not need. Do not refactor. Keep each existing test green: if an existing test asserts the wrong behavior, name it in your report and correct that one assertion.
3. Write regression tests in the new file `{test_file}`: for each bug at least one test that fails on the old code and passes on the fixed code, and one test for a near input that must keep its old result.
4. Run `{test_run}` and the existing test files that cover this module.

""" + EDGE_RULES + """

The check runs your test file on the code before the fix (it must fail there), and on mutants of each fixed function (small edits such as a changed comparison or a deleted statement). The test must kill at least one mutant. The check lists each mutant that survives: a survivor can be an equivalent edit, but often it shows an output that no test asserts.

Rules of this repository: {rules} No emojis. Comments and docstrings in short plain sentences; a comment says why, not what. Edit `{file}` and `{test_file}`. Edit a second source file only when the same fault is in a sibling code path that must change together with it (for example a second caller that builds the same value in the same wrong way), and name each such file in your report. Edit an existing test file only when it asserts the wrong behavior. Do not commit.

The check after your work: `{check}` (each repro must give a new result, the new tests and the related tests must pass). Run it yourself.

Report: for each bug, the cause in one sentence and the change in one sentence. End with `VERDICT: PASS` when each bug is fixed, else `VERDICT: PARTIAL - <what is open>`."""

JUDGE = """Review the uncommitted change in this git worktree of `{repo}` (`git diff` and the new file `{test_file}`). The change must fix these confirmed bugs in `{file}`:

{bugs}

Rubric. Give FAIL when one item fails, and list each problem as `path:line - what`:
1. Each bug is fixed at its cause. A fix that only hides the repro input is a failure.
2. The change is minimal: no refactor, no unrelated edit, no new dependency.
3. No behavior changes for inputs that the bugs do not cover. Check the callers of the function.
4. Each new test asserts the correct behavior and fails on the old code (read the test and the old code, or run it against `git stash`-free means: `git show HEAD:{file}`).
5. The code follows the rules of the repository: {rules} No emojis.
6. No existing test was weakened, except an assertion that tested the wrong behavior of one of these bugs.
7. The new tests follow these rules. """ + EDGE_RULES + """

You can run `{test_run}`. Do not edit files."""

# ---------------------------------------------------------------- Rust
#
# The briefs above are for Python. A target in a Rust file gets the same brief with the parts below replaced
# (`lang.Rust.brief`). The steps, the files and the checks stay the same.

RUN_FILE_RS = ("a file `finding_<n>.rs` that defines `fn run() -> String` with no arguments. hpflow puts the file in a test module at the end of `project/{file}`: the module starts with `use super::*;`, so `run()` can call the private functions and types of that file. Name other items of the crate with `crate::` paths. `run()` calls the function on the input of your finding and returns a short `String` that shows the result (use `format!(\"{{:?}}\", ...)`). hpflow builds it with `cargo test` of the crate of the file, so use only the standard library and the dependencies of that crate. `run()` must be deterministic: no real time, no random values, no network, no paths outside a new folder below `std::env::temp_dir()`. If the result is a panic, catch it with `std::panic::catch_unwind` and return the text `panic`.")

RUST_PARTS = [
    (RUN_FILE, RUN_FILE_RS),
    ("the Python source of a tool", "the Rust source of a tool"),
    ("its docstring, its comments", "its doc comments, its comments"),
    ("a docstring, a comment", "a doc comment, a comment"),
    ("You can run Python on the project to check a finding, for example `cd project && python3 -c \"...\"`.",
     "You can build and test the crate to check a finding: copy `project/` to a new folder first (a build writes files), then run `cargo test -p <crate>` there. A first build of a large workspace can take many minutes, and hpflow builds and runs each `finding_<n>.rs` after your run, so build only when a finding needs it."),
    ("(Python package, tests and documentation)", "(Rust crates, tests and documentation)"),
    ("For claim `k`, the file `claim_<k>.py` defines `run()`, which calls the function on the input of the claim",
     "For claim `k`, the file `claim_<k>.rs` defines `fn run() -> String`, which calls the function on the input of the claim. hpflow ran it as a test module at the end of the file of the function (the module starts with `use super::*;`), with `cargo test` of its crate"),
    ("You can run a claim again: `cd project && python3 -c \"import sys; sys.path.insert(0, '{imp}'); exec(open('../claim_1.py').read()); print(run())\"`.",
     "You can run a claim again: copy `project/` to a new folder (a build writes files), add the module there, and run `cargo test`."),
    ("Read the function, its docstring and comments, the documentation, the tests in `project/tests` that cover it",
     "Read the function, its doc comments and comments, the documentation, the tests that cover it (its `#[cfg(test)]` modules and the `tests` folder of its crate)"),
    ("A test in `project/tests` that asserts the current behavior", "A test that asserts the current behavior"),
    ("- Say how a refusal looks: the function raises, or it returns the input unchanged.",
     "- Say how a refusal looks: the function returns an `Err` or panics, or it returns the input unchanged."),
    ("A quiet return (None, an empty value, or a default)", "A quiet return (`None`, an empty value, or a default)"),
    ("the file `{info}/<id>_claim_<k>.py` defines `run()`, which shows the wrong result on this source",
     "the file `{info}/<id>_claim_<k>.rs` defines `fn run() -> String`, which shows the wrong result on this source when hpflow adds it as a test module at the end of `{file}`"),
    ("3. Write regression tests in the new file `{test_file}`:",
     "3. Write regression tests in the new file `{test_file}`. It is a test module of `{file}` (start it with `use super::*;`): add these three lines at the end of `{file}`, as they are:\n\n{module_line}\n   The tests:"),
    ("Comments and docstrings in short plain sentences", "Comments and doc comments in short plain sentences"),
    ("conflicts with the docstring, the documentation", "conflicts with the doc comments, the documentation"),
    ("the docstrings, the comments", "the doc comments, the comments"),
]

# ---------------------------------------------------------------- TypeScript and JavaScript
#
# A target in a TypeScript or JavaScript file gets the Python brief with the parts below replaced
# (`lang.TypeScript.brief`).

RUN_FILE_TS = ("a file `finding_<n>.ts` that exports a function `run()` with no arguments (it can be `async`). hpflow copies the file into the folder of `project/{file}` and runs it with the vitest of the package of that file, with the vitest config of the package (path aliases, JSX, the test environment). So `import {{ f }} from \"./<name of the file without its extension>\"` works. A top-level name that the file does not export is there as `__hpflow_<name>`. `run()` calls the function on the input of your finding and returns a short string that shows the result (use `JSON.stringify`). Use only the dependencies of that package. In a file of an Electron app, `electron` is a stand-in: each property and call gives another stand-in, `app.whenReady()` never ends, and a value that you set on it stays (`require(\"electron\").app.quit = ...`). `run()` must be deterministic: no real time, no random values, no network, no paths outside a new folder below `os.tmpdir()`. If the result is a thrown error, catch it and return its class name.")

TS_PARTS = [
    (RUN_FILE, RUN_FILE_TS),
    ("the Python source of a tool", "the TypeScript or JavaScript source of a tool"),
    ("its docstring, its comments", "its doc comments (JSDoc), its comments"),
    ("a docstring, a comment", "a doc comment, a comment"),
    ("You can run Python on the project to check a finding, for example `cd project && python3 -c \"...\"`.",
     "The folder `project/` can lack the installed packages (`node_modules`), so a run of the code there can fail for that reason alone. hpflow runs each `finding_<n>.ts` after your run, with the packages of the repository."),
    ("(Python package, tests and documentation)", "(TypeScript or JavaScript packages, tests and documentation)"),
    ("For claim `k`, the file `claim_<k>.py` defines `run()`, which calls the function on the input of the claim",
     "For claim `k`, the file `claim_<k>.ts` exports `run()`, which calls the function on the input of the claim. hpflow ran it in the folder of the file of the function, with the vitest of its package"),
    ("You can run a claim again: `cd project && python3 -c \"import sys; sys.path.insert(0, '{imp}'); exec(open('../claim_1.py').read()); print(run())\"`.",
     "The folder `project/` can lack the installed packages, so read `result_now` and do not depend on a run of your own."),
    ("Read the function, its docstring and comments, the documentation, the tests in `project/tests` that cover it",
     "Read the function, its doc comments and comments, the documentation, the tests that cover it (the `*.test.*` and `*.spec.*` files that import its file)"),
    ("A test in `project/tests` that asserts the current behavior", "A test that asserts the current behavior"),
    ("- Try boundary values: zero, a negative value, a fraction, a value past each limit, an empty value, and None.",
     "- Try boundary values: zero, a negative value, a fraction, a value past each limit, an empty value, `null`, `undefined` and `NaN`."),
    ("- Say how a refusal looks: the function raises, or it returns the input unchanged.",
     "- Say how a refusal looks: the function throws, or it returns the input unchanged."),
    ("A quiet return (None, an empty value, or a default)", "A quiet return (`null`, `undefined`, an empty value, or a default)"),
    ("the file `{info}/<id>_claim_<k>.py` defines `run()`, which shows the wrong result on this source",
     "the file `{info}/<id>_claim_<k>.ts` exports `run()`, which shows the wrong result on this source when hpflow runs it in the folder of `{file}` with vitest"),
    ("3. Write regression tests in the new file `{test_file}`:",
     "3. Write regression tests with vitest (`import {{ describe, expect, it }} from \"vitest\"`) in the new file `{test_file}`. Import the function from its file. If the function is not exported, add `export` to it, and say so in your report:"),
    ("Comments and docstrings in short plain sentences", "Comments and doc comments in short plain sentences"),
    ("conflicts with the docstring, the documentation", "conflicts with the doc comments, the documentation"),
    ("the docstrings, the comments", "the doc comments, the comments"),
]

# ---------------------------------------------------------------- Blood
#
# A target in a Blood file gets the Python brief with the parts below replaced (`lang.Blood.brief`).

# The script in the folder of a worker that runs one Blood repro (`python -m hpflow.blood repro`).
BLOOD_RUN = "run_repro.py"

RUN_FILE_BLOOD = ("a file `finding_<n>.blood` that defines `fn hpf_run() -> str` with no arguments (`run()` in this text is that function). hpflow puts the file beside `project/{file}`, in the namespace of that file, and calls `hpf_run()` from a `test` block under `provide {{ std.sys.Host }}`. So it can call the private functions and types of that namespace by their short names, and other items by their full names. When the file has more than one namespace, start your file with the `namespace` line that you need. `hpf_run()` calls the function on the input of your finding and returns a short `str` that shows the result (use `\"${{value}}\"`, or build the text from its fields). It names its services with `needs {{ ... }}`, and it has no `fails`: catch each failure with `try {{ ... }} catch {{ ... }}` and return its name. A trap (a failed `requires`, a bad index, an overflow) ends the run, and the result is then `trap: <code>`, for example `trap: bounds_check`: a call that traps by mistake is a finding, but a trap of your own code is not. hpflow builds it with `blood test`, so use only `std` and the packages that the package of the file has. The run starts in the folder of the package, in a copy that is not a git repository. When your finding is a failure that a setting, a file or a state causes, `hpf_run()` makes two calls and returns both results: `control: <result>` for the same call without that cause, then `case: <result>` with it. The control must succeed. When it fails too, the finding is not shown. `hpf_run()` must be deterministic: no real time, no random values, no network, no paths outside a `std.r#test.TempDir`.")

BLOOD_PARTS = [
    (RUN_FILE, RUN_FILE_BLOOD),
    ("the Python source of a tool", "the Blood source of a tool"),
    ("its docstring, its comments", "its doc comments, its contracts (`requires`, `ensures`), its comments"),
    ("a docstring, a comment", "a doc comment, a contract, a comment"),
    ("You can run Python on the project to check a finding, for example `cd project && python3 -c \"...\"`.",
     "You can run a repro to check a finding: write `finding_1.blood` with your file tool (the shell refuses a heredoc with braces), then run `python3 " + BLOOD_RUN + " FILE finding_1.blood` in your folder, where FILE is the path of the file of the function below `project/`. It runs `hpf_run()` as hpflow does, in a copy of `project/`, and prints the result or the errors of the compiler. The first run builds the whole package and can take minutes. The same command runs any other experiment of that form. `blood guide` and `blood guide std` show the language. hpflow builds and runs each `finding_<n>.blood` after your run."),
    ("(Python package, tests and documentation)", "(Blood packages, tests and documentation)"),
    ("For claim `k`, the file `claim_<k>.py` defines `run()`, which calls the function on the input of the claim",
     "For claim `k`, the file `claim_<k>.blood` defines `fn hpf_run() -> str` (`run()` in this text), which calls the function on the input of the claim. hpflow ran it from a `test` block in a file beside the file of the function, in its namespace, with `blood test`. A claim that names a cause needs a control: the same call without that cause succeeds. When the file has no control, run one yourself, and do not say `real` when the control fails too"),
    ("You can run a claim again: `cd project && python3 -c \"import sys; sys.path.insert(0, '{imp}'); exec(open('../claim_1.py').read()); print(run())\"`.",
     "You can run a claim again: `python3 " + BLOOD_RUN + " FILE claim_1.blood` in your folder prints its result, where FILE is the path of the file of the function below `project/`. The first run builds the whole package and can take minutes. For an experiment of your own (for example a control), write another file with `fn hpf_run() -> str` with your file tool, and run it in the same way."),
    ("Read the function, its docstring and comments, the documentation, the tests in `project/tests` that cover it",
     "Read the function, its doc comments, contracts and comments, the documentation, the tests that cover it (`test` blocks in the `*_tests.blood` and `tests.blood` files)"),
    ("A test in `project/tests` that asserts the current behavior", "A test that asserts the current behavior"),
    ("a value past each limit, an empty value, and None.", "a value past each limit, an empty value, and `.None`."),
    ("- Say how a refusal looks: the function raises, or it returns the input unchanged.",
     "- Say how a refusal looks: the function fails (`fails`), traps on its contract, or returns the input unchanged."),
    ("A quiet return (None, an empty value, or a default)", "A quiet return (`.None`, an empty value, or a default)"),
    ("the file `{info}/<id>_claim_<k>.py` defines `run()`, which shows the wrong result on this source",
     "the file `{info}/<id>_claim_<k>.blood` defines `fn hpf_run() -> str`, which shows the wrong result on this source when hpflow calls it from a test beside `{file}`"),
    ("3. Write regression tests in the new file `{test_file}`:",
     "3. Write regression tests as `test` blocks in the new file `{test_file}`. Start it with the `namespace` line of `{file}`, so the tests can call its private functions:"),
    ("Comments and docstrings in short plain sentences", "Comments and doc comments in short plain sentences"),
    ("conflicts with the docstring, the documentation", "conflicts with the doc comments, the documentation"),
    ("the docstrings, the comments", "the doc comments, the comments"),
]
