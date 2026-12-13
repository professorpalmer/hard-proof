"""The command line of hpflow. Each command prints one JSON report."""
from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from . import adapters, briefs, ledger, mutation, outside
from . import commands as c
from .common import DEFAULT_CONCURRENCY, StepError, UsageError, read_json
from .direct import DirectRunner, check_template
from .runner import Runner


class Parser(argparse.ArgumentParser):
    def error(self, message: str) -> None:  # type: ignore[override]
        raise UsageError(message)


def add_common(p: argparse.ArgumentParser) -> None:
    p.add_argument("--out", required=True, help="the audit folder")
    p.add_argument("--redo", action="store_true", help="run the workers again, also when a result is stored")
    p.add_argument("--user-settings", dest="lean", action="store_false", default=True,
                   help="give each worker the settings, rules, MCP servers and skills of the user (Claude Code), or "
                        "the Codex home of the user (Codex); the default is a lean worker with none of them")
    p.add_argument("--concurrency", type=int, default=DEFAULT_CONCURRENCY,
                   help=f"the most workers that run at one time (default {DEFAULT_CONCURRENCY})")


MODEL_HELP = ("a short Claude Code name (haiku, sonnet, opus) with the default adapter, or a model name that the "
              "agent tool knows")


def add_adapter(p: argparse.ArgumentParser) -> None:
    p.add_argument("--adapter", choices=list(adapters.ADAPTERS),
                   help="the agent tool of the workers: claude-code (the claude command), codex (the codex command), or "
                        "command (any tool, with --agent-cmd). The option becomes the adapter of the audit folder. "
                        f"Default: the adapter of the audit folder, else {adapters.DEFAULT_ADAPTER}")
    p.add_argument("--agent-cmd", help="the command line of --adapter command, with the placeholders {model}, {folder} "
                                       "and {prompt_file}. The task text is also on its standard input. It is stored "
                                       "in the audit folder like --adapter")
    p.add_argument("--effort", choices=list(adapters.EFFORTS), default=adapters.DEFAULT_EFFORT,
                   help=f"the reasoning effort of claude-code and codex workers (default {adapters.DEFAULT_EFFORT})")


def add_init(p: argparse.ArgumentParser) -> None:
    p.add_argument("--repo", required=True)
    p.add_argument("--ref", required=True)
    p.add_argument("--import-root", help="the folder that holds the top-level package when it is not the repository "
                                         "root, for example src")
    p.add_argument("--paths", nargs="+", action="extend")
    p.add_argument("--python", help="the Python of the project: it runs each repro and the {python} of --test-cmd, and "
                                     "it is python3 in the shell of each worker, so it must import the dependencies "
                                     "of the project. Default: the stored Python of an earlier init of the same "
                                     "commit if it still runs, else .venv/bin/python of "
                                     "the repository (.venv\\Scripts\\python.exe on Windows), else the Python of hpflow")
    p.add_argument("--test-cmd", help="template with {python} and {tests}")


def add_findings(p: argparse.ArgumentParser) -> None:
    p.add_argument("--findings", nargs="+", action="extend", metavar="FILE",
                   help="files with the findings of another reviewer: a JSON list of {file, function or line, claim}, "
                        "or SARIF 2.1.0. A worker must show each claim with a repro before a verifier reads it")
    p.add_argument("--source", help="the name of the tool for a finding that does not give one")


def add_import(p: argparse.ArgumentParser) -> None:
    add_findings(p)
    p.add_argument("--model", help=f"the model of the worker that writes the repros (default sonnet on claude-code): {MODEL_HELP}")
    p.add_argument("--repro-timeout", type=positive_seconds, default=60)


def add_audit_targets(p: argparse.ArgumentParser) -> None:
    """The targets of `audit`. With `--findings`, an audit needs no target."""
    add_targets(p, required=False)


def add_targets(p: argparse.ArgumentParser, required: bool = True) -> None:
    g = p.add_mutually_exclusive_group(required=required)
    g.add_argument("--changed", metavar="A..B")
    g.add_argument("--function", nargs="+", action="extend", metavar="FILE:NAME", dest="functions")
    g.add_argument("--file", nargs="+", action="extend", metavar="FILE", dest="files")
    p.add_argument("--max-lines", type=positive_int, default=150)
    p.add_argument("--max", type=positive_int, dest="max_n")


def positive_seconds(text: str) -> float:
    """An argparse type for a time in seconds above 0."""
    try:
        n = float(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"invalid float value: {text!r}") from None
    if not n > 0 or n == float("inf"):
        raise argparse.ArgumentTypeError("must be a number of seconds above 0")
    return n


def positive_int(text: str) -> int:
    """An argparse type for a whole number of 1 or more."""
    try:
        n = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"invalid int value: {text!r}") from None
    if n < 1:
        raise argparse.ArgumentTypeError("must be 1 or more")
    return n


def add_redo_function(p: argparse.ArgumentParser) -> None:
    p.add_argument("--redo-function", nargs="+", action="extend", metavar="FILE:NAME", dest="redo_functions",
                   help="review these targets again, also when a review is stored: a repro that does not run on a fixed "
                        "commit gets a new one; then run `verify`")


def add_review(p: argparse.ArgumentParser) -> None:
    p.add_argument("--model", help=f"the reviewer model (default sonnet on claude-code): {MODEL_HELP}")
    p.add_argument("--shell", dest="shell", action="store_true", default=True)
    p.add_argument("--no-shell", dest="shell", action="store_false")
    p.add_argument("--passes", type=positive_int, default=1)
    p.add_argument("--repro-timeout", type=positive_seconds, default=60)
    p.add_argument("--group", choices=["function", "file"], default="function",
                   help="one reviewer and verifier session for each function (default), or for the functions of each file. "
                        "The file form costs less and found fewer bugs in our test")
    p.add_argument("--group-size", type=positive_int, default=6, help="the most functions of one file in one reviewer session")
    p.add_argument("--short-prompt", action="store_true",
                   help="Claude Code only: the reviewer gets a short system prompt and a line that tells it to read less. "
                        "In our test a review cost about 25 percent less and found 29 to 35 of 95 known bugs, "
                        "against 34 to 36 with the default prompt")


CHANGE_HELP = ("reviewer sessions that read the change as a whole, with the source before and after it: one lists what "
               "the change says about the product and looks for a behavior that the change lost, then one session "
               "for each statement tries to break it with a run")


def add_change(p: argparse.ArgumentParser) -> None:
    p.add_argument("--changed", metavar="A..B", required=True, help="the change; B must be the commit of the audit")
    p.add_argument("--model", help=f"the model of the change reviewer (default sonnet on claude-code): {MODEL_HELP}")
    p.add_argument("--passes", type=positive_int, default=1)
    p.add_argument("--repro-timeout", type=positive_seconds, default=60)
    add_max_promises(p)


def whole_number(text: str) -> int:
    """An argparse type for a whole number of 0 or more."""
    try:
        n = int(text)
    except ValueError:
        raise argparse.ArgumentTypeError(f"invalid int value: {text!r}") from None
    if n < 0:
        raise argparse.ArgumentTypeError("must be 0 or more")
    return n


def add_max_promises(p: argparse.ArgumentParser) -> None:
    p.add_argument("--max-promises", type=whole_number, default=briefs.PROMISES,
                   help=f"the most statements of the change that get a session of their own (default {briefs.PROMISES}); "
                        "0: only the first session, which looks for a behavior that the change lost")


def add_audit_change(p: argparse.ArgumentParser) -> None:
    p.add_argument("--change-review", action="store_true", help=f"with --changed: {CHANGE_HELP}")
    p.add_argument("--change-model", help="the model of the change reviewer (default: the reviewer model)")
    add_max_promises(p)


def add_verify_group(p: argparse.ArgumentParser) -> None:
    p.add_argument("--group", choices=["file", "function"], help="default: the grouping of the stored review")


def add_verify(p: argparse.ArgumentParser) -> None:
    p.add_argument("--models", nargs="+", action="extend", help=f"two verifier models or more (default sonnet opus on claude-code), "
                                                f"the first runs first: {MODEL_HELP}")
    p.add_argument("--all-verifiers", dest="staged", action="store_false", default=True,
                   help="run each verifier for each group; the default runs the later verifiers only where the first says real")


def add_fix(p: argparse.ArgumentParser) -> None:
    p.add_argument("--base")
    p.add_argument("--only", nargs="+", action="extend")
    p.add_argument("--model", dest="fix_model", help=f"the fix model (default opus on claude-code): {MODEL_HELP}")
    p.add_argument("--judge-model", help=f"the judge model (default sonnet on claude-code): {MODEL_HELP}")
    p.add_argument("--rules", help="the rules of the repository for the fix worker and the judge")
    p.add_argument("--mutants", type=whole_number, default=mutation.DEFAULT_LIMIT,
                   help="the most mutants of each fixed function for the mutation check of the regression test "
                        f"(default {mutation.DEFAULT_LIMIT}); 0: no red run on the old code and no mutation check")
    p.add_argument("--seed", type=whole_number, default=mutation.DEFAULT_SEED,
                   help=f"the seed of the sample of mutants (default {mutation.DEFAULT_SEED})")
    p.add_argument("--mutant-timeout", type=positive_seconds, default=mutation.DEFAULT_TIMEOUT,
                   help=f"the time limit of one test run on a mutant (default {mutation.DEFAULT_TIMEOUT:g} s); a "
                        "timeout counts as a kill")


def build_ledger_parser(sub: Any) -> None:
    p = sub.add_parser("ledger", help="the regression ledger of a repository")
    actions = p.add_subparsers(dest="action", parser_class=Parser)
    for name in ("status", "run"):
        a = actions.add_parser(name)
        a.add_argument("--repo", default=".", help="the repository that holds .hpflow/ledger.json (default: here)")
        if name == "run":
            a.add_argument("--stale", action="store_true", help="run only the rows that do not hold")
            a.add_argument("--python", help="the Python of {python} in the test commands (default: .venv of the "
                                            "repository, else the Python of hpflow)")
            a.add_argument("--timeout", type=positive_seconds, default=ledger.DEFAULT_TIMEOUT,
                           help=f"the time limit of one test run (default {ledger.DEFAULT_TIMEOUT:g} s)")


def run_ledger(args: argparse.Namespace) -> Dict[str, Any]:
    if getattr(args, "action", None) not in ("status", "run"):
        raise UsageError("give a ledger action: status or run")
    repo = Path(args.repo).expanduser().resolve()
    if not repo.is_dir():
        raise UsageError(f"the repository {repo} is not a folder")
    if args.action == "status":
        return ledger.cmd_status(repo)
    python = args.python
    if python and (os.sep in python or "/" in python):
        # The test runs in the repository, so a relative path of the caller must be absolute first.
        # Not resolve(): a venv Python is a link, and its target has no packages of the venv.
        python = os.path.abspath(os.path.expanduser(python))
    return ledger.cmd_run(repo, args.stale, python, args.timeout)


def add_waive(p: argparse.ArgumentParser) -> None:
    which = p.add_mutually_exclusive_group(required=True)
    which.add_argument("--bug", help="the id of a confirmed bug")
    which.add_argument("--skipped", metavar="FILE[:NAME]",
                       help="a row of `not_reviewed` of the gate: a file (for example code in a language that hpflow does "
                            "not read), or FILE:NAME for one function")
    p.add_argument("--reason", required=True, help="why the behavior stays as it is")
    p.add_argument("--by", help="who decided")


def add_gate(p: argparse.ArgumentParser) -> None:
    p.add_argument("--ref", help="the commit to check, for example the release candidate")
    p.add_argument("--repro-timeout", type=positive_seconds, default=60)
    p.add_argument("--allow-partial", action="store_true",
                   help="pass also when `targets` left code unreviewed (over --max, too long, does not parse, a language "
                        "that hpflow does not read). To accept one row, use `waive --skipped`")


def build_parser() -> Parser:
    parser = Parser(prog="hpflow", description="Take Python functions up the evidence ladder with agent workers.")
    sub = parser.add_subparsers(dest="command", parser_class=Parser)
    for name, adders in (("init", [add_init]), ("targets", [add_targets]), ("review", [add_adapter, add_review, add_redo_function]),
                         ("change", [add_adapter, add_change]),
                         ("import", [add_adapter, add_import]),
                         ("verify", [add_adapter, add_verify, add_verify_group]),
                         ("fix", [add_adapter, add_fix]),
                         ("status", []), ("waive", [add_waive]), ("gate", [add_gate]),
                         ("audit", [add_adapter, add_init, add_audit_targets, add_review, add_audit_change, add_findings,
                                    add_verify])):
        p = sub.add_parser(name)
        add_common(p)
        for add in adders:
            add(p)
    build_ledger_parser(sub)
    return parser


def read_group(ctx: c.Context, given: Optional[str]) -> str:
    """The grouping of the verify step: the option, else the grouping of the stored review, else `file`."""
    if given:
        return given
    review = c.read_json(ctx.out / "review.json") or {}
    return review.get("group") or "function"


def run_command(args: argparse.Namespace, ctx: c.Context) -> Dict[str, Any]:
    cmd = args.command
    if cmd == "init":
        return c.cmd_init(ctx, args.repo, args.ref, args.paths, args.python, args.test_cmd, args.import_root)
    if cmd == "targets":
        return c.cmd_targets(ctx, args.changed, args.functions, args.files, args.max_lines, args.max_n)
    if cmd == "review":
        if args.passes < 1:
            raise UsageError("--passes must be 1 or more")
        return c.cmd_review(ctx, args.model, args.shell, args.passes, args.repro_timeout, args.group, args.group_size,
                            args.short_prompt, args.redo_functions)
    if cmd == "change":
        return c.cmd_change(ctx, args.changed, args.model, args.repro_timeout, args.passes, args.max_promises)
    if cmd == "import":
        if not args.findings:
            raise UsageError("import needs --findings FILE")
        return c.cmd_import(ctx, args.findings, args.source, args.model, args.repro_timeout)
    if cmd == "verify":
        return c.cmd_verify(ctx, args.models, read_group(ctx, getattr(args, "group", None)), args.staged)
    if cmd == "fix":
        return c.cmd_fix(ctx, args.base, args.only, args.fix_model, args.judge_model, args.rules, args.mutants, args.seed,
                         args.mutant_timeout)
    if cmd == "status":
        return c.cmd_status(ctx)
    if cmd == "waive":
        if args.skipped is not None:
            return c.cmd_waive_skipped(ctx, args.skipped, args.reason, args.by)
        return c.cmd_waive(ctx, args.bug, args.reason, args.by)
    if cmd == "gate":
        return c.cmd_gate(ctx, args.ref, args.repro_timeout, args.allow_partial)
    if cmd == "audit":
        if args.passes < 1:
            raise UsageError("--passes must be 1 or more")
        # Check the models before init: a usage error must come before the workers of the review run.
        old = read_json(ctx.out / "audit.json") or {}
        adapter = args.adapter or old.get("adapter") or adapters.DEFAULT_ADAPTER
        template = args.agent_cmd or old.get("agent_cmd")
        adapters.check(adapter, template)
        if adapter == adapters.COMMAND:
            check_template(str(template))
        adapters.model_id(adapter, adapters.model_or_default(adapter, args.model, "sonnet", "--model"))
        if args.change_review and not args.changed:
            raise UsageError("--change-review needs --changed A..B: it reviews a change")
        if args.change_model:
            adapters.model_id(adapter, args.change_model)
        c.verifier_models(adapter, args.models)
        adapters.payload(adapter, shell=args.shell, lean=ctx.lean, agent_cmd=template)
        for name in args.findings or []:
            outside.read(Path(name).expanduser(), args.source)
        steps: List[Dict[str, Any]] = []
        calls: List[Callable[[], Dict[str, Any]]] = [
            lambda: c.cmd_init(ctx, args.repo, args.ref, args.paths, args.python, args.test_cmd, args.import_root)]
        if args.changed or args.functions or args.files:
            calls += [
                lambda: c.cmd_targets(ctx, args.changed, args.functions, args.files, args.max_lines, args.max_n),
                lambda: c.cmd_review(ctx, args.model, args.shell, args.passes, args.repro_timeout, args.group, args.group_size,
                                     args.short_prompt)]
        if args.change_review:
            calls.append(lambda: c.cmd_change(ctx, args.changed, args.change_model or args.model, args.repro_timeout,
                                               args.passes, args.max_promises))
        if args.findings:
            calls.append(lambda: c.cmd_import(ctx, args.findings, args.source, args.model, args.repro_timeout))
        calls.append(lambda: c.cmd_verify(ctx, args.models, args.group, args.staged))
        for call in calls:
            r = call()
            steps.append(r)
            if not r.get("ok"):
                break
        return {"command": "audit", "ok": all(s.get("ok") for s in steps) and len(steps) == len(calls), "steps": steps}
    raise UsageError("give a command: init, targets, review, change, import, verify, fix, audit, status, waive, gate or "
                     "ledger")


def main(argv: Optional[List[str]] = None, runner: Optional[Runner] = None) -> int:
    try:
        args = build_parser().parse_args(argv)
        if not args.command:
            raise UsageError("give a command: init, targets, review, change, import, verify, fix, audit, status, waive, "
                             "gate or ledger")
        if args.command == "ledger":
            # The ledger belongs to the repository, not to an audit folder.
            report = run_ledger(args)
            print(json.dumps(report, indent=1))
            return 0 if report.get("ok") else 1
        if args.command == "audit" and not (args.changed or args.functions or args.files or args.findings):
            raise UsageError("audit needs --changed, --function, --file or --findings")
        if args.concurrency < 1:
            raise UsageError("--concurrency must be 1 or more")
        out = Path(args.out).expanduser().resolve()
        runner = runner or DirectRunner(out / "graphs", concurrency=args.concurrency)
        ctx = c.Context(out, runner, redo=args.redo, concurrency=args.concurrency, lean=args.lean,
                        adapter=getattr(args, "adapter", None), agent_cmd=getattr(args, "agent_cmd", None),
                        effort=getattr(args, "effort", adapters.DEFAULT_EFFORT))
        report = run_command(args, ctx)
        code = 0 if report.get("ok") else 1
    except UsageError as e:
        report, code = {"ok": False, "usage_error": str(e)}, 2
    except StepError as e:
        report, code = {"ok": False, "error": str(e)}, 1
    print(json.dumps(report, indent=1))
    return code


if __name__ == "__main__":
    sys.exit(main())
