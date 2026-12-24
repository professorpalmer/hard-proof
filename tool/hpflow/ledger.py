"""The regression ledger: one row for each confirmed bug whose fix has a regression test.

The ledger is the JSON file `.hpflow/ledger.json` in the audited repository. A row keeps the hash of the source of the
fixed function. When that source changes, the row is `stale`: nobody ran its test on the new code. `hpf ledger run`
runs the test again. A pass makes the row `holds` with the new hash. A failure makes it `broken`.

Each operation is idempotent: the same input gives the same file.
"""
from __future__ import annotations

import json
import os
import re
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional

from .common import CommitTree, clean_text, git, run_group, shell_quote, venv_python, write_json
from .lang import function_source as lang_function_source, reads_tree, split_spec
from .mutation import output_digest, source_hash

LEDGER = ".hpflow/ledger.json"
VERSION = 1
STATES = ("holds", "stale", "broken")
DEFAULT_TIMEOUT = 600.0

Reader = Callable[[str], Optional[str]]


def now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def load(path: Path) -> Dict[str, Any]:
    """The ledger at `path`, read as `gate_check` reads it from a commit. A byte that is not UTF-8 becomes U+FFFD:
    one bad byte must not make the rows go away."""
    try:
        text: Optional[str] = path.read_bytes().decode("utf-8", errors="replace")
    except OSError:
        text = None
    return parse_text(text)


def parse_text(text: Optional[str]) -> Dict[str, Any]:
    """The ledger in `text`. A byte order mark at the start is not a part of the JSON, and a lone surrogate becomes
    U+FFFD. Text that is not a ledger is the empty ledger."""
    text = text[1:] if text and text.startswith("\ufeff") else text
    try:
        data = clean_text(json.loads(text)) if text else None
    except (ValueError, RecursionError):
        data = None
    if not isinstance(data, dict) or not isinstance(data.get("rows"), list):
        return {"version": VERSION, "rows": []}
    return data


def split_function(spec: str) -> List[str]:
    """`FILE:NAME` to [FILE, NAME]. The path of a file can have a colon, and a Rust name has `::` (see `split_spec`)."""
    parts = split_spec(spec)
    return list(parts) if parts else ["", spec]


def upsert(path: Path, rows: List[Dict[str, Any]]) -> int:
    """Put each row into the ledger at `path`, by its id. Returns the number of rows that changed. A row that is
    already there with the same content does not change the file."""
    data = load(path)
    by_id = {r.get("id"): i for i, r in enumerate(data["rows"]) if isinstance(r, dict)}
    changed = 0
    for row in rows:
        i = by_id.get(row["id"])
        if i is None:
            by_id[row["id"]] = len(data["rows"])
            data["rows"].append(row)
            changed += 1
        elif data["rows"][i] != row:
            data["rows"][i] = row
            changed += 1
    if changed or not path.exists():
        data["version"] = VERSION
        data["rows"].sort(key=lambda r: str(r.get("id")))
        write_json(path, data)
    return changed


def tree_reader(root: Path) -> Reader:
    def read(rel: str) -> Optional[str]:
        try:
            # A byte that is not UTF-8 becomes U+FFFD, as in `commit_reader`: the file is not gone.
            return (root / rel).read_bytes().decode("utf-8", errors="replace")
        except OSError:
            return None
    read.root = root  # type: ignore[attr-defined]
    return read


def file_at(repo: Path, commit: str, rel: str) -> Optional[str]:
    """The text of the file `rel` in the commit, or None. git follows the symbolic links, as a work tree does."""
    if "\n" in rel:  # The batch form has one name on each line.
        code, out = git(repo, "cat-file", "blob", f"{commit}:{rel}")
        return out if code == 0 else None
    code, out = git(repo, "cat-file", "--batch", "--follow-symlinks", stdin=f"{commit}:{rel}\n")
    head, _, rest = out.partition("\n")
    return rest[:-1] if code == 0 and re.fullmatch(r"[0-9a-f]+ blob \d+", head) else None


def commit_reader(repo: Path, commit: str) -> Reader:
    def read(rel: str) -> Optional[str]:
        out = file_at(repo, commit, rel)
        # `git` keeps a byte that is not UTF-8 as a surrogate escape. As in `tree_reader`, it becomes U+FFFD.
        return None if out is None else out.encode("utf-8", "surrogateescape").decode("utf-8", errors="replace")
    read.root = repo  # type: ignore[attr-defined]
    # The files of the commit, for a parse that reads the package of a file.
    read.tree = CommitTree(repo, commit)  # type: ignore[attr-defined]
    return read


def current_hash(row: Dict[str, Any], read: Reader) -> Optional[str]:
    file, name = split_function(str(row.get("function") or ""))
    text = read(file)
    nth = row.get("nth") if isinstance(row.get("nth"), int) and row.get("nth") > 0 else 1
    if text is not None and reads_tree(file) and getattr(read, "tree", None) is not None:
        return source_hash(lang_function_source(file, text, name, nth, read.tree.path()))  # type: ignore[attr-defined]
    # `root` of a reader: the folder whose installed tools parse the file (the `typescript` package).
    return source_hash(lang_function_source(file, text, name, nth, getattr(read, "root", None))) if text is not None else None


def effective(row: Dict[str, Any], read: Reader) -> Dict[str, Any]:
    """The state of a row on the source that `read` gives. A changed hash makes the row `stale`, also a row that was
    `broken`: the next run decides. A stored `broken` stays until a run passes."""
    now_hash = current_hash(row, read)
    out = {"id": row.get("id"), "function": row.get("function"), "test_command": row.get("test_command")}
    if now_hash != row.get("source_hash"):
        why = ("the function is gone" if now_hash is None
               else "the source of the function changed after the last run of its test")
        return dict(out, status="stale", reason=why, source_hash=now_hash, recorded_hash=row.get("source_hash"))
    if row.get("status") == "broken":
        return dict(out, status="broken", reason="the test failed on the last run", last_run=row.get("last_run"))
    return dict(out, status="holds", reason=None)


def states(data: Dict[str, Any], read: Reader) -> List[Dict[str, Any]]:
    return [effective(r, read) for r in data["rows"] if isinstance(r, dict)]


def summary(rows: List[Dict[str, Any]]) -> Dict[str, int]:
    return {s: sum(1 for r in rows if r["status"] == s) for s in STATES}


def cmd_status(repo: Path) -> Dict[str, Any]:
    data = load(repo / LEDGER)
    rows = states(data, tree_reader(repo))
    counts = summary(rows)
    return {"command": "ledger status", "ok": counts["stale"] == 0 and counts["broken"] == 0, "ledger": str(repo / LEDGER),
            "counts": counts, "rows": rows}


def default_python(repo: Path) -> str:
    found = venv_python(repo)
    return str(found) if found else sys.executable


def head_commit(repo: Path) -> Optional[str]:
    code, out = git(repo, "rev-parse", "HEAD")
    return out.strip() if code == 0 else None


def cmd_run(repo: Path, stale_only: bool, python: Optional[str], timeout: float = DEFAULT_TIMEOUT) -> Dict[str, Any]:
    """Run the test of each row (with `stale_only`: of each row that does not hold) in `repo`, and record the result."""
    path = repo / LEDGER
    data = load(path)
    read = tree_reader(repo)
    py = shell_quote(python or default_python(repo))
    commit = head_commit(repo)
    ran: List[Dict[str, Any]] = []
    for row in data["rows"]:
        if not isinstance(row, dict):
            continue
        state = effective(row, read)
        if stale_only and state["status"] == "holds":
            continue
        # `{hpflow_python}`: the Python of hpflow, for a command of hpflow itself (the test runner of TypeScript).
        command = str(row.get("test_command") or "").replace("{python}", py).replace(
            "{hpflow_python}", shell_quote(sys.executable))
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        code, out, err = run_group(command, repo, timeout, shell=True, env=env)
        passed = code == 0
        new_hash = current_hash(row, read)
        update: Dict[str, Any] = {"last_run": {"command": command, "exit_code": code, "timed_out": code is None,
                                               "output_digest": output_digest(out + err, repo)}, "commit": commit}
        if not passed:
            update["status"] = "broken"
        elif new_hash is not None:
            update["status"] = "holds"
        # A pass with the function gone keeps the stored status: the row is stale, not broken.
        if new_hash is not None:
            # The test ran on this source: a failure stays `broken` until the source changes or a run passes.
            update["source_hash"] = new_hash
        # The same result keeps the time of its first record, so a second run gives the same file.
        if any(row.get(k) != v for k, v in update.items()):
            row.update(update, checked_at=now())
        ran.append({"id": row["id"], "function": row.get("function"), "was": state["status"],
                    "status": effective(row, read)["status"],
                    "exit_code": code, "output_tail": (out + err)[-600:] if not passed else None})
    if ran and data != load(path):
        write_json(path, data)
    rows = states(data, read)
    counts = summary(rows)
    return {"command": "ledger run", "ok": counts["stale"] == 0 and counts["broken"] == 0, "ledger": str(path),
            "ran": ran, "counts": counts, "rows": rows}


def gate_check(read: Reader) -> Dict[str, Any]:
    """The rows of the ledger that `read` gives, for the gate. `failing` names each stale or broken row."""
    data = parse_text(read(LEDGER))
    rows = states(data, read)
    return {"counts": summary(rows), "failing": [r for r in rows if r["status"] != "holds"]}
