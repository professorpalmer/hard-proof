"""Rust for hpflow: the `fn` items of a file, the source of one, mutants, and the run of a repro with cargo.

A target is the same record as for Python (`function`, `start`, `end`, `nth`, `of`): see `commands.functions_of`.
The name of a function is its path in the file: `f`, `Shell::act` (a method of `impl Shell`), `<Shell as View>::draw`
(a method of `impl View for Shell`), `ui::paint` (a function of `mod ui { ... }`), `Trait::provided` (a default
method of a trait). The lines go from the first attribute or outer doc comment to the closing brace.

A function inside the body of another function is a part of the outer one, as in Python. A function without a body
(a trait method with no default, a function of an `extern` block) is no target. A function with a test attribute
(`#[test]`, `#[tokio::test]`, ...) or in an item with `#[cfg(test)]` is test code (`test: True`).

The parse is a lexer and a brace matcher, not a Rust parser. Code that a macro writes is not seen, and the body of a
macro call or a `macro_rules!` is skipped as one block.
"""
from __future__ import annotations

import json
import os
import random
import re
import sys
import tempfile
from pathlib import Path, PurePosixPath
from typing import Any, Dict, List, Optional, Tuple

from .common import clean_text, digest, read_json, run_group, snippet_env

# Tokens: (kind, text, line, start offset, end offset). Kinds: "id", "lifetime", "punct", "lit", "doc".
Token = Tuple[str, str, int, int, int]

# Operators of more than one character that the lexer keeps whole. `>>` and `<<` are not here: a generic list
# closes with `>>`, and the angle count of an impl header needs each `>`.
OPERATORS = ("::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "..=", "...", "..")


class RustSyntaxError(ValueError):
    pass


def _ident_char(c: str) -> bool:
    """A character that can continue an identifier: a letter, a digit, a combining mark or a connector (Rust takes
    XID_Continue, as Python does). A decomposed accent (`e` + U+0301) and a middle dot are then parts of the name."""
    return c.isalnum() or c == "_" or (c > "\x7f" and ("a" + c).isidentifier())


def lex(source: str) -> List[Token]:
    """The tokens of Rust source. Comments go away, except outer doc comments (`///`, `/** */`), which are "doc"
    tokens. A line is a line of git: only "\\n" ends one. RustSyntaxError for an unterminated string or comment."""
    text = source[1:] if source.startswith("﻿") else source
    shift = len(source) - len(text)
    out: List[Token] = []
    i, n, line = 0, len(text), 1

    def at(k: int) -> str:
        return text[k] if k < n else ""

    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
            continue
        if c.isspace():
            i += 1
            continue
        start, start_line = i, line
        if c == "/" and at(i + 1) == "/":
            end = text.find("\n", i)
            end = n if end < 0 else end
            body = text[i:end]
            if body.startswith("///") and not body.startswith("////"):
                out.append(("doc", body, start_line, start + shift, end + shift))
            i = end
            continue
        if c == "/" and at(i + 1) == "*":
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if depth:
                raise RustSyntaxError(f"unterminated block comment at line {start_line}")
            body = text[i:j]
            line += body.count("\n")
            if body.startswith("/**") and not body.startswith("/***") and body != "/**/":
                out.append(("doc", body, start_line, start + shift, j + shift))
            i = j
            continue
        # A raw string: r"..", r#".."#, br"..", cr#".."#. A raw identifier (r#type) is an identifier.
        m = re.match(r"(?:b|c)?r(#*)\"", text[i:i + 300]) if c in "bcr" else None
        if m and (i == 0 or not _ident_char(text[i - 1])):
            close = '"' + m.group(1)
            j = text.find(close, i + m.end())
            if j < 0:
                raise RustSyntaxError(f"unterminated raw string at line {start_line}")
            j += len(close)
            line += text.count("\n", i, j)
            out.append(("lit", text[i:j], start_line, start + shift, j + shift))
            i = j
            continue
        if c == '"' or (c in "bc" and at(i + 1) == '"' and (i == 0 or not _ident_char(text[i - 1]))):
            j = i + (1 if c == '"' else 2)
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise RustSyntaxError(f"unterminated string at line {start_line}")
            j += 1
            line += text.count("\n", i, j)
            out.append(("lit", text[i:j], start_line, start + shift, j + shift))
            i = j
            continue
        if c == "'" or (c == "b" and at(i + 1) == "'" and (i == 0 or not _ident_char(text[i - 1]))):
            q = i if c == "'" else i + 1
            # A char literal: '\n', '\u{1F600}', 'x'. A lifetime or a label: 'a, 'static.
            if at(q + 1) == "\\":
                j = q + 1
                while j < n and text[j] != "'":
                    j += 2 if text[j] == "\\" else 1
                j += 1
                out.append(("lit", text[i:j], start_line, start + shift, j + shift))
                i = j
                continue
            if at(q + 2) == "'" and at(q + 1) not in ("", "\n"):
                j = q + 3
                out.append(("lit", text[i:j], start_line, start + shift, j + shift))
                i = j
                continue
            j = q + 1
            while j < n and _ident_char(text[j]):
                j += 1
            out.append(("lifetime", text[i:j], start_line, start + shift, j + shift))
            i = j
            continue
        if c.isdigit():
            j = i + 1
            hexa = text.startswith(("0x", "0X"), i)
            while j < n and (_ident_char(text[j]) or (text[j] == "." and at(j + 1).isdigit())
                             or (text[j] in "+-" and not hexa and at(j + 1).isdigit()
                                 and re.fullmatch(r"[0-9][0-9_]*(\.[0-9_]*)?[eE]", text[i:j]))):
                j += 1
            out.append(("lit", text[i:j], start_line, start + shift, j + shift))
            i = j
            continue
        if _ident_char(c):
            j = i + 1
            if c == "r" and at(i + 1) == "#" and _ident_char(at(i + 2)):
                j = i + 2
            while j < n and _ident_char(text[j]):
                j += 1
            out.append(("id", text[i:j], start_line, start + shift, j + shift))
            i = j
            continue
        op = next((o for o in OPERATORS if text.startswith(o, i)), c)
        out.append(("punct", op, start_line, start + shift, i + len(op) + shift))
        i += len(op)
    return out


CLOSE = {"{": "}", "(": ")", "[": "]"}
# Keywords that a closure can follow (`move || x`, `return || x`): a `||` after one is no operator.
CLOSURE_LEAD = {"move", "return", "in", "else", "if", "match", "while", "let", "mut", "async", "break", "yield"}


def _match(toks: List[Token], i: int) -> int:
    """The index of the token that closes the bracket at `i`. RustSyntaxError when it does not close."""
    stack = [toks[i][1]]
    j = i + 1
    while j < len(toks):
        t = toks[j][1] if toks[j][0] == "punct" else ""
        if t in CLOSE:
            stack.append(t)
        elif t in ("}", ")", "]"):
            if CLOSE[stack[-1]] != t:
                raise RustSyntaxError(f"a {t!r} at line {toks[j][2]} closes a {stack[-1]!r}")
            stack.pop()
            if not stack:
                return j
        j += 1
    raise RustSyntaxError(f"the {toks[i][1]!r} at line {toks[i][2]} does not close")


def _is(t: Token, kind: str, text: str) -> bool:
    return t[0] == kind and t[1] == text


def _attr_text(toks: List[Token], i: int, j: int) -> str:
    return " ".join(t[1] for t in toks[i:j + 1])


def _needs_test(pred: str) -> bool:
    """True when the cfg predicate `pred` (no spaces) holds only in a test build: `test`, `all(.., test, ..)`, or
    `any(..)` with each part such. Not `testing`, not `not(test)`."""
    m = re.fullmatch(r"(all|any|not)\((.*)\)", pred)
    if not m:
        return pred == "test"
    parts, depth, cur = [], 0, ""
    for ch in m.group(2):
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
            continue
        depth += (ch == "(") - (ch == ")")
        cur += ch
    parts = [x for x in parts + [cur] if x]
    if m.group(1) == "all":
        return any(_needs_test(x) for x in parts)
    if m.group(1) == "any":
        return bool(parts) and all(_needs_test(x) for x in parts)
    return False


def _test_attr(attr: str) -> bool:
    """True for `#[test]`, `#[tokio::test]`, `#[cfg(test)]` and other attributes that mark test code. Not for
    `#[cfg(not(test))]` or `#[cfg(testing)]`."""
    body = attr.replace(" ", "")
    if re.match(r"^#\[(\w+::)*test(\(.*\))?\]$", body):
        return True
    m = re.fullmatch(r"#\[cfg\((.*)\)\]", body)
    return bool(m) and _needs_test(m.group(1))


def _as_written(t: Token, last: Optional[Token]) -> str:
    """The text of the token `t` in a part of a type name that is kept as written, after the token `last`. The
    tokens join with no space, so two words (`dyn Tr`, `A as Tr`, `&'a T`) get one space between them, and so does
    the keyword `as` after a type (`<Vec<T> as Tr>`)."""
    words = ("id", "lit", "lifetime")
    space = last is not None and ((last[0] in words and t[0] in words) or (t[0] == "id" and t[1] == "as"))
    return (" " if space else "") + t[1]


def _type_name(head: List[Token]) -> str:
    """The name of a type or trait in an impl header: its path, with no generic arguments, references, lifetimes
    or `dyn`."""
    parts: List[str] = []
    depth = braces = 0
    # The bracket depth of the length of an array type (`[u8; N - 1]`), from its `;`: 0 outside a length. Each
    # token of a length is a part of the name, as it is written, so two lengths give two names.
    length = 0
    # The angle depth of a qualified path (`<A as Tr>::X`): a `<` that follows no name and no `::` (a turbofish,
    # `Foo::<A>`) opens one, also after `mut` and `const` (`&mut <A as Tr>::X`). Its tokens name the type, so they are kept as they are written.
    qualified = 0
    prev: Optional[Token] = None
    for t in head:
        last, prev = prev, t
        if qualified or (depth == 0 and not length and _is(t, "punct", "<")
                         and not (last and ((last[0] == "id" and last[1] not in ("mut", "const"))
                                            or _is(last, "punct", ">") or _is(last, "punct", "::")))):
            qualified += 1 if _is(t, "punct", "<") else -1 if _is(t, "punct", ">") else 0
            parts.append(_as_written(t, last))
        elif length and depth == 0:
            if t[0] == "punct" and t[1] == "[":
                length += 1
            elif t[0] == "punct" and t[1] == "]":
                length -= 1
            parts.append(_as_written(t, last))
        elif depth == 0 and _is(t, "punct", ";") and parts.count("[") > parts.count("]"):
            parts.append(";")
            length = 1
        elif t[0] == "punct" and t[1] in ("{", "}"):
            # A const expression in braces (`B<{ A > B }>`, `[u8; {N}]`): its `<` and `>` are no brackets, and
            # outside the generic arguments its tokens are a part of the name, as they are written.
            braces += 1 if t[1] == "{" else -1
            if depth == 0:
                parts.append(t[1])
        elif braces:
            if depth == 0:
                parts.append(t[1])
        elif _is(t, "punct", "<"):
            depth += 1
        elif _is(t, "punct", ">"):
            depth -= 1
        elif depth == 0 and t[0] == "id" and t[1] not in ("dyn", "mut", "const", "unsafe", "impl", "for"):
            # `for` is the `for<'a>` of a higher-ranked bound.
            parts.append(t[1])
        elif depth == 0 and _is(t, "punct", "+") and parts and parts[-1] != " + ":
            parts.append(" + ")
        elif depth == 0 and t[0] == "lifetime" and parts and parts[-1] == " + ":
            # A lifetime bound (`dyn Tr + 'static`) is not a part of the name.
            parts.pop()
        elif depth == 0 and t[0] == "lit":
            # The length of an array type (`[u8; 4]`).
            parts.append(t[1])
        elif depth == 0 and _is(t, "punct", "::") and parts:
            parts.append("::")
        elif depth == 0 and t[0] == "punct" and t[1] in ("(", ")", "[", "]", ",", ";"):
            parts.append(t[1])
    # Two words of the name (`extern fn`, `extern "C" fn`) get one space between them.
    name = ""
    for part in parts:
        name += (" " if re.search(r"[\w\"']$", name) and re.match(r"[\w\"]", part) else "") + part
    return re.sub(r"::(?=::)", "", name).strip(":").strip(" +") or "impl"


def _impl_name(toks: List[Token], i: int, brace: int) -> str:
    """The prefix of the methods of the impl whose `impl` token is `i` and whose body starts at `brace`."""
    j = i + 1
    # A `<` or `>` in braces (`Tr<{ N > 1 }>`) is a part of a const expression, not a bracket.
    if j < brace and _is(toks[j], "punct", "<"):
        depth = braces = 0
        while j < brace:
            if toks[j][0] == "punct" and toks[j][1] in ("{", "}"):
                braces += 1 if toks[j][1] == "{" else -1
            elif braces:
                pass
            elif _is(toks[j], "punct", "<"):
                depth += 1
            elif _is(toks[j], "punct", ">"):
                depth -= 1
                if depth == 0:
                    j += 1
                    break
            j += 1
    head = toks[j:brace]
    where = next((k for k, t in enumerate(head) if _is(t, "id", "where")), len(head))
    head = head[:where]
    depth = braces = 0
    for k, t in enumerate(head):
        if t[0] == "punct" and t[1] in ("{", "}"):
            braces += 1 if t[1] == "{" else -1
        elif braces:
            pass
        elif _is(t, "punct", "<"):
            depth += 1
        elif _is(t, "punct", ">"):
            depth -= 1
        elif depth == 0 and _is(t, "id", "for") and k > 0 and not (
                k + 2 < len(head) and _is(head[k + 1], "punct", "<") and head[k + 2][0] == "lifetime"):
            # A `for<'a>` is a higher-ranked bound (`impl dyn for<'a> Fn(&'a u8)`), not the `for` of a trait impl.
            trait = [x for x in head[:k] if not _is(x, "punct", "!")]
            return f"<{_type_name(head[k + 1:])} as {_type_name(trait)}>"
    return _type_name(head)


def _items(toks: List[Token], lo: int, hi: int, prefix: str, test: bool, out: List[Dict[str, Any]]) -> None:
    """Find the fn items in toks[lo:hi], at item level of a file, a module, an impl or a trait."""
    i = lo
    # The line and the offset of the first token of the item (its first doc comment or attribute).
    first: Optional[int] = None
    first_at = 0
    attrs_test = False
    while i < hi:
        t = toks[i]
        if first is None:
            first, first_at = t[2], t[3]
        if t[0] == "doc":
            i += 1
            continue
        if _is(t, "punct", "#"):
            inner = i + 1 < hi and _is(toks[i + 1], "punct", "!")
            k = i + (2 if inner else 1)
            if k < hi and _is(toks[k], "punct", "["):
                end = _match(toks, k)
                attr = _attr_text(toks, i, end)
                if inner:
                    # An inner attribute (`#![cfg(test)]`) is about the item that holds it.
                    test = test or _test_attr(attr.replace("#!", "#", 1).replace("# !", "#", 1))
                    first = None
                else:
                    attrs_test = attrs_test or _test_attr(attr)
                i = end + 1
                continue
        if t[0] == "id" and t[1] == "macro_rules" and i + 1 < hi and _is(toks[i + 1], "punct", "!"):
            # macro_rules! name { ... } or ( ... );
            j = i + 2
            while j < hi and not (toks[j][0] == "punct" and toks[j][1] in CLOSE):
                j += 1
            # With no bracket after the name the rest of the range is the broken macro: stop, do not loop on it.
            i = _match(toks, j) + 1 if j < hi else hi
            first, attrs_test = None, False
            continue
        if t[0] == "id" and t[1] in ("fn", "mod", "impl", "trait"):
            kind = t[1]
            # The body: the first `{` outside parentheses, brackets and generic arguments (`B<{ N }>` is a const
            # argument), or a `;` (no body).
            j, angle = i + 1, 0
            while j < hi:
                x = toks[j]
                if x[0] == "punct" and (x[1] in ("(", "[") or (x[1] == "{" and angle > 0)):
                    j = _match(toks, j) + 1
                    continue
                if _is(x, "punct", "<"):
                    angle += 1
                elif _is(x, "punct", ">") and angle > 0:
                    angle -= 1
                elif x[0] == "punct" and x[1] in ("{", ";"):
                    break
                j += 1
            if j >= hi or toks[j][1] == ";":
                i = j + 1
                first, attrs_test = None, False
                continue
            end = _match(toks, j)
            name_tok = toks[i + 1] if i + 1 < hi else None
            is_test = test or attrs_test
            if kind == "fn" and name_tok and name_tok[0] == "id":
                name = name_tok[1][2:] if name_tok[1].startswith("r#") else name_tok[1]
                # `at`, `body`, `to`: the offsets of the item, of its `{` and after its `}`. Two items can share
                # a line, so the source of a function and its mutants come from the offsets.
                out.append({"function": prefix + name, "start": first if first is not None else t[2],
                            "end": toks[end][2], "test": is_test, "at": first_at if first is not None else t[3],
                            "body": toks[j][3], "to": toks[end][4]})
            elif kind == "mod" and name_tok and name_tok[0] == "id":
                _items(toks, j + 1, end, prefix + name_tok[1] + "::", is_test, out)
            elif kind == "trait" and name_tok and name_tok[0] == "id":
                _items(toks, j + 1, end, prefix + name_tok[1] + "::", is_test, out)
            elif kind == "impl":
                _items(toks, j + 1, end, prefix + _impl_name(toks, i, j) + "::", is_test, out)
            i = end + 1
            first, attrs_test = None, False
            continue
        if t[0] == "punct" and t[1] in CLOSE:
            # Any other block at item level: a struct, an enum, a const value, an extern block, a macro call.
            i = _match(toks, i) + 1
            if t[1] == "{":
                first, attrs_test = None, False
            continue
        if t[0] == "punct" and t[1] in ("}", ")", "]"):
            # A closing bracket at item level closes nothing: a stray `}` of a bad merge.
            raise RustSyntaxError(f"a {t[1]!r} at line {t[2]} closes nothing")
        if _is(t, "punct", ";"):
            first, attrs_test = None, False
        i += 1


def functions_of(source: str) -> List[Dict[str, Any]]:
    """The fn items of a Rust file, as `commands.functions_of` gives them for Python, plus `test`. [] when the file
    does not lex or its brackets do not match."""
    try:
        toks = lex(source)
        out: List[Dict[str, Any]] = []
        _items(toks, 0, len(toks), "", False, out)
    except (RustSyntaxError, RecursionError):
        return []
    out.sort(key=lambda fn: fn["start"])
    count: Dict[str, int] = {}
    for fn in out:
        count[fn["function"]] = count.get(fn["function"], 0) + 1
        fn["nth"] = count[fn["function"]]
    for fn in out:
        fn["of"] = count[fn["function"]]
    return out


def parses(source: str) -> bool:
    """True when the file lexes and each bracket closes."""
    try:
        toks = lex(source)
        _items(toks, 0, len(toks), "", False, [])
        return True
    except (RustSyntaxError, RecursionError):
        return False


def find(source: str, name: str, nth: int = 1) -> Optional[Dict[str, Any]]:
    fns = [f for f in functions_of(source) if f["function"] == name]
    return fns[nth - 1] if 0 < nth <= len(fns) else None


def function_source(source: str, name: str, nth: int = 1) -> Optional[str]:
    """The text of definition `nth` of `name`, from its first attribute to its closing brace, with plain line ends.
    None when the file has no such definition."""
    fn = find(source, name, nth)
    if fn is None:
        return None
    return source[fn["at"]:fn["to"]].replace("\r\n", "\n") + "\n"


# ---------------------------------------------------------------- mutants

# Each edit of one operator token. A binary operator needs a space on each side, as rustfmt writes it: then `<` and
# `>` of a generic list (`Vec<u8>`) and a unary `-` or `&` are not taken.
SWAPS = {"==": ["!="], "!=": ["=="], "<": ["<=", ">="], "<=": ["<", ">"], ">": [">=", "<="], ">=": [">", "<"],
         "&&": ["||"], "||": ["&&"], "+": ["-"], "-": ["+"], "*": ["/"], "/": ["*"], "+=": ["-="], "-=": ["+="]}
WORDS = {"true": "false", "false": "true"}


def _body_tokens(source: str, fn: Dict[str, Any]) -> List[Token]:
    """The tokens of the body of the function `fn`, between its `{` and its `}`."""
    return [t for t in lex(source) if fn["body"] < t[3] and t[4] < fn["to"]]


def mutant_files(source: str, name: str, limit: int, seed: int, nth: int = 1) -> Tuple[List[Dict[str, Any]], int]:
    """The mutants of the function `name`: (mutants, number of sites), as `mutation.mutant_files` gives them. Each
    mutant has `desc` and `source` (the whole new file). A mutant that does not compile is found when the test
    builds (see `kill_check`)."""
    fn = find(source, name, nth)
    if fn is None:
        raise ValueError(f"no function {name}" + (f" (definition {nth})" if nth != 1 else ""))
    sites: List[Tuple[int, int, str, str]] = []
    body = list(_body_tokens(source, fn))
    for i, t in enumerate(body):
        kind, text, line, a, b = t
        # A binary operator follows an operand. The `||` of a closure with no parameters follows `(`, `,`, `=`, ...
        prev = body[i - 1] if i > 0 else None
        after_operand = prev is not None and (
            (prev[0] in ("id", "lit") and prev[1] not in CLOSURE_LEAD) or prev[1] in (")", "]", "}", "?"))
        if text == "||" and not after_operand:
            continue
        if kind == "punct" and text in SWAPS and source[a - 1:a] == " " and source[b:b + 1] in (" ", "\n", "\r"):
            sites += [(a, b, text, new) for new in SWAPS[text]]
        elif kind == "id" and text in WORDS:
            sites.append((a, b, text, WORDS[text]))
        elif kind == "lit" and re.fullmatch(r"[0-9]+", text):
            sites.append((a, b, text, "1" if text == "0" else "0"))
    rng = random.Random(seed)
    chosen = sites if len(sites) <= limit else rng.sample(sites, limit)
    chosen.sort()
    out = []
    for a, b, old, new in chosen:
        line = source.count("\n", 0, a) + 1
        out.append({"desc": f"line {line}: {old} -> {new}", "source": source[:a] + new + source[b:]})
    return out, len(sites)


# ---------------------------------------------------------------- crates and cargo

# The build of a test binary can take long the first time (each dependency). The run of a repro has its own limit.
BUILD_TIMEOUT = float(os.environ.get("HPFLOW_CARGO_TIMEOUT") or 3600)
# The exit code of `cargo_test` when the test binary did not build: for the mutation check that is an invalid mutant.
BUILD_FAILED = 86
# The most mutants of one Rust function: each mutant is a new build of the crate.
MUTANT_LIMIT = 8
# The exit code of `cargo_test` when no test ran (the filter named no test). pytest gives 5 for the same case.
NO_TESTS = 5
# The name of the module that holds a repro, and of the test in it.
REPRO_TEST = "hpf_repro"


def toml_without_comments(text: str) -> str:
    """`text` (TOML) with its comments removed and each multi-line string written as one basic string with the same
    value, so that each line holds at most one statement. Single-line strings stay as written: a `#` in them is no
    comment."""
    out: List[str] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith('"""', i) or text.startswith("'''", i):
            quote = text[i:i + 3]
            j = i + 3
            while j < n and not text.startswith(quote, j):
                j += 2 if quote == '"""' and text[j] == "\\" else 1
            # A closing quote can have one or two quotes of the string before it (`""""`).
            close = j
            while close + 3 < n and text[close + 3] == quote[0]:
                close += 1
            body = text[i + 3:close]
            # A newline right after the opening quotes is not part of the value.
            body = body[2:] if body.startswith("\r\n") else body[1:] if body.startswith("\n") else body
            value = toml_basic(body, multiline=True) if quote == '"""' else body
            out.append(json.dumps(value, ensure_ascii=False))
            i = close + 3
        elif c in "\"'":
            j = i + 1
            while j < n and text[j] != c and text[j] != "\n":
                j += 2 if c == '"' and text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif c == "#":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


_TOML_KEY_PART = re.compile(r"""[ \t]*(?:([A-Za-z0-9_-]+)|"((?:[^"\\\n]|\\.)*)"|'([^'\n]*)')[ \t]*""")
_TOML_STRING = re.compile(r"""[ \t]*(?:"((?:[^"\\\n]|\\.)*)"|'([^'\n]*)')""")
_TOML_ESCAPE = re.compile(r"\\(?:([btnfre\"\\])|x([0-9A-Fa-f]{2})|u([0-9A-Fa-f]{4})|U([0-9A-Fa-f]{8}))")
# A backslash at the end of a line of a multi-line basic string removes the line end and the blanks after it.
_TOML_LINE_END = re.compile(r"\\[ \t]*\r?\n[ \t\r\n]*")
_TOML_SIMPLE = {"b": "\b", "t": "\t", "n": "\n", "f": "\f", "r": "\r", "e": "\x1b", '"': '"', "\\": "\\"}


def toml_key(text: str, i: int) -> Tuple[Optional[List[str]], int]:
    """The parts of the dotted key at `text[i:]` (`a."b".c`) and the index after it, or (None, i)."""
    start, parts = i, []
    while True:
        m = _TOML_KEY_PART.match(text, i)
        if not m or m.end() == i:
            return None, start
        if m.group(1) is not None:
            parts.append(m.group(1))
        elif m.group(2) is not None:
            parts.append(toml_basic(m.group(2)))
        else:
            parts.append(m.group(3))
        i = m.end()
        if i < len(text) and text[i] == ".":
            i += 1
            continue
        return parts, i


def toml_basic(raw: str, multiline: bool = False) -> str:
    """The value of the inside of a TOML basic string: its escapes decoded. An escape of a code point that is no
    Unicode scalar value (a surrogate, or above U+10FFFF) stays as written."""
    def one(m: "re.Match[str]") -> str:
        if m.group(1):
            return _TOML_SIMPLE[m.group(1)]
        code = int(m.group(2) or m.group(3) or m.group(4), 16)
        return chr(code) if code <= 0x10FFFF and not 0xD800 <= code <= 0xDFFF else m.group(0)
    pattern = _TOML_ESCAPE
    if multiline:
        # One pass, so the backslash of an escaped backslash (`\\` at a line end) does not join the lines.
        pattern = re.compile(_TOML_LINE_END.pattern + "|" + _TOML_ESCAPE.pattern)
        return pattern.sub(lambda m: "" if m.group(0).startswith("\\") and m.lastindex is None else one(m), raw)
    return pattern.sub(one, raw)


def toml_string(text: str, i: int) -> Optional[str]:
    """The value of the string at `text[i:]`, or None."""
    m = _TOML_STRING.match(text, i)
    if not m:
        return None
    return toml_basic(m.group(1)) if m.group(1) is not None else m.group(2)


def toml_value_end(text: str, i: int) -> int:
    """The index after the value at `text[i:]`: a string, an array or an inline table (to its closing bracket, over
    lines), or a bare value (a number, a boolean, a date) to the next `,`, `]`, `}` or line end."""
    n = len(text)
    while i < n and text[i] in " \t":
        i += 1
    if i < n and text[i] in "\"'":
        m = _TOML_STRING.match(text, i)
        return m.end() if m else n
    if i < n and text[i] in "[{":
        depth = 0
        while i < n:
            c = text[i]
            if c in "\"'":
                m = _TOML_STRING.match(text, i)
                i = m.end() if m else n
                continue
            if c in "[{":
                depth += 1
            elif c in "]}":
                depth -= 1
                if depth == 0:
                    return i + 1
            i += 1
        return n
    while i < n and text[i] not in ",]}\n":
        i += 1
    return i


def toml_inline_name(text: str, i: int) -> Optional[str]:
    """The `name` of the inline table at `text[i:]` (`{ version = "1", name = "x" }`), or None."""
    i = text.index("{", i) + 1
    while True:
        while i < len(text) and text[i] in " \t\r\n,":
            i += 1
        if i >= len(text) or text[i] == "}":
            return None
        parts, end = toml_key(text, i)
        if parts is None or not text.startswith("=", end):
            return None
        if parts == ["name"]:
            return toml_string(text, end + 1)
        i = toml_value_end(text, end + 1)


def package_name(manifest: str) -> Optional[str]:
    """The `name` of the `package` table of a Cargo.toml, or None (a workspace root with no package). The table can
    be a header (`[package]`), a dotted key (`package.name = ...`) or an inline table (`package = { name = ... }`),
    and each key can be quoted. Each value is read to its end, so a line of a multi-line array is no header."""
    text = toml_without_comments(manifest)
    if text.startswith("\ufeff"):
        # A byte order mark at the start: cargo accepts the file with it.
        text = text[1:]
    table: List[str] = []
    i, n = 0, len(text)
    while i < n:
        while i < n and text[i] in " \t\r\n":
            i += 1
        if i >= n:
            break
        if text[i] == "[":
            array = text.startswith("[[", i)
            parts, _ = toml_key(text, i + (2 if array else 1))
            table = ["[[]]"] if array else (parts or [])
            i = text.find("\n", i)
            i = n if i < 0 else i
            continue
        parts, end = toml_key(text, i)
        if parts is None or not text.startswith("=", end):
            i = text.find("\n", i)
            i = n if i < 0 else i
            continue
        key = table + parts
        if key == ["package", "name"]:
            return toml_string(text, end + 1)
        if key == ["package"] and text[end + 1:].lstrip(" \t").startswith("{"):
            return toml_inline_name(text, end + 1)
        i = toml_value_end(text, end + 1)
    return None


def no_crate(tree: Path, file: str) -> Optional[str]:
    """Why no repro can run for a function of `file` in `tree`: no crate holds it. None when one does."""
    return None if crate_of(tree, file) is not None else f"no crate (Cargo.toml with [package]) holds {file}"


def crate_of(tree: Path, file: str) -> Optional[Tuple[str, Path]]:
    """The package name and folder of the crate that holds `file` (a path below `tree`): the nearest folder above it
    with a Cargo.toml that has a `[package]`. None when there is no such folder in the tree."""
    here = (tree / file).parent
    while True:
        manifest = here / "Cargo.toml"
        if manifest.is_file():
            try:
                name = package_name(manifest.read_text(encoding="utf-8", errors="replace"))
            except OSError:
                name = None
            if name:
                return name, here
        if here == tree or tree not in here.parents:
            return None
        here = here.parent


def target_args(crate_dir: Path, file: str, tree: Path) -> List[str]:
    """The cargo options that select the compile target of `file`: the library, the binary of `src/main.rs` or of
    `src/bin/<name>`, or each binary when the crate has no library."""
    rel = PurePosixPath((tree / file).relative_to(crate_dir).as_posix())
    if rel.parts[:2] == ("src", "bin") and len(rel.parts) >= 3:
        # `src/bin/name.rs`, or a folder `src/bin/name/` (whose name can hold a dot).
        return ["--bin", PurePosixPath(rel.parts[2]).stem if len(rel.parts) == 3 else rel.parts[2]]
    if rel == PurePosixPath("src/main.rs"):
        return ["--bins"]
    manifest = (crate_dir / "Cargo.toml").read_text(encoding="utf-8", errors="replace")
    if (crate_dir / "src" / "lib.rs").is_file() or re.search(r"^\s*\[\s*lib\s*\]", manifest, re.M):
        return ["--lib"]
    return ["--bins"]


def cargo_env(target_dir: Path, base: Optional[Dict[str, str]] = None) -> Dict[str, str]:
    """The environment of a cargo build: the one of the user (its build scripts can need a variable, such as the path
    of a prebuilt library), with a target folder of its own. A shared build folder of the user is not used: cargo
    gives a workspace crate the same hash at each path, so a build of another tree can take its crates as fresh."""
    env = dict(os.environ if base is None else base)
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["CARGO_BUILD_BUILD_DIR"] = str(target_dir)
    return env


def has_lock_file(tree: Path, crate_dir: Path) -> bool:
    """True when the crate folder or a folder above it in `tree` (its workspace root) has a Cargo.lock."""
    here = crate_dir
    while True:
        if (here / "Cargo.lock").is_file():
            return True
        if here == tree or tree not in here.parents:
            return False
        here = here.parent


def build_tests(tree: Path, crate: str, args: List[str], target_dir: Path, timeout: float = BUILD_TIMEOUT,
                crate_dir: Optional[Path] = None) -> Tuple[Optional[List[str]], str]:
    """Build the test binaries of one target of a crate. (paths of the test executables, compiler messages), or
    (None, the messages) when the build fails."""
    # `--locked` keeps the lock file of the tree as it is. A crate with no lock file gets one from cargo.
    locked = ["--locked"] if has_lock_file(tree, crate_dir or tree) else []
    cmd = ["cargo", "test", "-p", crate, *args, "--no-run", *locked, "--message-format=json-diagnostic-short"]
    sync_times(tree, target_dir)
    # From the crate folder: cargo finds the manifest of the crate, or its workspace, above the folder it runs in. The
    # root of the tree can have no Cargo.toml (a crate in a folder of a repository in another language).
    code, out, err = run_group(cmd, crate_dir or tree, timeout, env=cargo_env(target_dir))
    exes, messages = [], []
    for line in out.splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        if msg.get("reason") == "compiler-artifact" and (msg.get("profile") or {}).get("test") and msg.get("executable"):
            exes.append(msg["executable"])
        elif msg.get("reason") == "compiler-message":
            rendered = (msg.get("message") or {}).get("rendered") or ""
            if (msg.get("message") or {}).get("level") == "error":
                messages.append(rendered.strip())
    if code is None:
        return None, f"the build did not end in {timeout} seconds"
    if code != 0:
        return None, ("\n".join(messages) or err.strip())[-1500:]
    return exes, ""


def rust_string(text: str) -> str:
    """`text` as a Rust string literal. JSON escapes are not Rust escapes: Rust writes `\\u{e9}`, not `\\u00e9`."""
    out = []
    for ch in text:
        if ch in ('"', "\\"):
            out.append("\\" + ch)
        elif ord(ch) < 0x20 or ord(ch) == 0x7f:
            out.append(f"\\u{{{ord(ch):x}}}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def wrapper(snippet: Path, module: str) -> str:
    """The module that hpflow adds at the end of the file of the function. It includes the repro file, calls its
    `run()` and writes the result to the file that HPF_RESULT_FILE names, as JSON. A panic of `run()` is the result
    `{"ok": false, "error": "panic"}`."""
    path = rust_string(str(snippet.resolve()))
    return f'''

#[cfg(test)]
#[allow(unused_imports, dead_code, unused_variables, unused_mut, clippy::all)]
mod {module} {{
    use super::*;
    include!({path});

    fn hpf_quote(s: &str) -> String {{
        let mut out = String::from("\\"");
        for c in s.chars() {{
            match c {{
                '"' => out.push_str("\\\\\\""),
                '\\\\' => out.push_str("\\\\\\\\"),
                c if (c as u32) < 0x20 => out.push_str(&format!("\\\\u{{:04x}}", c as u32)),
                c => out.push(c),
            }}
        }}
        out.push('"');
        out
    }}

    #[test]
    fn {REPRO_TEST}() {{
        let file = std::env::var("HPF_RESULT_FILE").expect("HPF_RESULT_FILE");
        std::panic::set_hook(Box::new(|_| {{}}));
        let got = std::panic::catch_unwind(|| {{ let r: String = run(); r }});
        let _ = std::panic::take_hook();
        let text = match got {{
            Ok(r) => format!("{{{{\\"ok\\": true, \\"result\\": {{}}}}}}", hpf_quote(&r)),
            Err(e) => {{
                let m = e.downcast_ref::<&str>().map(|s| s.to_string())
                    .or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default();
                format!("{{{{\\"ok\\": false, \\"error\\": \\"panic\\", \\"message\\": {{}}}}}}", hpf_quote(&m))
            }}
        }};
        std::fs::write(file, text).expect("write the result");
    }}
}}
'''


def target_dir_of(out: Path) -> Path:
    """The cargo target folder of the audit folder `out`. Each tree of the audit (the slot, the fix worktrees, the
    copies of the fix check) builds there, so the dependencies build one time. `sync_times` keeps it correct."""
    return out / "cargo"


# The folders at the root of a tree that `sync_times` does not read. Below the root a folder with such a name can be
# a module (`src/target/`), so only `.git` is left out there.
SYNC_SKIP = {".git", "target", "node_modules", ".hpflow"}


def sync_times(tree: Path, target_dir: Path) -> int:
    """Give the time of now to each file of `tree` whose bytes are not the bytes of the last build of `tree` in
    `target_dir`. The number of such files.

    The slot holds many trees at one path, and its restore keeps the old file times (see `slot.held`). Cargo takes a
    file as unchanged when its time is older than the last build. Without this step a file with other bytes and an
    old time would not build again."""
    import hashlib
    record = target_dir / "hpflow-times" / (digest("times", str(tree.resolve())) + ".json")
    before = read_json(record) or {}
    now: Dict[str, str] = {}
    changed = 0
    for root, dirs, files in os.walk(tree):
        dirs[:] = [d for d in dirs if d != ".git" and not (root == str(tree) and d in SYNC_SKIP)]
        for name in files:
            path = Path(root) / name
            if path.is_symlink() or not path.is_file():
                continue
            rel = path.relative_to(tree).as_posix()
            try:
                h = hashlib.sha256(path.read_bytes()).hexdigest()
            except OSError:
                continue
            now[rel] = h
            if before.get(rel) != h:
                os.utime(path)
                changed += 1
    record.parent.mkdir(parents=True, exist_ok=True)
    tmp = record.with_suffix(".tmp")
    tmp.write_text(json.dumps(now), encoding="utf-8")
    os.replace(tmp, record)
    return changed


def run_repro(tree: Path, snippet: Path, file: Optional[str], home: Path, timeout: float = 60,
              target_dir: Optional[Path] = None) -> Dict[str, Any]:
    """Run `run()` of the Rust repro `snippet` as a test in the crate of `file`, in the tree `tree`. The result has the
    form of `common.run_snippet`: `{"ok": true, "result": text}`, or `{"ok": false, "error": ..., "message": ...}`.

    The repro becomes a child module of the module of `file` (`use super::*` reaches its private items). hpflow
    adds the module at the end of the file, builds the test binary of the crate, runs the one test, and puts the file
    back. A build that fails is `before_run` (the repro did not reach the code), as a repro that does not import."""
    if not file:
        return {"ok": False, "error": "no run", "message": "a Rust repro needs the file of its function", "before_run": True}
    found = crate_of(tree, file)
    if found is None:
        return {"ok": False, "error": "no run", "message": no_crate(tree, file), "before_run": True}
    crate, crate_dir = found
    source_file = tree / file
    try:
        original = source_file.read_bytes()
    except OSError as e:
        return {"ok": False, "error": "no run", "message": f"{file}: {e}", "before_run": True, "not_bound": True}
    module = f"{REPRO_TEST}_{digest('repro', str(snippet.resolve()))[:12]}"
    target_dir = target_dir or target_dir_of(tree.parent)
    home.mkdir(parents=True, exist_ok=True)
    try:
        source_file.write_bytes(original + wrapper(snippet, module).encode("utf-8"))
        exes, messages = build_tests(tree, crate, target_args(crate_dir, file, tree), target_dir, crate_dir=crate_dir)
        if exes is None:
            # The function can be gone (a rename) or the repro can be wrong. Either way it did not reach the code.
            return {"ok": False, "error": "no build", "message": messages, "before_run": True}
        with tempfile.TemporaryDirectory(prefix="hpflow-rs-") as tmp:
            result_file = Path(tmp) / "result.json"
            env = snippet_env(home)
            env["HPF_RESULT_FILE"] = str(result_file)
            for key in ("DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH", "LD_LIBRARY_PATH"):
                if os.environ.get(key):
                    env[key] = os.environ[key]
            ran = False
            for exe in exes:
                # No --exact: the test path starts with the module path of the file. The module name has a digest,
                # so the filter names this one test.
                code, out, err = run_group([exe, f"{module}::{REPRO_TEST}", "--nocapture", "--test-threads=1"],
                                           crate_dir, timeout, env=env)
                if code is None:
                    return {"ok": False, "error": "time limit", "message": f"run() did not return in {timeout} seconds"}
                if result_file.exists():
                    ran = True
                    break
            if not ran:
                return {"ok": False, "error": "no output",
                        "message": f"the repro test did not run in a test binary of {crate}: is {file} a module of "
                                   f"the crate? {(err or out)[-300:]}"}
            try:
                result = clean_text(json.loads(result_file.read_text(encoding="utf-8")))
            except (OSError, ValueError) as e:
                return {"ok": False, "error": "no output", "message": f"{type(e).__name__}: {e}"}
        if not isinstance(result, dict) or not isinstance(result.get("ok"), bool):
            return {"ok": False, "error": "no output", "message": "the repro wrote no result"}
        return result
    finally:
        source_file.write_bytes(original)


def test_filter(test_file: str) -> str:
    """The cargo test filter of the tests of a regression test file `<stem>_hpfix_test.rs`: its module path from the
    root of the crate, for the usual layout (`src/a/b.rs` is `a::b`). The test module is a child of the module of
    the fixed file. A filter matches a part of a test name, so the whole path keeps out a module that only ends with
    the same name (`xcalc_hpfix_test`)."""
    p = PurePosixPath(test_file)
    fixed = p.stem[:-len("_hpfix_test")] if p.stem.endswith("_hpfix_test") else p.stem
    parts = list(p.parts[:-1])
    parts = parts[len(parts) - parts[::-1].index("src"):] if "src" in parts else []
    root = fixed in ("lib", "main") and not parts
    if parts[:1] == ["bin"]:
        # `src/bin/name.rs` and `src/bin/name/main.rs` are crate roots. Below `src/bin/name/` the modules start.
        root = len(parts) == 1 or (len(parts) == 2 and fixed == "main")
        parts = parts[2:]
    if not root and fixed != "mod":
        parts.append(fixed)
    return "::".join(parts + [p.stem]) + "::"


def test_file_for(file: str) -> str:
    """The regression test file of a fix of `file`: `<folder>/<stem>_hpfix_test.rs`, beside it."""
    p = PurePosixPath(file)
    return str(p.with_name(f"{p.stem}_hpfix_test.rs"))


def module_line(file: str, test_file: Optional[str] = None) -> str:
    """The lines that a fix adds at the end of `file` to compile its regression test file as a child module."""
    test_file = test_file or test_file_for(file)
    name = PurePosixPath(test_file).name
    return f'#[cfg(test)]\n#[path = "{name}"]\nmod {PurePosixPath(test_file).stem};\n'


def cargo_test(tree: Path, file: str, filter_text: Optional[str], target_dir: Path, timeout: float) -> Dict[str, Any]:
    """Build and run the tests of the crate target of `file`, only those whose path holds `filter_text` (None: all).
    exit_code: 0 (at least one test ran, each passed), 1 (a test failed), BUILD_FAILED, NO_TESTS, or None (time)."""
    found = crate_of(tree, file)
    if found is None:
        return {"exit_code": BUILD_FAILED, "output": f"no crate holds {file}"}
    crate, crate_dir = found
    args = target_args(crate_dir, file, tree)
    exes, messages = build_tests(tree, crate, args, target_dir, crate_dir=crate_dir)
    if exes is None:
        return {"exit_code": BUILD_FAILED, "output": messages}
    total, outputs = 0, []
    for exe in exes:
        cmd = [exe, "--test-threads=1"] + ([filter_text] if filter_text else [])
        code, out, err = run_group(cmd, crate_dir, timeout, env=cargo_env(target_dir))
        outputs.append(out + err)
        if code is None:
            return {"exit_code": None, "output": "\n".join(outputs)[-3000:]}
        total += sum(int(m) for m in re.findall(r"^running (\d+) tests?$", out, re.M))
        if code != 0:
            return {"exit_code": 1, "output": "\n".join(outputs)[-3000:]}
    return {"exit_code": 0 if total else NO_TESTS, "output": "\n".join(outputs)[-3000:], "tests": total}


def main(argv: Optional[List[str]] = None) -> int:
    """`cargo_test` as a command for the fix check, the red run and the mutation check:
    `python -m hpflow.rust test --target-dir DIR FILE [FILTER]`, run in the root of the tree."""
    import argparse
    p = argparse.ArgumentParser(prog="hpflow.rust")
    p.add_argument("command", choices=["test"])
    p.add_argument("--target-dir", required=True)
    p.add_argument("--timeout", type=float, default=900)
    p.add_argument("file")
    p.add_argument("filter", nargs="?")
    args = p.parse_args(argv)
    got = cargo_test(Path.cwd(), args.file, args.filter, Path(args.target_dir), args.timeout)
    sys.stdout.write(got["output"] + "\n")
    if got["exit_code"] == NO_TESTS:
        sys.stdout.write(f"no test ran with the filter {args.filter!r}\n")
    if got["exit_code"] == BUILD_FAILED:
        sys.stdout.write("the test binary did not build\n")
    return 124 if got["exit_code"] is None else got["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
