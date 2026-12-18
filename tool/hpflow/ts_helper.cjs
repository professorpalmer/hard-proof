// The parse step of hpflow for TypeScript and JavaScript. hpflow (hpflow/ts.py) runs it with node and sends one
// JSON request on stdin: {"cmd": "functions" | "parses" | "sites" | "exports", "name": file name, "text": source,
// "at": offset, "to": offset}. It writes one JSON answer on stdout. Offsets are UTF-16 code units, as in JavaScript.
// HPFLOW_TS_MODULE names the folder of the `typescript` package that parses.
"use strict";

const ts = require(process.env.HPFLOW_TS_MODULE);

function kindOf(name) {
  const n = name.toLowerCase();
  if (n.endsWith(".tsx")) return ts.ScriptKind.TSX;
  if (n.endsWith(".jsx")) return ts.ScriptKind.JSX;
  if (/\.[cm]?js$/.test(n)) return ts.ScriptKind.JS;
  return ts.ScriptKind.TS;
}

function parse(req) {
  return ts.createSourceFile(req.name, req.text, ts.ScriptTarget.Latest, true, kindOf(req.name));
}

function nameText(node, sf) {
  if (!node) return null;
  if (ts.isIdentifier(node) || ts.isPrivateIdentifier(node)) return node.text;
  if (ts.isStringLiteral(node)) return node.text;
  // The text of a number is its value (`0x10` is "16"): the name is the number as the source writes it.
  if (ts.isNumericLiteral(node)) return node.getText(sf);
  if (ts.isComputedPropertyName(node)) return "[" + node.expression.getText(sf) + "]";
  return node.getText(sf);
}

function isFunctionLike(node) {
  return ts.isArrowFunction(node) || ts.isFunctionExpression(node);
}

// The expression in parentheses, `as`, `satisfies`, `<T>` and `!`: `{ m() {} } as const` is an object.
function unwrap(expr) {
  while (expr && (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isSatisfiesExpression(expr)
                  || ts.isTypeAssertionExpression(expr) || ts.isNonNullExpression(expr))) {
    expr = expr.expression;
  }
  return expr;
}

// A call that wraps a component or a handler: memo(() => ...), forwardRef(function (...) {...}), useCallback(...).
// The function is the first function in the arguments, in order, also in a call in an argument:
// memo(forwardRef(() => ...)) gives the arrow, and so does a(b(() => 1), () => 2).
function wrapped(expr) {
  expr = unwrap(expr);
  if (!expr) return null;
  if (isFunctionLike(expr)) return expr;
  if (ts.isCallExpression(expr)) {
    for (const a of expr.arguments) {
      const f = wrapped(a);
      if (f) return f;
    }
  }
  return null;
}

function functions(req) {
  const sf = parse(req);
  const out = [];
  // `span` is the node whose text is the definition (with `export` and decorators), `fn` the function with the body.
  function add(name, span, fn) {
    if (!fn.body) return; // An overload or an abstract method has no body.
    out.push({function: name, at: span.getStart(sf), to: span.getEnd(), body: fn.body.getStart(sf),
              bodyEnd: fn.body.getEnd()});
  }
  function members(cls, prefix) {
    for (const m of cls.members) {
      const n = nameText(m.name, sf);
      if (ts.isMethodDeclaration(m) || ts.isGetAccessorDeclaration(m) || ts.isSetAccessorDeclaration(m)) {
        add(prefix + n, m, m);
      } else if (ts.isConstructorDeclaration(m)) {
        add(prefix + "constructor", m, m);
      } else if (ts.isPropertyDeclaration(m) && m.initializer) {
        const f = wrapped(m.initializer);
        if (f) add(prefix + n, m, f);
      }
    }
  }
  function objectMembers(obj, prefix) {
    for (const p of obj.properties) {
      const n = nameText(p.name, sf);
      if (ts.isMethodDeclaration(p) || ts.isGetAccessorDeclaration(p) || ts.isSetAccessorDeclaration(p)) {
        add(prefix + n, p, p);
      } else if (ts.isPropertyAssignment(p)) {
        const f = wrapped(p.initializer);
        if (f) add(prefix + n, p, f);
        else if (ts.isObjectLiteralExpression(unwrap(p.initializer))) {
          objectMembers(unwrap(p.initializer), prefix + n + ".");
        }
      }
    }
  }
  function statements(list, prefix) {
    for (const s of list) {
      if (ts.isFunctionDeclaration(s)) {
        add(prefix + (s.name ? s.name.text : "default"), s, s);
      } else if (ts.isClassDeclaration(s)) {
        members(s, prefix + (s.name ? s.name.text : "default") + ".");
      } else if (ts.isVariableStatement(s)) {
        const decls = s.declarationList.declarations;
        for (const d of decls) {
          if (!ts.isIdentifier(d.name) || !d.initializer) continue;
          // With one declaration the statement is the span, so `export const f = ...` starts at `export`.
          const span = decls.length === 1 ? s : d;
          const f = wrapped(d.initializer);
          const value = unwrap(d.initializer);
          if (f) add(prefix + d.name.text, span, f);
          else if (ts.isObjectLiteralExpression(value)) objectMembers(value, prefix + d.name.text + ".");
          else if (ts.isClassExpression(value)) members(value, prefix + d.name.text + ".");
        }
      } else if (ts.isExportAssignment(s)) {
        const f = wrapped(s.expression);
        if (f) add(prefix + "default", s, f);
        else if (ts.isObjectLiteralExpression(unwrap(s.expression))) objectMembers(unwrap(s.expression), prefix + "default.");
      } else if (ts.isModuleDeclaration(s)) {
        // `namespace A.B { }` is a declaration of A whose body is the declaration of B.
        let name = nameText(s.name, sf);
        let body = s.body;
        while (body && ts.isModuleDeclaration(body)) {
          name += "." + nameText(body.name, sf);
          body = body.body;
        }
        if (body && ts.isModuleBlock(body)) statements(body.statements, prefix + name + ".");
      }
    }
  }
  statements(sf.statements, "");
  return out;
}

// The names of the top-level declarations that the file does not export. A repro imports one of them as
// `__hpflow_<name>` after hpflow adds an export line for it.
// The names that a binding gives: `a`, or each name of `{ a, b: [c] }`.
function bound(name, names) {
  if (ts.isIdentifier(name)) names.push(name.text);
  else for (const e of name.elements) if (!ts.isOmittedExpression(e)) bound(e.name, names);
}

function exportsOf(req) {
  const sf = parse(req);
  const exported = new Set();
  const local = [];
  // `export default function foo` exports the name default, not foo.
  const isExported = (s) => (ts.getCombinedModifierFlags(s) & (ts.ModifierFlags.Export | ts.ModifierFlags.Default))
    === ts.ModifierFlags.Export;
  for (const s of sf.statements) {
    if (ts.isExportDeclaration(s) && s.exportClause && ts.isNamedExports(s.exportClause) && !s.moduleSpecifier) {
      // `export { a as b }` exports the name b, not a. `export type { a }` exports no value.
      for (const e of s.exportClause.elements) {
        if (s.isTypeOnly || e.isTypeOnly) continue;
        if (!e.propertyName || e.propertyName.text === e.name.text) exported.add(e.name.text);
      }
      continue;
    }
    const names = [];
    // A `declare` statement has no value when the code runs.
    if (ts.getCombinedModifierFlags(s) & ts.ModifierFlags.Ambient) continue;
    if ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s) || ts.isEnumDeclaration(s)) && s.name) {
      if (!isExported(s) && !(ts.isFunctionDeclaration(s) && !s.body)) names.push(s.name.text);
    } else if (ts.isVariableStatement(s) && !isExported(s)) {
      for (const d of s.declarationList.declarations) bound(d.name, names);
    }
    local.push(...names);
  }
  return [...new Set(local)].filter((n) => !exported.has(n));
}

// The named imports of a repro from a relative path: [{spec, names}]. `default` names a default import. A name that
// the module does not export is `undefined` after a transform, so hpflow checks each name before the run.
function importsOf(req) {
  const sf = parse(req);
  const out = [];
  for (const s of sf.statements) {
    if (!ts.isImportDeclaration(s) || !ts.isStringLiteral(s.moduleSpecifier)) continue;
    const spec = s.moduleSpecifier.text;
    const clause = s.importClause;
    if (!spec.startsWith(".") || !clause || clause.isTypeOnly) continue;
    const names = [];
    if (clause.name) names.push("default");
    if (clause.namedBindings && ts.isNamedImports(clause.namedBindings)) {
      for (const e of clause.namedBindings.elements) if (!e.isTypeOnly) names.push((e.propertyName || e.name).text);
    }
    if (names.length) out.push({spec, names});
  }
  return out;
}

// The mutation sites of the function in [at, to): each operator, boolean and small number that a test must see.
const SWAPS = {
  "===": ["!=="], "!==": ["==="], "==": ["!="], "!=": ["=="],
  "<": ["<=", ">="], "<=": ["<", ">"], ">": [">=", "<="], ">=": [">", "<"],
  "&&": ["||"], "||": ["&&"], "??": ["||"], "+": ["-"], "-": ["+"], "*": ["/"], "/": ["*"], "%": ["*"],
  "+=": ["-="], "-=": ["+="],
};

const OPERATOR_CHARS = "+-*/%<>=&|?!^~";

function sites(req) {
  const sf = parse(req);
  const out = [];
  function visit(node) {
    const a = node.getStart(sf);
    if (node.getEnd() <= req.at || a >= req.to) return;
    // A type is gone when the code runs, so a change in it (`x: 0`, `as true`) is no mutant. The expression of
    // `extends B(1)` is code.
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node)) return;
    if (a >= req.at && node.getEnd() <= req.to) {
      if (ts.isBinaryExpression(node)) {
        const op = node.operatorToken;
        const text = op.getText(sf);
        const at = op.getStart(sf), to = op.getEnd();
        // A space keeps the new operator apart from an operator beside it: `a*/x/` must not become the comment
        // `a//x/`, and `a-+b` must not become `a++b`.
        const pad = (c) => (OPERATOR_CHARS.includes(c || " ") ? " " : "");
        for (const n of SWAPS[text] || []) {
          out.push({a: at, b: to, old: text, new: pad(req.text[at - 1]) + n + pad(req.text[to])});
        }
      } else if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) {
        const text = node.getText(sf);
        out.push({a, b: node.getEnd(), old: text, new: text === "true" ? "false" : "true"});
      } else if (ts.isNumericLiteral(node) && /^[0-9]+$/.test(node.text)) {
        out.push({a, b: node.getEnd(), old: node.getText(sf), new: node.text === "0" ? "1" : "0"});
      } else if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
        // `!x` becomes `x`: the `!` goes. A space keeps the words or operators beside it apart (`return!x`,
        // `a-!-b`).
        const before = req.text[a - 1] || " ";
        out.push({a, b: a + 1, old: "!", new: /[\w$]/.test(before) || OPERATOR_CHARS.includes(before) ? " " : ""});
      }
    }
    ts.forEachChild(node, visit);
  }
  visit(sf);
  out.sort((x, y) => x.a - y.a || (x.new < y.new ? -1 : 1));
  // A mutant that does not parse is not a mutant of the code.
  if (sf.parseDiagnostics.length) return out;
  return out.filter((m) => parse({name: req.name, text: req.text.slice(0, m.a) + m.new + req.text.slice(m.b)})
    .parseDiagnostics.length === 0);
}

// The program reads one request on stdin. A repro of hpflow loads this file as a module: then it reads nothing.
if (require.main === module) {
  let input = "";
  process.stdin.setEncoding("utf8");
  process.stdin.on("data", (c) => { input += c; });
  process.stdin.on("end", () => {
    const req = JSON.parse(input);
    let answer;
    if (req.cmd === "functions") answer = functions(req);
    else if (req.cmd === "parses") answer = parse(req).parseDiagnostics.length === 0;
    else if (req.cmd === "sites") answer = sites(req);
    else if (req.cmd === "exports") answer = exportsOf(req);
    else if (req.cmd === "imports") answer = importsOf(req);
    else throw new Error("unknown command " + req.cmd);
    process.stdout.write(JSON.stringify(answer));
  });
}
