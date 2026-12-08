#!/usr/bin/env python3
# Copyright 2009-2026 EPFL, Lausanne
"""What the Lean checker covers of what Inox can put in a certificate.

Lists, from the sources, the expressions of the semantics, the kinds of rules of a certificate
and the rules of the steps of the simplification, and for each what the Lean checker has of it.
`coverage.tsv` says in which state each one is expected to be, and why. The script fails when
the sources and `coverage.tsv` disagree: an entry of the sources that it doesn't list, an entry
that it lists and the sources don't have, or a state that the sources contradict. So a new
expression, kind of rule or rule of a step can't be added to Inox without saying here what the
checker makes of it.

    coverage.py            check, and say what differs
    coverage.py --write    also write doc/coverage.md again

The states are read from the text of the sources:

- an expression is `lowered` when the relation `Lowers` and its definitions mention its
  constructor (`Inox/Lowered/Relation.lean`), and `none` otherwise;
- a kind of rule is `checked` when `Inox/Checker.lean` matches its name, and `none` otherwise;
- a rule of a step is `values` when `Inox/Simplified.lean` matches its name (its steps are proved
  to keep the values), `closures` when only `Inox/Closures.lean` does (up to closures), and `none`
  otherwise.

A state says that the checker has a case for the entry, not that every use of it is covered: the
notes of `coverage.tsv` and `doc/` say what the cases leave out.
"""
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent.parent
SCALA = ROOT / "src" / "main" / "scala" / "inox"
TABLE = LEAN / "coverage.tsv"
DOC = LEAN / "doc" / "coverage.md"

SECTIONS = [
    ("expression", "Expressions of the semantics",
     "The constructors of `Expr` in `proofs/semantics/Inox/Semantics.lean`."),
    ("rule", "Kinds of rules",
     "The cases of `Rule` in `src/main/scala/inox/solvers/unrolling/RuleKernel.scala`."),
    ("step", "Rules of the steps of the simplification",
     "The names that the simplifier records its steps under, in `src/main/scala/inox`."),
]


def read(path):
    return path.read_text(encoding="utf-8")


def expressions():
    text = read(ROOT / "proofs" / "semantics" / "Inox" / "Semantics.lean")
    m = re.search(r"^inductive Expr : Type where\n(.*?)^(?!\s*(\||/--|--|$))", text, re.S | re.M)
    if not m:
        sys.exit("coverage: `inductive Expr` not found in the semantics")
    return re.findall(r"^\s*\| (\w+)", m.group(1), re.M)


def rules():
    text = read(SCALA / "solvers" / "unrolling" / "RuleKernel.scala")
    m = re.search(r"^  enum Rule \{\n(.*?)^  \}", text, re.S | re.M)
    if not m:
        sys.exit("coverage: `enum Rule` not found in RuleKernel.scala")
    return re.findall(r"^    case (\w+)", m.group(1), re.M)


RECORDING = re.compile(r"\b(step|rewrite|recorded|recordedAt|recordedCons)\(")


def steps():
    names = []
    for path in sorted(SCALA.rglob("*.scala")):
        if "certificates" in path.parts:
            continue
        for line in read(path).splitlines():
            code = line.split("//")[0]
            if RECORDING.search(code):
                for name in re.findall(r'"([a-z][a-z-]*)"', code):
                    if name not in names:
                        names.append(name)
    return names


def mentions(path, pattern):
    return re.search(pattern, read(path)) is not None


def state(kind, name):
    inox = LEAN / "Inox"
    if kind == "expression":
        relation = read(inox / "Lowered" / "Relation.lean")
        return "lowered" if re.search(r"\.%s\b" % name, relation) else "none"
    if kind == "rule":
        return "checked" if mentions(inox / "Checker.lean", r'"%s"' % name) else "none"
    quoted = r'"%s"' % re.escape(name)
    if mentions(inox / "Simplified.lean", quoted):
        return "values"
    return "closures" if mentions(inox / "Closures.lean", quoted) else "none"


def table():
    rows = {}
    for n, line in enumerate(read(TABLE).splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cells = line.split("\t")
        if len(cells) != 4:
            sys.exit(f"coverage.tsv:{n}: expected kind, name, state and note, separated by tabs")
        kind, name, expected, note = cells
        if (kind, name) in rows:
            sys.exit(f"coverage.tsv:{n}: {kind} {name} is listed twice")
        rows[(kind, name)] = (expected, note)
    return rows


def main():
    rows = table()
    found = {"expression": expressions(), "rule": rules(), "step": steps()}
    errors = []
    for kind, names in found.items():
        for name in names:
            actual = state(kind, name)
            if (kind, name) not in rows:
                errors.append(f"{kind} {name} is not listed in coverage.tsv (the checker: {actual})")
            elif rows[(kind, name)][0] != actual:
                errors.append(f"{kind} {name} is listed as {rows[(kind, name)][0]}, "
                              f"and the checker has it as {actual}")
    for kind, name in rows:
        if name not in found.get(kind, []):
            errors.append(f"{kind} {name} is listed in coverage.tsv and is not in the sources")

    out = ["# What the checker covers of what Inox can emit", "",
           "Written by [`coverage.py`](../coverage.py) from the sources and from",
           "[`coverage.tsv`](../coverage.tsv), which CI checks against each other: an expression,",
           "a kind of rule or a rule of a step that Inox has and that this page doesn't list",
           "fails the build. A state says that the checker has a case for the entry, not that",
           "every use of it is covered.", ""]
    for kind, title, source in SECTIONS:
        names = found[kind]
        counts = {}
        for name in names:
            s = state(kind, name)
            counts[s] = counts.get(s, 0) + 1
        summary = ", ".join(f"{counts[s]} {s}" for s in sorted(counts, key=lambda s: s == "none"))
        out += [f"## {title}", "", f"{source} {len(names)} in all: {summary}.", "",
                "| Name | State | Note |", "| --- | --- | --- |"]
        for name in names:
            note = rows.get((kind, name), ("", ""))[1]
            out.append(f"| `{name}` | {state(kind, name)} | {note} |")
        out.append("")
    text = "\n".join(out)

    if "--write" in sys.argv[1:]:
        DOC.write_text(text, encoding="utf-8")
    elif not DOC.exists() or read(DOC) != text:
        errors.append("doc/coverage.md is not what coverage.py writes: run `coverage.py --write`")
    for e in errors:
        print(f"coverage: {e}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
