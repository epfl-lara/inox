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

    coverage.py                  check, and say what differs
    coverage.py --write          also write doc/coverage.md again
    coverage.py --answers DIR    also check the witnesses against the certificates of DIR

The states are read from the text of the sources:

- an expression is `lowered` when the relation `Lowers` and its definitions mention its
  constructor (`Inox/Lowered/Relation.lean`), or the lowering of the propositions of the input
  does (`Inox/Joined/PropLink.lean`), and `none` otherwise;
- a kind of rule is `checked` when `Inox/Checker.lean` matches its name, and `none` otherwise;
- a rule of a step is `values` when `Inox/Simplified.lean` matches its name (its steps are proved
  to keep the values), `closures` when only `Inox/Closures.lean` or the table of
  `Inox/Steps/Table.lean` does (up to closures, or as propositions that hold or fail alike, and the
  steps of the table where `Closures.lean` takes them), and `none` otherwise.

A state says that the checker has a case for the entry, not that every use of it is covered: the
notes of `coverage.tsv` and `doc/` say what the cases leave out.

`coverage.tsv` also names, for each entry, a witness: a file of the corpus of
`proofs/certificates/corpus.txt` one of whose certificates has the entry, so that the checkers
are run on it. With `--answers DIR`, where DIR has what Inox prints for each file of the corpus
(as `CheckerSuite` writes it under `INOX_ANSWERS_DIR`), the script fails when a witness is not a
file of the corpus, or none of its certificates has the entry: an expression in the definitions or
the constraints of its input, a kind of rule among its rules, a rule of a step among the steps of
its simplifications. The propositional connectives are told as the reader of the checker makes
them (`Inox.Input.mkAnd` and the others): of a connective of which an operand is a proposition, a
quantifier or a connective of one. An extensional equality is told where an operand of an equality
is a lambda and the certificate doesn't say that the solver compares no functions, and an
extensional membership where the element of a membership in a set is a lambda, and an extensional
inclusion where a set of an inclusion inserts a lambda. An entry without
a witness has a note that says why no certificate has it.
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
        relations = [inox / "Lowered" / "Relation.lean", inox / "Joined" / "PropLink.lean"]
        return "lowered" if any(mentions(r, r"\.%s\b" % name) for r in relations) else "none"
    if kind == "rule":
        return "checked" if mentions(inox / "Checker.lean", r'"%s"' % name) else "none"
    quoted = r'"%s"' % re.escape(name)
    if mentions(inox / "Simplified.lean", quoted):
        return "values"
    closures = mentions(inox / "Closures.lean", quoted) or \
        mentions(inox / "Steps" / "Table.lean", r'\(%s,' % quoted)
    return "closures" if closures else "none"


def table():
    rows = {}
    for n, line in enumerate(read(TABLE).splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cells = line.split("\t")
        if len(cells) != 5:
            sys.exit(f"coverage.tsv:{n}: expected kind, name, state, witness and note, "
                     "separated by tabs")
        kind, name, expected, witness, note = cells
        if (kind, name) in rows:
            sys.exit(f"coverage.tsv:{n}: {kind} {name} is listed twice")
        rows[(kind, name)] = (expected, note, witness)
    return rows


# What the certificates have of the entries

OPERATORS = {
    "not": "Not", "and": "And", "or": "Or", "=>": "Implies", "=": "Equals", "ite": "IfExpr",
    "let": "Let", "assume": "Assume", "error": "Error", "lambda": "Lambda", "@": "Application",
    "forall": "Forall", "exists": "Forall",
    "+": "Plus", "*": "Times", "div": "Division", "mod": "Modulo",
    "<": "LessThan", ">": "GreaterThan", "<=": "LessEquals", ">=": "GreaterEquals",
    "bvadd": "Plus", "bvsub": "Minus", "bvmul": "Times", "bvneg": "UMinus",
    "bvudiv": "Division", "bvsdiv": "Division", "bvurem": "Remainder", "bvsrem": "Remainder",
    "bvsmod": "Modulo", "bvult": "LessThan", "bvslt": "LessThan", "bvule": "LessEquals",
    "bvsle": "LessEquals", "bvugt": "GreaterThan", "bvsgt": "GreaterThan",
    "bvuge": "GreaterEquals", "bvsge": "GreaterEquals",
    "bvnot": "BVNot", "bvand": "BVAnd", "bvor": "BVOr", "bvxor": "BVXor", "bvshl": "BVShiftLeft",
    "bvashr": "BVAShiftRight", "bvlshr": "BVLShiftRight", "bv2nat": "BVToInt",
    "str.++": "StringConcat", "str.len": "StringLength", "str.substr": "SubString",
    "tuple": "Tuple", "select": "MapApply", "store": "MapUpdated", "map.merge": "MapMerge",
    "insert": "SetAdd", "member": "ElementOfSet", "subset": "SubsetOf", "union": "SetUnion",
    "intersection": "SetIntersection", "setminus": "SetDifference",
    "bag.singleton": "FiniteBag", "bag.insert": "BagAdd", "bag.union": "BagUnion",
    "bag.difference": "BagDifference", "bag.intersection": "BagIntersection",
    "bag.multiplicity": "MultiplicityInBag",
    "fp": "FPLiteral", "fp.eq": "FPEquals", "fp.lt": "FPLessThan", "fp.gt": "FPGreaterThan",
    "fp.leq": "FPLessEquals", "fp.geq": "FPGreaterEquals", "fp.isZero": "FPIsZero",
    "fp.isInfinite": "FPIsInfinite", "fp.isNaN": "FPIsNaN", "fp.isNegative": "FPIsNegative",
    "fp.isPositive": "FPIsPositive", "fp.isNormal": "FPIsNormal",
    "fp.isSubnormal": "FPIsSubnormal", "fp.add": "FPAdd", "fp.sub": "FPSub", "fp.mul": "FPMul",
    "fp.div": "FPDiv", "fp.fma": "FPFMA", "fp.neg": "FPUMinus", "fp.abs": "FPAbs",
    "fp.max": "FPMax", "fp.min": "FPMin", "fp.sqrt": "Sqrt", "fp.roundToIntegral": "FPRound",
    "fp.to_real": "FPToReal",
}
INDEXED = {
    "is": "IsConstructor", "tuple.select": "TupleSelect", "extract": "BVNarrowingCast",
    "sign_extend": "BVWideningCast", "zero_extend": "BVWideningCast", "int2bv": "IntToBV",
    "to_fp_unsigned": "FPCast", "fp.to_sbv": "FPToBV", "fp.to_ubv": "FPToBV",
    "+oo": "FPLiteral", "-oo": "FPLiteral", "+zero": "FPLiteral", "-zero": "FPLiteral",
    "NaN": "FPLiteral",
}
ATOMS = {
    "true": "BooleanLiteral", "false": "BooleanLiteral", "tuple.unit": "UnitLiteral",
    "RNE": "RoundNearestTiesToEven", "roundNearestTiesToEven": "RoundNearestTiesToEven",
    "RNA": "RoundNearestTiesToAway", "roundNearestTiesToAway": "RoundNearestTiesToAway",
    "RTP": "RoundTowardPositive", "roundTowardPositive": "RoundTowardPositive",
    "RTN": "RoundTowardNegative", "roundTowardNegative": "RoundTowardNegative",
    "RTZ": "RoundTowardZero", "roundTowardZero": "RoundTowardZero",
}


def sexps(text):
    """The S-expressions of `text`, as nested lists of atoms."""
    stack = [[]]
    for token in re.findall(r'"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) > 1:
                done = stack.pop()
                stack[-1].append(done)
        else:
            stack[-1].append(token)
    while len(stack) > 1:
        done = stack.pop()
        stack[-1].append(done)
    return stack[0]


def declared(definitions):
    """The names that the definitions of an input declare, with the expression that each makes."""
    names = {}

    def function(d, made):
        if len(d) > 1 and isinstance(d[1], list) and d[1][:1] == ["par"]:
            d = [d[0]] + d[1][2]
        if len(d) > 1 and isinstance(d[1], str):
            names[d[1]] = made

    for d in definitions:
        if not isinstance(d, list) or not d:
            continue
        if d[0] == "declare-datatypes" and len(d) == 3:
            for sort in d[2]:
                if sort[:1] == ["par"]:
                    sort = sort[2]
                for constructor in sort:
                    names[constructor[0]] = "ADT"
                    for field in constructor[1:]:
                        names[field[0]] = "ADTSelector"
        elif d[0] in ("define-fun", "define-fun-rec"):
            function(d, "FunctionInvocation")
        elif d[0] == "declare-fun":
            function(d, "UninterpretedCall")
    return names


def expressions_of(term, names, found, bound=frozenset()):
    """Adds to `found` the constructors of the expressions of `term`."""
    if isinstance(term, str):
        if term in ATOMS:
            found.add(ATOMS[term])
        elif re.fullmatch(r"\d+", term):
            found.add("IntegerLiteral")
        elif re.fullmatch(r"\d+\.\d+", term):
            found.add("FractionLiteral")
        elif term.startswith('"'):
            found.add("StringLiteral")
        elif term.startswith(("#b", "#x")):
            found.add("BVLiteral")
        elif term in names and term not in bound:
            found.add(names[term])
        elif "!" in term or term in bound:
            found.add("Variable")
        return
    if not term:
        return
    head, args = term[0], term[1:]
    if head == "!" and len(term) == 3 and isinstance(term[2], str):
        if term[2] == ":char":
            found.add("CharLiteral")
            return
        found.add({":signed": "BVUnsignedToSigned", ":unsigned": "BVSignedToUnsigned"}
                  .get(term[2], "Variable"))
        expressions_of(term[1], names, found, bound)
        return
    if head == "as" and len(term) == 3:
        made = {"emptyset": "FiniteSet", "bag.empty": "FiniteBag"}.get(term[1])
        if made:
            found.add(made)
        else:
            expressions_of(term[1], names, found, bound)
        return
    if head == "_":
        if len(term) > 1 and isinstance(term[1], str) and term[1].startswith("bv"):
            found.add("BVLiteral")
        elif len(term) > 1 and term[1] in INDEXED:
            found.add(INDEXED[term[1]])
        return
    if head in ("lambda", "forall", "exists") and len(term) == 3:
        found.add(OPERATORS[head])
        params = frozenset(p[0] for p in term[1] if isinstance(p, list) and p)
        expressions_of(term[2], names, found, bound | params)
        return
    if head == "let" and len(term) == 3:
        found.add("Let")
        for binding in term[1]:
            expressions_of(binding[1], names, found, bound)
        expressions_of(term[2], names, found, bound | frozenset(b[0] for b in term[1]))
        return
    if isinstance(head, list):
        # `((as f sorts) args)`, `((_ is C) e)`, `((as const (Array K V)) d)`, `((_ to_fp e s) m a)`
        inner = head
        if inner[:1] == ["as"] and len(inner) == 3:
            if inner[1] == "const":
                found.add("FiniteMap")
            elif inner[1] == "tuple":
                found.add("Tuple")
            else:
                inner = inner[1]
        if isinstance(inner, list) and inner[:1] == ["_"] and len(inner) > 1:
            if inner[1] == "to_fp":
                found.add("FPCast" if len(args) == 2 else "FPFromBinary")
            elif inner[1] in INDEXED:
                found.add(INDEXED[inner[1]])
        elif isinstance(inner, str):
            expressions_of([inner] + args, names, found, bound)
            return
    elif head == "-":
        found.add("UMinus" if len(args) == 1 else "Minus")
    elif head == "/":
        literal = all(isinstance(a, str) and re.fullmatch(r"\d+(\.\d+)?", a) for a in args)
        found.add("FractionLiteral" if literal else "Division")
        if literal:
            return
    elif head in OPERATORS:
        found.add(OPERATORS[head])
    elif head in names and head not in bound:
        found.add(names[head])
    else:
        # a variable of function values, applied
        found.add("Application")
        found.add("Variable")
    for a in args:
        expressions_of(a, names, found, bound)


PROPOSITIONAL = {"and": "PropAnd", "or": "PropOr", "=>": "PropImplies", "=": "PropEquals"}


def inserts_lambda(term):
    """Whether the set term inserts a lambda."""
    if not isinstance(term, list) or not term:
        return False
    if term[0] == "insert":
        return any(isinstance(e, list) and e[:1] == ["lambda"] for e in term[2:]) or \
            inserts_lambda(term[1])
    if term[0] in ("union", "intersection", "setminus"):
        return any(inserts_lambda(e) for e in term[1:])
    return False


def propositions_of(term, found, extensional):
    """Adds to `found` the propositional constructors that the reader of the checker makes of
    `term`, and says whether `term` is a proposition for it (`Inox.Input.isProp`)."""
    if not isinstance(term, list) or not term:
        return False
    head, args = term[0], term[1:]
    if head in ("forall", "exists") and len(term) == 3:
        propositions_of(term[2], found, extensional)
        if head == "exists":
            # read as the negation of the quantifier of the negation of its body
            found.add("PropNot")
        return True
    if head == "lambda" and len(term) == 3:
        propositions_of(term[2], found, extensional)
        return False
    if head == "let" and len(term) == 3:
        for binding in term[1]:
            if isinstance(binding, list) and len(binding) == 2:
                propositions_of(binding[1], found, extensional)
        return propositions_of(term[2], found, extensional)
    props = [propositions_of(a, found, extensional) for a in args]
    if not isinstance(head, str):
        propositions_of(head, found, extensional)
        return False
    if head == "not" and len(args) == 1:
        if props[0]:
            found.add("PropNot")
        return props[0]
    if head in PROPOSITIONAL and len(args) >= 2:
        if any(props):
            found.add(PROPOSITIONAL[head])
            return True
        if head == "=" and extensional and any(
                isinstance(a, list) and a[:1] == ["lambda"] for a in args):
            found.add("ExtEquals")
            return True
        return False
    if head == "member" and len(args) == 2 and extensional and \
            isinstance(args[0], list) and args[0][:1] == ["lambda"]:
        found.add("ExtElementOfSet")
        return True
    if head == "subset" and len(args) == 2 and extensional and \
            any(inserts_lambda(a) for a in args):
        found.add("ExtSubsetOf")
        return True
    if head == "ite" and len(args) == 3:
        if props[0]:
            found.add("PropIf")
        return props[1] or props[2]
    if head == "assume" and len(args) == 2:
        if props[0]:
            found.add("PropAssume")
        return props[1]
    return False


def certificate_cells(certificate):
    """The entries that a certificate has, by kind."""
    found = {"expression": set(), "rule": set(), "step": set()}

    def steps(term):
        if isinstance(term, list):
            if term[:1] == ["steps"]:
                for s in term[1:]:
                    if isinstance(s, list) and s and isinstance(s[0], str):
                        found["step"].add(s[0])
            for t in term:
                steps(t)

    # as `Inox.Joined.readInput` tells where the equalities of functions are extensional
    extensional = not any(
        isinstance(section, list) and section[:1] == ["simplifications"]
        and ["function-equality", "none"] in section for section in certificate)

    def expressions(term, names, bound=frozenset()):
        expressions_of(term, names, found["expression"], bound)
        propositions_of(term, found["expression"], extensional)

    for section in certificate:
        if not isinstance(section, list) or not section:
            continue
        if section[0] == "rules":
            for rule in section[1:]:
                if isinstance(rule, list) and rule and isinstance(rule[0], str):
                    found["rule"].add(rule[0])
        elif section[0] == "input":
            definitions = next((s[1:] for s in section[1:]
                                if isinstance(s, list) and s[:1] == ["definitions"]), [])
            names = declared(definitions)
            for d in definitions:
                if isinstance(d, list) and d[:1] in (["define-fun"], ["define-fun-rec"]):
                    if isinstance(d[1], list) and d[1][:1] == ["par"]:
                        d = [d[0]] + d[1][2]
                    if len(d) == 5:
                        params = frozenset(p[0] for p in d[2])
                        expressions(d[4], names, params)
            for s in section[1:]:
                if isinstance(s, list) and s[:1] == ["constraint"] and len(s) > 1:
                    expressions(s[1], names)
        steps(section)
    return found


def answers_cells(directory):
    """For each file of answers of `directory`, the entries that its certificates have."""
    cells = {}
    for path in sorted(Path(directory).iterdir()):
        if path.suffix != ".txt":
            continue
        found = {"expression": set(), "rule": set(), "step": set()}
        for part in path.read_text(encoding="utf-8", errors="replace").split("(inox-certificate")[1:]:
            parsed = sexps("(" + part)
            if parsed and isinstance(parsed[0], list):
                for kind, names in certificate_cells(parsed[0]).items():
                    found[kind] |= names
        cells[path.name] = found
    return cells


def check_witnesses(rows, directory, errors):
    corpus = [line.strip() for line in read(ROOT / "proofs" / "certificates" / "corpus.txt").splitlines()
              if line.strip() and not line.startswith("#")]
    cells = answers_cells(directory) if directory else None
    for (kind, name), (_, note, witness) in rows.items():
        if not witness:
            if not note:
                errors.append(f"{kind} {name} has no witness, and no note that says why")
            continue
        if f"src/it/resources/regression/{witness}" not in corpus:
            errors.append(f"the witness {witness} of {kind} {name} is not a file of the corpus")
        elif cells is not None:
            suffix = witness.replace("/", "_") + ".txt"
            files = [f for f in cells if f.endswith(suffix)]
            if not files:
                errors.append(f"the witness {witness} of {kind} {name} has no answers in {directory}")
            elif not any(name in cells[f][kind] for f in files):
                errors.append(f"no certificate of the witness {witness} has the {kind} {name}")


# Informational metrics computed directly from the Lean sources (not gated by coverage.tsv)

TY_LK = {
    "IntegerType": (".int", ""),
    "BooleanType": (".bool, .prim", "Also lowered at `.prim`."),
    "UnitType": (".unit", "Lowered to the empty tuple `()`."),
    "CharType": (".char", "Lowered to unsigned 16-bit bit-vectors."),
    "RealType": (".real", ""),
    "StringType": (".str, .prim", "Also lowered at `.prim`."),
    "BVType": (".bv, .sbv", "Signed function parameters/results may use `.sbv`."),
    "FPType": (".fp", "Lowered to unsigned bit-vectors of `e + s` bits."),
    "RoundingModeType": (".rm", "Lowered to unsigned 3-bit rounding-mode codes."),
    "TypeParameter": (".wrap", "Uninterpreted sorts wrap integers in a datatype."),
    "TupleType": (".tuple", ""),
    "SetType": (".mset", "`.mset` relates sets by their members, whatever their order."),
    "BagType": ("none", "Covered via the datatype encoding in `BagInput/`."),
    "MapType": (".mmap", "`.mmap` relates maps by their lookups, whatever the order of their entries."),
    "FunctionType": (".code, .fn", "`.code` for integer codes, `.fn` for closures."),
    "ADTType": (".data", ""),
    "RefinementType": ("erased", "Unwrapped to its base type in `kindOfTy` and `lowSetTy`; refinements are checked separately."),
    "PropType": ("none", "Propositional connectives are tracked on `Expr` (`Prop*`)."),
    "PiType": ("none", "Dependent function types have no lowered kind."),
    "SigmaType": ("none", "Of the kind of the tuple of its components (`kA_sigma`, `ekOf_sigma`)."),
}

LOWER_MISSING_NOTES = {
    "Error": "Lowered to an unsatisfiable `Assume` in `Lowered/Relation.lean`, not in `Lower.lower`.",
    "FiniteBag": "Handled through the datatype encoding in `BagInput/`.",
    "BagAdd": "Handled through the datatype encoding in `BagInput/`.",
    "MultiplicityInBag": "Handled through the datatype encoding in `BagInput/`.",
    "BagIntersection": "Handled through the datatype encoding in `BagInput/`.",
    "BagUnion": "Handled through the datatype encoding in `BagInput/`.",
    "BagDifference": "Handled through the datatype encoding in `BagInput/`.",
    "PropAnd": "Lowered in `Joined/PropLink.lean`.",
    "PropOr": "Lowered in `Joined/PropLink.lean`.",
    "PropImplies": "Lowered in `Joined/PropLink.lean`.",
    "PropNot": "Lowered in `Joined/PropLink.lean`.",
    "PropEquals": "Lowered in `Joined/PropLink.lean`.",
    "PropIf": "Lowered in `Joined/PropLink.lean`.",
    "ExtEquals": "Lowered in `Joined/PropLink.lean` and `Joined/FalseProps.lean`.",
    "ExtElementOfSet": "Lowered in `Joined/PropLink.lean` and `Joined/FalseProps.lean`.",
    "ExtSubsetOf": "Lowered in `Joined/PropLink.lean` and `Joined/FalseProps.lean`.",
}


def lean_block(text, header):
    """Body of a top-level Lean definition starting with `header`."""
    m = re.search(
        rf"^{re.escape(header)}.*?\n(.*?)^(?=(?:def |partial def |theorem |inductive |structure |end\b|mutual\b|/--|#))",
        text, re.S | re.M,
    )
    if not m:
        sys.exit(f"coverage: `{header.strip()}` not found")
    return m.group(1)


def types():
    text = read(ROOT / "proofs" / "semantics" / "Inox" / "Semantics.lean")
    m = re.search(r"^inductive Ty : Type where\n(.*?)^(?!\s*(\||/--|--|$))", text, re.S | re.M)
    if not m:
        sys.exit("coverage: `inductive Ty` not found in the semantics")
    return re.findall(r"^\s*\| (\w+)", m.group(1), re.M)


def lk_constructors():
    text = read(LEAN / "Inox" / "Lowered" / "Kinds.lean")
    m = re.search(r"^inductive LK where\n(.*?)^(?=(?:mutual\b|def |theorem |inductive |structure |end\b))", text, re.S | re.M)
    if not m:
        sys.exit("coverage: `inductive LK` not found in Lowered/Kinds.lean")
    return set(re.findall(r"^  \| (\w+)", m.group(1), re.M))


def read_sort_tys(ty_list):
    text = read(LEAN / "Inox" / "Reading.lean")
    ty_set = set(ty_list)
    body = lean_block(text, "def readSortTy ")
    found = {c for c in re.findall(r"\.(\w+)", body) if c in ty_set}
    if "fpSortTy" in body:
        fp_body = lean_block(text, "def fpSortTy ")
        found |= {c for c in re.findall(r"\.(\w+)", fp_body) if c in ty_set}
    return found


def source_kinds(ty_list):
    text = read(LEAN / "Inox" / "Source.lean")
    ty_set = set(ty_list)
    body = lean_block(text, "def kind ")
    found = {}
    parts = re.split(r"(?m)^  \| ", body)
    for part in parts[1:]:
        hm = re.match(r"\.(\w+)\b", part)
        if not hm or hm.group(1) not in ty_set:
            continue
        km = re.search(r"\bsome\s+(?:\(\.(\w+)|\.(\w+))", part)
        if km:
            found[hm.group(1)] = f".{km.group(1) or km.group(2)}"
    return found


def read_pure_exprs(expr_list):
    text = read(LEAN / "Inox" / "Reading.lean")
    expr_set = set(expr_list)
    bodies = [lean_block(text, "def readPure ")]
    seen = {"readPure"}
    queue = list(bodies)
    while queue:
        body = queue.pop()
        for helper in ("readScalar", "scalarLit", "roundingMode", "scalarOp1", "scalarOp2", "scalarOp3"):
            if helper not in seen and re.search(rf"\b{helper}\b", body):
                seen.add(helper)
                hbody = lean_block(text, f"def {helper} ")
                bodies.append(hbody)
                queue.append(hbody)
    found = set()
    for body in bodies:
        found |= {
            c for pair in re.findall(r"(?:pure|some)\s+\(\.(\w+)|(?:pure|some)\s+\.(\w+)", body)
            for c in pair if c in expr_set
        }
    return found


def lower_exprs(expr_list):
    text = read(LEAN / "Inox" / "Lowered" / "Lower.lean")
    expr_set = set(expr_list)
    body = lean_block(text, "def lowerStep ")
    found = set()
    for line in body.splitlines():
        if re.match(r"^  \| ", line):
            lhs = line.split("=>")[0]
            for alt in lhs.split("|"):
                m = re.match(r"^\s*\.(\w+)\b", alt)
                if m and m.group(1) in expr_set:
                    found.add(m.group(1))
    return found


def certify_arms():
    text = read(LEAN / "Inox" / "Certify" / "Check.lean")
    # Strip block comments and line comments so prose mentioning "arm" is ignored
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*$", "", code, flags=re.M)
    def_starts = list(re.finditer(r"^def (\w+)\b", code, re.M))
    arms = []
    for i, m in enumerate(def_starts):
        fn = m.group(1)
        if fn == "arm":
            continue
        start = m.start()
        end = def_starts[i + 1].start() if i + 1 < len(def_starts) else len(code)
        body = code[start:end]
        pos = 0
        while True:
            am = re.search(r"^\s+arm\s+", body[pos:], re.M)
            if not am:
                break
            cur = pos + am.end()
            if cur < len(body) and body[cur] == "(":
                depth = 0
                j = cur
                while j < len(body):
                    if body[j] == "(":
                        depth += 1
                    elif body[j] == ")":
                        depth -= 1
                        if depth == 0:
                            cond = " ".join(body[cur + 1:j].split())
                            end_cond = j + 1
                            break
                    j += 1
                else:
                    break
            else:
                cm = re.match(r"(\S+)", body[cur:])
                if not cm:
                    break
                cond = cm.group(1)
                end_cond = cur + cm.end()
            qm = re.search(r'"([^"]*)"', body[end_cond:])
            msg = qm.group(1) if qm else ""
            arms.append((fn, cond, msg))
            pos = end_cond + (qm.end() if qm else 0)
    return arms


def tag_checks():
    text = read(LEAN / "Inox" / "Certify" / "Rules.lean")
    m = re.search(r"^def tagCheckList : List TagCheck :=\s*\[(.*?)\]", text, re.S | re.M)
    if not m:
        sys.exit("coverage: `def tagCheckList` not found in Certify/Rules.lean")
    return [
        (tag.strip(), chk, snd)
        for tag, chk, snd in re.findall(
            r"\{\s*tag\s*:=\s*(.*?),\s*check\s*:=\s*(\w+),\s*sound\s*:=\s*(\w+)[^}]*\}",
            m.group(1),
            re.S,
        )
    ]


def informational_sections(expr_list):
    out = []
    ty_list = types()
    lks = lk_constructors()
    rst = read_sort_tys(ty_list)
    sk = source_kinds(ty_list)
    rp = read_pure_exprs(expr_list)
    ll = lower_exprs(expr_list)
    arms = certify_arms()
    tcs = tag_checks()

    # Validate TY_LK references against inductive LK in Lowered/Kinds.lean
    for t, (lk_desc, _) in TY_LK.items():
        for ctor in re.findall(r"\.(\w+)", lk_desc):
            if ctor not in lks:
                sys.exit(f"coverage: TY_LK maps {t} to .{ctor}, which is not in Lowered.LK")

    n_lk = sum(1 for t in ty_list if TY_LK.get(t, ("none", ""))[0] not in ("none", "erased"))
    n_erased = sum(1 for t in ty_list if TY_LK.get(t, ("none", ""))[0] == "erased")
    n_none = sum(1 for t in ty_list if TY_LK.get(t, ("none", ""))[0] == "none")

    out += [
        "## Types of the semantics",
        "",
        "Informational table computed from the Lean sources (not gated by `coverage.tsv`): "
        "all constructors of `Ty` in `proofs/semantics/Inox/Semantics.lean` across "
        "`Input.readSortTy` (with `fpSortTy`), `Source.kind`, and `Lowered.LK` "
        f"({len(lks)} `LK` constructors in `Inox/Lowered/Kinds.lean`). "
        f"{len(ty_list)} in all: {len(rst)} in `Input.readSortTy`, {len(sk)} in `Source.kind`, "
        f"{n_lk} with `Lowered.LK` ({n_erased} erased, {n_none} none).",
        "",
        "| Type | `Input.readSortTy` | `Source.kind` | `Lowered.LK` | Note |",
        "| --- | --- | --- | --- | --- |",
    ]
    for t in ty_list:
        in_rst = "yes" if t in rst else "no"
        in_sk = f"`{sk[t]}`" if t in sk else "none"
        lk_desc, note = TY_LK.get(t, ("unknown", ""))
        lk_cell = ", ".join(f"`{p}`" for p in lk_desc.split(", ")) if lk_desc.startswith(".") else lk_desc
        out.append(f"| `{t}` | {in_rst} | {in_sk} | {lk_cell} | {note} |")
    out.append("")

    rp_list = [e for e in expr_list if e in rp]
    out += [
        "## `Input.readPure` coverage",
        "",
        "Informational table computed from `def readPure` (and its helpers `readScalar`, "
        "`scalarLit`, `roundingMode`, `scalarOp1`, `scalarOp2`, `scalarOp3`) in "
        "`proofs/lean/Inox/Reading.lean`. "
        f"{len(rp_list)} / {len(expr_list)} `Expr` constructors are accepted in refinement predicates "
        f"({len(expr_list) - len(rp_list)} not accepted).",
        "",
        "| Name | Accepted |",
        "| --- | --- |",
    ]
    for e in rp_list:
        out.append(f"| `{e}` | yes |")
    out.append("")

    ll_covered = [e for e in expr_list if e in ll]
    ll_missing = [e for e in expr_list if e not in ll]
    out += [
        "## `Lower.lower` executable coverage",
        "",
        "Informational table computed from the top-level match arms of `def lowerStep` in "
        "`proofs/lean/Inox/Lowered/Lower.lean`. "
        f"{len(ll_covered)} / {len(expr_list)} `Expr` constructors have an executable lowering arm "
        f"({len(ll_missing)} omitted below, falling through to `none`).",
        "",
        "| Omitted `Expr` | Note |",
        "| --- | --- |",
    ]
    for e in ll_missing:
        out.append(f"| `{e}` | {LOWER_MISSING_NOTES.get(e, '')} |")
    out.append("")

    arm_counts = {}
    for fn, _, _ in arms:
        arm_counts[fn] = arm_counts.get(fn, 0) + 1
    arm_summary = ", ".join(f"{n} in `{fn}`" for fn, n in arm_counts.items())
    out += [
        "## Zero-trust `certify` arm summary",
        "",
        "Informational summary computed from `proofs/lean/Inox/Certify/Check.lean` "
        "(`certify` / `certifyWhy`) and `tagCheckList` in `proofs/lean/Inox/Certify/Rules.lean`. "
        f"{len(arms)} theorem arms ({arm_summary}) and {len(tcs)} tag checks.",
        "",
        "| Function | Condition | Verdict |",
        "| --- | --- | --- |",
    ]
    for fn, cond, msg in arms:
        cond_esc = cond.replace("|", "\\|")
        out.append(f"| `{fn}` | `{cond_esc}` | {msg} |")
    out += [
        "",
        "### `tagCheckList`",
        "",
        "| Tag | Check | Soundness theorem |",
        "| --- | --- | --- |",
    ]
    for tag, chk, snd in tcs:
        out.append(f"| `{tag}` | `{chk}` | `{snd}` |")
    out.append("")
    return out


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
    args = sys.argv[1:]
    check_witnesses(rows, args[args.index("--answers") + 1] if "--answers" in args else None, errors)

    out = ["# What the checker covers of what Inox can emit", "",
           "Written by [`coverage.py`](../coverage.py) from the sources and from",
           "[`coverage.tsv`](../coverage.tsv), which CI checks against each other: an expression,",
           "a kind of rule or a rule of a step that Inox has and that this page doesn't list",
           "fails the build. A state says that the checker has a case for the entry, not that",
           "every use of it is covered. The witness of an entry is a file of the",
           "[corpus](../../certificates/corpus.txt), under `src/it/resources/regression`, one of",
           "whose certificates has it: CI checks that it does, on the certificates that Inox",
           "prints. The later sections (`Types of the semantics`, `Input.readPure`,",
           "`Lower.lower`, and `certify` arms) are informational summaries computed directly",
           "from the Lean sources.", ""]
    for kind, title, source in SECTIONS:
        names = found[kind]
        counts = {}
        for name in names:
            s = state(kind, name)
            counts[s] = counts.get(s, 0) + 1
        summary = ", ".join(f"{counts[s]} {s}" for s in sorted(counts, key=lambda s: s == "none"))
        out += [f"## {title}", "", f"{source} {len(names)} in all: {summary}.", "",
                "| Name | State | Witness | Note |", "| --- | --- | --- | --- |"]
        for name in names:
            _, note, witness = rows.get((kind, name), ("", "", ""))
            shown = f"`{witness}`" if witness else "none"
            out.append(f"| `{name}` | {state(kind, name)} | {shown} | {note} |")
        out.append("")
    out += informational_sections(found["expression"])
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
