# The certificate checker in Lean

`inox-check` checks the certificates that Inox prints for its unsat answers
(see [their format](../../src/main/scala/inox/solvers/certificates/README.md)),
as the [Scala checker](../certificates/README.md) does, and has
[Logos](https://github.com/cvc5/logos) check their proofs. Logos is the checker
of cvc5's CPC proofs that is written in Lean and proved sound there, so that
what `inox-check` accepts comes with a theorem.

```sh
inox --solvers=smt-cvc5 file.smt3 > answers.txt   # the file has a (get-proof)
cd proofs/lean && lake build
.lake/build/bin/inox-check answers.txt
```

It accepts a certificate when:

- its rules account for its script ([`Inox/Checker.lean`](Inox/Checker.lean)):
  each rule is an instance of its kind and builds the asserts that it names,
  every assert is named by a rule or is an assumption, each fresh symbol is
  introduced once (as in the Scala checker, also the lambdas whose bodies
  templates are and the symbols that instances of expressions `(= p e)`
  define, which instances may define again as the Scala checker allows,
  `Facts`), and the proof only assumes asserts of the script. Clauses
  are compared as text, up to how cvc5 prints testers (`(is C e)` for
  `((_ is C) e)`) and the insertion of several elements into a set
  (`(set.insert a (set.insert b s))` for `(set.insert a b s)`), and the clauses of an instance of a template once their
  conjunctions and disjunctions are built as the solver builds them, with
  the values of its parameters (`simplified`): the Scala checker compares
  them up to a normal form of their connectives;
- Logos finds its proof `correct` ([`Inox/Accept.lean`](Inox/Accept.lean)).

A proof with trusted steps, which cvc5 gives where it can't prove a step, as
of most constraints over floating-point numbers, is refused unless the checker
is run with `--trusted` (so is `inox-solution`). Logos then reads each trusted
step as an assumption of what it concludes, and `TermSteps.check` takes these
as assumptions of the proof besides the clauses. The theorems that rest on the
proof (from `no_good_model_of_accept` to `no_input_solution_rules`) take as a
hypothesis that what they conclude holds in every model
(`TermSteps.TrustedHold`), which holds of a proof without any.

Logos reads neither the constant arrays of SMT-LIB, `((as const (Array K V))
v)`, nor floating-point numbers. Before Logos reads a proof and the clauses,
the checker makes each of these a symbol that the proof declares
([`Inox/Opaque.lean`](Inox/Opaque.lean), `Checked.abstracted`): a constant
array the application `(inox.const v)` of a function of the sort of its values
to that of the arrays, a floating-point sort `(_ FloatingPoint e s)` the sort
of the bit-vectors of its bits `(_ BitVec e+s)` and `RoundingMode` that of the
bit-vectors of 3 bits, a literal, a special value or a rounding mode a constant
of these sorts, and an operation on floating-point numbers the application of a
function of the sorts of its operands, named after the formats of its operands,
which the bit-vectors don't tell apart (`inox.fp.lt!8!24` for `fp.lt` on
`Float32`, `inox.to_fp!11!53!8!24` for `(_ to_fp 11 53)` of a `Float32`).
Logos tells functions of one name apart
by their sorts. It reads these symbols as uninterpreted ones, so that a step
that needs what they mean is not one it checks: cvc5 gives the steps about
floating-point numbers as trusted ones, and the step of the rule
`arrays-select-const`, whose conclusion is its argument, becomes one. What
these trusted steps conclude doesn't hold in every model, only in those where
the symbols mean what SMT-LIB says: the checker makes them facts of the kind
`Trusted` (`termSteps`), which the theorems take as hypotheses as they take the
other facts (`hfacts`), and doesn't refuse them without `--trusted`
(`Checked.trustedSteps`).

Three kinds of symbols of cvc5 about floating-point numbers are made symbols of
their own in the same way. The skolems that cvc5 introduces when it reduces
floating-point numbers to bit-vectors (`(@fp.SIGN (_ BitVec 1))`, printed
without the term they are the sign of, so that two of them can't be told apart)
are each a constant of its own, `inox.fpsk!i`; the checker adds steps that make
them values at which the facts about them hold, where some values do
(`witnessSteps`), so that they are no more than that. The bits of a rounding mode
in that reduction, `(@fp.RMBITBLAST r)`, are the application of a function of its
own, `inox.fprmbits`, from the rounding modes to the bit-vectors of 5 bits. The
functions of cvc5 that give the values SMT-LIB leaves unspecified, of `fp.to_real`
of the infinities and NaN, and of `fp.to_ubv` and `fp.to_sbv` out of range, which
cvc5 writes as `(_ (@const i (-> … R)) x …)`, for instance `(fp.to_real x)` as
`(fp.to_real_total x (_ (@const i (-> (_ FloatingPoint e s) Real)) x))`, are each
a function of its own, `inox.fpfn!i` followed by its sorts (`inox.fpfn!i!e!s!Real`),
and the total forms that take them (`fp.to_real_total`, `fp.to_sbv_total`,
`fp.to_ubv_total`) operations as the others are.

What the checker trusts without `--trusted` is thus exactly what cvc5's trusted
steps conclude of these symbols: of the operations on floating-point numbers, of
their skolems, of the bits of the rounding modes and of the values that SMT-LIB
leaves unspecified, and of the constant arrays (`arrays-select-const`). Each
such step is a fact of the kind `Trusted`, which `inox-check` counts (the
trusted steps of what it prints) and the theorems take as a hypothesis; every
other trusted step still needs `--trusted`. A term whose sorts the abstraction
doesn't find stays as it is, and Logos refuses to read it.

A constant map of the input, `(FiniteMap [] d K V)` of primitive keys and
values, is lowered to the call of the function that Logos reads `inox.const`
with (`Lowers.constMap`), a free function of the query from the sort of `V` to
the maps of `K` and `V` (`constCheck`, `Link.cs`), whose graph is the constant
map of its argument (`Inox.Lowered.constG`, `const_graph`), so that the call
evaluates to the constant map of what `d` is lowered to (`ConstOk`). The facts
of `arrays-select-const` then say what this graph gives.

With `--rules`, it checks the rules only. With `--terms`, it also checks the
rules on the terms that Logos reads, and prints which facts it covers (see
below); `--remaining` also prints the facts that remain. With `--meanings`, it
compares the meaning that the `where` of each template gives a typing marker with
the unfolding of the marker's type, as Inox's template generator builds it
([`Inox/TypingMeaning.lean`](Inox/TypingMeaning.lean)), and prints how many
match, by kind of type and mode, and those that don't. Nothing relies on it yet:
it measures what the theorem that gives the markers the meaning of their types
will cover.
`check.sh DIR [JOBS] [FLAGS]` runs it on the files of `DIR`, which is what CI
does on the corpus of the Scala checker, with `--terms` (the `certificates`
job).

## The files are modules

Every file is a module (`module`, in Lean's module system): what its importers read of it is what
its `public section` states, with the bodies of its definitions (`@[expose]`) and without its proofs,
so that a change of a proof recompiles its file only, and not those that import it. A new file starts
as the others do:

```lean
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section
```

`import all M` also gives what `M` keeps to itself: the functions that the compiler doesn't expose
(those that recurse on a measure, `where` helpers of theorems), which a proof that unfolds them needs.

## The parts of this description

- [What is proved](doc/proved.md): what `inox-check` checks and the theorems about the script of a certificate.
- [The bridge to the semantics](doc/bridge.md): how the terms that Logos reads relate to the semantics of Inox: the fragment, the translation, the intended model.
- [The theorems of the bridge](doc/bridge-proved.md): the verdict on a certificate, the modules of the bridge, and how `inox-solution` runs their checks.
- [The rules of the unrolling](doc/rules.md): how the facts of a script are shown to hold in the intended model of a solution.
- [The input and the encoders](doc/input.md): what is checked and proved between the input of a certificate and the script: the encoders, the steps of the simplification, function values, the lowering to the query.
- [What the checker covers of what Inox can emit](doc/coverage.md): each expression of the semantics, kind of rule and rule of a step of the simplification, with what the checker has of it; written and checked by [`coverage.py`](coverage.py).
- [Which clauses of Inox the checker is proved to accept](doc/accepted-rules.md): for each kind of rule of the unrolling, the theorem that says so, or what is missing.
- [The lowering of the input to the query](doc/lowering.md): what expressions, types and values are lowered to, the theorems about it, and how the link reads and checks it.
- [Plan, status and next steps](doc/plan.md): the state of the work on these proofs.
- [What is not proved yet](doc/not-proved.md): what the theorems assume, of Logos, of the oracle, of the functions of the input that assume propositions about function values (`AssumptionsAlike`) and of the interpretations, and what they leave out: the rules, the input and the encoders, the link between the proof and the script.
