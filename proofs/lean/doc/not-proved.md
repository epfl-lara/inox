# What is not proved

The theorem of an UNSAT answer in [`semantics.md`](../../semantics.md) is
`certify_sound` ([`Inox/Certify/Sound.lean`](../Inox/Certify/Sound.lean),
[The verdict on a certificate](bridge-proved.md#the-verdict-on-a-certificate)): where `certify`
holds of a certificate and `readInput` reads its input as `R`, then, for all interpretations `is` of
the uninterpreted functions and all values `vs` of the variables, `vs` is not a solution of `R`
with these interpretations (`InputSolution`). `certify` is computed. This page lists what the
theorem assumes, and then why `certify` may not hold.

## What the theorems assume

On Logos:

- `LogosSound`: a proof that Logos finds `correct` shows that its assumptions have no model.
- `LogosTyping`: the evaluation of Logos preserves types and gives canonical values, and the values
  of Booleans are Booleans.

On the oracle, which answers for the quantifiers over values, for typing and for the equality of
function values:

- `O.Sound`: it answers as the semantics defines.
- `O.ExtCoherent`: its answers on extensional equalities are those of their definitions.
- `O.Respects`: it answers alike on equivalent function values.
- `O.TypingWF`, for every program: it answers `true` only to well-founded questions of typing.

On the interpretations and the values:

- `InputRead.InterpsOfTypes`. The contracts of the functions of the input hold
  (`InputRead.ContractsHold`): the body of a function, at arguments of the types of its parameters,
  has values of the type of its result, which the front-end checks for each function. Each
  uninterpreted function without type parameters has an interpretation, and every interpretation
  is a function value of its type.
- `InputRead.CallsChecked`. It asks something only of an input with total functions
  (`--assume-checked`): that function values give results of their result types, also outside the
  domains of their contracts (`ResultsTyped`).

The checker checks neither of these two.

The other forms of the theorem differ in these hypotheses:

| Theorem | Hypotheses on Logos and the oracle | What differs |
|---|---|---|
| `certify_sound` | all the above | |
| `certify_sound_intended` | `LogosSound`, `LogosTyping` | the oracle is `Oracle.intended.extVariant`, which the semantics means and which has the four properties |
| `certify_sound_closed` ([`Inox/Closed.lean`](../Inox/Closed.lean)) | none | that oracle, with the proofs of Logos (the `InoxClosed` target) |
| `certifyTotal_sound` | all the above, and `TypesDetR` of the programs of the input whose functions are total | about `certifyTotal` |

`certify_sound_sem`, `certify_sound_intended_sem` and `certify_sound_closed_sem` conclude that there
is no `DecidedSolution`, and `certify_sound_semantic_all` that there is no `SemanticSolution`.

The input is the input section of the certificate as `readInput` reads it. That it is what Inox was
asked is not proved.

## Why `certify` may not hold

`inox-solution` says of each certificate whether `certify` holds, and otherwise which check fails.
[`measure.sh`](../measure.sh) counts the reasons over the answers of the test suite, as the
`Lean checker on the regression suite` workflow does.

- **Trusted steps.** A proof with trusted steps is refused, which includes the proofs about
  floating-point numbers that cvc5 doesn't check ([README](../README.md)).
- **The facts that no rule covers.** Each clause of the certificate that is neither a defining
  equation, a base clause nor the clause of a step that introduces a fresh symbol is a fact, which
  has to hold in the intended models. Every fact has to be covered by a rule or follow from those
  before it ([rules.md](rules.md)). `inox-solution` counts the others by the kinds of their rules
  and the tags of their clauses.
- **The inputs that the lowering doesn't relate to the query.** The input
  is read and the certificate is in the fragment, but `linkCheck` doesn't
  relate the input after its simplification to the query that Logos reads. The
  expressions that the lowering has no case for, and the steps of the
  simplification that no theorem covers, are the `none` of the
  [coverage](coverage.md); a certificate may also fail the link though each of
  its expressions has a case, where the query is not what its constraints are
  lowered to, or the typing of a variable or the dispatcher of a function
  variable is not the one that the link expects, and `inox-solution` says which.
- **The inputs that are not read.** A certificate whose input has a sort, a
  parameter or an expression that [`Input.lean`](../Inox/Input.lean) doesn't
  read gets no theorem; `inox-solution` says what is not read. So does a certificate outside the fragment of `sourceCheck`
  (functions of `Unit`, the constant arrays that Logos reads as declared
  symbols).
- **Comparisons of functions under intensional equality.** The semantics
  compares functions extensionally, or not at all. An input that compares values
  with functions where `function-equality` is `intensional`, that compares
  elements or keys with functions in bags, maps, intersections or differences, or
  that compares values whose types the reader can't infer, is refused
  (`Inox.PropRead.gaps`).
- **Cycles of `Enables` rules through a value.** Steps that depend on each other are
  introduced together, as the least model of their definitions
  ([`Inox/Rules/Blocks.lean`](../Inox/Rules/Blocks.lean)), where each of them defines a Boolean
  and is monotone in the others. A cycle through a target that starts no call and the definition
  of a value of another sort, or through a negation, isn't covered.
- **The sources of the templates.** The checker lowers the source of every
  template to the syntax of the session, as the Scala checker does
  ([`Lowering.lean`](../Inox/Lowering.lean), a port of
  [`Lowering.scala`](../../src/main/scala/inox/certificates/Lowering.scala)), and
  refuses a certificate with a source that doesn't lower. An error of a source,
  `(error S "message")`, is lowered to an assumption that never holds,
  `(assume false v)` with `v` the `0` or the `false` of its sort, since Logos
  reads the terms of a source, and an error of another sort is refused. Only
  the Scala checker checks that every clause of a template is one of its
  source
  ([`Sources.scala`](../../src/main/scala/inox/certificates/Sources.scala)), and
  the theorems don't need it: the sources give the equations, which the link
  relates to the functions of the input (`funCheck`), and each clause of a
  template is a fact, which the check covers by these equations and the
  meanings of the template's symbols. A clause that is not one of its source is then
  not covered, so that `certify` doesn't hold: it is never relied on
  unchecked.
- **The input and the encoders.** The checker checks that each encoded
  constraint of the certificate's input is what the encoders that the
  certificate names make of its constraint, and relates the input after its
  simplification to the query that Logos reads, so that
  `certify_sound` says that the input has no solution where its checks
  hold. [The input and the encoders](input.md) says what is checked and
  proved of each part. The theorem trusts none of the encoders: it is about
  the input as it is, with its propositions and merges of maps, and about the
  encoded input only for bags, where a solution of the input gives one of it
  (`BagInput.solution_encoded`). What is left: bags in inputs with functions or
  datatypes of their own, or of other elements than integers; nothing relates
  the encoded constraints to the sources of the templates; and the constructs
  that the lowering doesn't relate.
- **The link between the proof and the script.** Nothing is left to prove
  here, but the text of the script is not what the theorems are about. The
  checker checks that each assumption of the proof is the text of an assert of
  the script, up to how cvc5 prints testers (`(is C e)` for `((_ is C) e)`)
  and the insertion of several elements into a set, once the terms that the
  proof defines are in place; that check only refuses a certificate early.
  What the theorems rely on is `TermSteps.check`
  ([`Inox/Terms.lean`](../Inox/Terms.lean)): every assumption of the proof, as
  Logos reads it, is a clause as Logos reads it, or what a trusted step
  concludes ([What is proved](proved.md)). The clauses are related to the
  input by `linkCheck` and `sourceCheck`, so each theorem that concludes that
  the input has no solution has these
  checks as hypotheses, and none mentions the script's own text.

As for Logos itself: its parser is not verified, it doesn't read the constant
arrays of Inox's maps and bags, which are in cvc5's expert signature (the
checker then checks the rules, and Ethos the proof), and it reports a proof
outside of what its theorem covers as `incomplete`, which `inox-check` refuses.
