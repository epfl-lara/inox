# What is not proved yet

The theorem of an UNSAT answer in [`semantics.md`](../../semantics.md) is
`no_input_solution` ([The input and the encoders](input.md)): the input of the
certificate has no solution. Its hypotheses are checks that are computed,
besides those on Logos and on the oracle (below), and
`inox-solution --input` says of each certificate which of them hold. A
certificate then gets the theorem, or one of its variants for an input of a
particular shape (`no_input_solution_of_false`, `no_input_solution_bags`, those
of [`LamInput.lean`](../Inox/LamInput.lean)), or one of three lesser answers,
which are what is left. [`measure.sh`](../measure.sh) counts them over the
answers of the test suite, as the `Lean checker on the regression suite` workflow
does.

- **The facts that the check doesn't cover.** Each clause of the certificate
  that is neither an equation, a base clause nor the clause of a step that
  introduces a fresh symbol is a fact, which has to hold where the input has a
  solution. The check covers the unfoldings of the defining equations, the
  clauses of instances that hold by the meanings of their symbols, and the
  facts that hold as they are ([What is proved](proved.md),
  [the clauses about lambdas](input.md#the-clauses-about-lambdas-that-the-check-takes)).
  Where it doesn't cover a fact, only `no_input_solution_tr` applies, which
  takes that the fact holds as a hypothesis (`InputTrusted`), and
  `inox-solution` counts these facts by the kinds of their rules and the tags
  of their clauses. On the suite they are: the typings of function values, of
  sets and of values of datatypes with invariants (`typing holds`,
  `typing result`, `root holds`, `type-adttype guarded`,
  `type-set-type assumption`); the unfoldings of bodies of lambdas, and of
  bodies of functions under quantifiers or assumptions (`lambda body`,
  `function body`, `assume holds`, `uninterpreted-call refinement`); instances
  of quantifiers (`forall body`); and rules about function values
  (`DispatchFailure`, `Witness`, `LambdaEquality`, `SameLambda`) and `Enables`.
- **The inputs that the lowering doesn't relate to the query.** Where the input
  is read and the certificate is in the fragment, but `linkCheck` doesn't
  relate the input after its simplification to the query that Logos reads,
  only `no_input_solution_lowered` applies, which also takes as a hypothesis
  that a solution of the input gives one of the query (`LowerTrusted`). This is
  the answer of most certificates of the suite that don't get the theorem. The
  expressions that the lowering has no case for, and the steps of the
  simplification that no theorem covers, are the `none` of the
  [coverage](coverage.md); a certificate may also fail the link though each of
  its expressions has a case, where the query is not what its constraints are
  lowered to, or the typing of a variable or the dispatcher of a function
  variable is not the one that the link expects, and `inox-solution` says which.
- **The inputs that are not read.** A certificate whose input has a sort, a
  parameter or an expression that [`Input.lean`](../Inox/Input.lean) doesn't
  read gets no theorem about its input, only those about the query that Logos
  reads (`no_solution_of_reached` and its variants); `inox-solution` says what
  is not read. So does a certificate outside the fragment of `sourceCheck`
  (functions of `Unit`, the constant arrays that Logos reads as declared
  symbols).
- **The hypotheses on Logos.** The theorems take the
  soundness of Logos (`LogosSound`) and that its evaluation preserves types
  (`LogosTyping`), which [`Inox/Closed.lean`](../Inox/Closed.lean) discharges
  with the proofs of Logos. They also take an oracle of the semantics, which
  answers for the quantifiers over values and for typing, that answers as the
  semantics defines (`O.Sound`), alike on equivalent function values
  (`O.Respects`), and `true` only to well-founded questions of typing
  (`O.TypingWF`). These are not hypotheses on the certificate:
  [`Inox/Intended.lean`](../Inox/Intended.lean) builds the oracle that the
  semantics means (`Oracle.intended`) and proves the three, and that every
  sound oracle agrees with it on the well-founded questions
  (`Oracle.Sound.answer_intended`); `no_input_solution_intended`
  ([`Inox/Joined/Oracle.lean`](../Inox/Joined/Oracle.lean)) is
  `no_input_solution` of that oracle, with no hypothesis on it.
- **Longer cycles of `Enables` rules.** A cycle where a target reaches a
  definition that enables it only through other definitions or targets
  (`bs := (and d s)`, `(=> m s)`, `(=> bs2 m)`, `bs2 := (and d2 x)`,
  `d2 := (or bs y)`) has no order in which each step is fresh. Its targets
  would need to be introduced together, as the least model of the `Enables`
  clauses of the cycle given the definitions, which are monotone in them. Until
  then the clauses of such a cycle are facts that the check doesn't cover
  (`Enables`), as in the first item.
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
  meanings of the template's symbols (`unfoldB`, the clauses of instances,
  `reachedCheck`) or which `no_input_solution_tr` trusts and counts among the
  facts it doesn't cover. A clause that is not one of its source is then
  not covered, so that `no_input_solution` doesn't apply and
  `no_input_solution_tr` counts it as trusted: it is never relied on
  unchecked. What remains is
  covering those facts, as the first item says.
- **The input and the encoders.** The checker checks that each encoded
  constraint of the certificate's input is what the encoders that the
  certificate names make of its constraint, and relates the input after its
  simplification to the query that Logos reads, so that
  `no_input_solution` says that the input has no solution where its checks
  hold. [The input and the encoders](input.md) says what is checked and
  proved of each part. The theorem trusts none of the encoders: it is about
  the input as it is, with its propositions and merges of maps, and about the
  encoded input only for bags, where a solution of the input gives one of it
  (`no_input_solution_bags`). What is left: bags in inputs with functions or
  datatypes of their own, or of other elements than integers; nothing relates
  the encoded constraints to the sources of the templates; and the constructs
  that the lowering doesn't relate, whose certificates trust their lowering
  (`no_input_solution_lowered`) or the facts that the check doesn't cover
  (`no_input_solution_tr`).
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
  the input has no solution (`no_input_solution` and its variants) has these
  checks as hypotheses, and none mentions the script's own text.

As for Logos itself: its parser is not verified, it doesn't read the constant
arrays of Inox's maps and bags, which are in cvc5's expert signature (the
checker then checks the rules, and Ethos the proof), and it reports a proof
outside of what its theorem covers as `incomplete`, which `inox-check` refuses.
