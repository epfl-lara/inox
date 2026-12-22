# What is proved

[`Inox/Correct.lean`](../Inox/Correct.lean) states what an accepted certificate
gives, from the soundness theorem of Logos:

```lean
theorem unsat_of_accept (sound : LogosSound)
    (certificate : Sexp) (checked : Checked) (assums : List Term) (cmds : CCmdList)
    (hAccept : accept certificate = .ok checked)
    (hParse : parseProof checked.proof = .ok (assums, cmds)) :
    eo_satisfiability (logos_assumption_term assums) false
```

The conjunction of the assumptions of the proof, as Logos reads them, has no
model in the semantics of SMT-LIB that Logos formalizes.

[`Inox/NoModel.lean`](../Inox/NoModel.lean) states it of the assumptions
themselves: no well-formed model makes all of them true.

```lean
theorem no_model_of_accept (sound : LogosSound)
    (certificate : Sexp) (checked : Checked) (assums : List Term) (cmds : CCmdList)
    (hAccept : accept certificate = .ok checked)
    (hParse : parseProof checked.proof = .ok (assums, cmds)) :
    ∀ M, ¬ Satisfies M assums
```

`Satisfies M ts` is that `M` is a well-formed model in which each formula of
`ts` evaluates to true. No model satisfies a list that contains the assumptions
either (`no_model_of_unsat_of_subset`), such as the asserts of the script.

[`Inox/Fresh.lean`](../Inox/Fresh.lean) is a first step towards the rules: the
constraints that introduce a fresh symbol keep a set of constraints satisfiable.
Its key lemma is coincidence (`eval_setConst`): the value of a term does not
depend on the interpretation of a constant it does not mention, provided that
the name of the constant does not start like one of the constants Logos reserves
for partial operators (`@div_by_zero`, `@mod_by_zero`, `@qdiv_by_zero`,
`@oob_seq_nth`, `@wrong_apply_sel_n_m`). The names Logos gives the constants of
a proof, `@u.i` and `@c.i`, never do. From a well-formed model of constraints
that do not mention the symbol, it builds one that also satisfies the
constraints of `Define` (`define_sat`, `define_guarded_sat`), of the root and
hypothesis literals (`root_sat`, `hypothesis_sat`) and of `Enables`
(`enables_sat`).

[`Inox/Extend.lean`](../Inox/Extend.lean) lifts these lemmas to the terms Logos
reads from a proof and to `Satisfies`: a model of a list of assumptions extends
to a model of the list with the clauses of a fresh-symbol rule appended
(`define_extends`, `define_guarded_extends`, `root_extends`,
`hypothesis_extends`, `enables_extends`, and `outside_extends`, whose integer,
real or string is in none of a list of sets, which exists as the sets of Logos
are finite maps and these sorts are infinite), and so to one of the list with the
clauses of a sequence of such steps (`extend_sat`, `no_model_of_extend`). What
a step requires is static and decidable: its constant is not mentioned by the
assumptions before it nor by the other terms of its clauses, and its clauses
have type `Bool`. That clauses of type `Bool` evaluate to Booleans and that a
definition evaluates to a canonical value of its sort is type preservation, a
theorem of Logos's proofs; it is a hypothesis here, `LogosTyping`, which
`Inox/Closed.lean` discharges (`logos_typing`).

The steps may also be facts, which hold in the models that a predicate `Good`
selects (`Step.fact`, `Holds`), when reinterpreting a fresh symbol keeps those
models (`KeepsConst`): then no model that `Good` selects satisfies the base
assumptions, if none satisfies them with the clauses of the steps
(`extend_sat_good`, `no_model_of_extend_good`). `extend_sat` is the case
`Good := True` without facts.

[`Inox/RuleSteps.lean`](../Inox/RuleSteps.lean) ties this to the certificate. It
writes the proof's declarations followed by one `assume` per clause (those of
the query's assumptions, of each rule in order, of the completeness
assumptions, of the definitions of local symbols, then of the source
expressions of the assertions), parses that text with Logos, and makes a step
of each rule: a `Define`, `Hypothesis` or `Root` introduces its literal, the
`Enables` rules of a target together introduce it, and the other rules are
facts. The base clauses `r.base`, those that the models considered satisfy, are
the query's assumptions, the source expressions and the completeness
assumptions (see below). An `Enables` clause `(=> b m)` whose blocker `b` has a
`Define` `(= b rhs)` of which `m` is a conjunct (an operand of `rhs`'s `and`)
is not a blocker of `m`'s step but a derived clause: it holds in every model of
that definition (`holds_derived`), and it comes after the steps. This breaks
the cycles where a conjunction of targets enables one of them
(`bs := (and m0 m2)` with `(=> bs m0)`): `m0` is introduced by its other
blockers, then `bs`, then the clause. `TermSteps.check`
([`Inox/Terms.lean`](../Inox/Terms.lean), which `inox-check --terms` runs) decides
that each fresh-symbol step can follow those before it, that the definition of
each derived clause is among them, and that every assumption of the proof is a
clause. It takes time linear in the size of the clauses, up to hashing:
freshness is decided against the set of the names of the constants that the
clauses before mention (`NamesCover`), and the definitions and the clauses are
looked up in hash sets, whose lemmas make the lookups equalities:

```lean
theorem no_good_model_of_accept (sound : LogosSound) (hty : LogosTyping)
    (Good : SmtModel → Prop) {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true)
    (hkeep : ∀ st ∈ r.fresh, KeepsConst Good st.const)
    (hfacts : FactsHold Good (extend r.base r.fresh) r.facts) :
    ∀ M, Good M → ¬ Satisfies M r.base
```

`termSteps` takes the names `tups` of the datatypes of the script that are read
back as tuples (see `Inox/Source.lean` below). The theorems hold of any names:
they are a hint, and the checks decide whether the reading that they give is
one of the certificate.

What remains is `hfacts`, that each rule that is a fact holds in the models
that the solutions of the query give, and `hkeep`, that those models don't
depend on the fresh symbols: these are about the semantics of Inox.

The clauses of an `Enables` step, `(=> b c)` for each blocker `b`, don't say
that the activation literal `c` holds only if one of its blockers does. The
model that the steps build does have it, since it makes `c` the disjunction of
the blockers and the later steps don't reinterpret them (`Step.Only`,
`extend_sat_only`). `no_good_model_of_accept_only` is the same theorem with the
facts only asked of such models, so that a fact about a call can go from its
activation literal to the blockers of the paths that reach the call:

```lean
    (hfacts : FactsHold (fun M => Good M ∧ ∀ st ∈ r.fresh, st.Only M)
      (extend r.base r.fresh) r.facts) :
```

The theorems without `Total` use it
([`Inox/Reached/Theorem.lean`](../Inox/Reached/Theorem.lean)).

[`Inox/Unfold.lean`](../Inox/Unfold.lean) discharges `hkeep`, and `hfacts` for
the unfoldings of functions without branches, with `Good` the models of the
program's defining equations. The checker keeps the source of each template
that is a function, `(function (f x1 … xn) body)` or the body of the function's
definition that `(definition (f x1 … xn) ..)` instantiates: without the names
of its subterms when it lowers without them, so that each function has one
equation, the body of the input, and with them otherwise. `equations` reads each
`(= (f x1 … xn) body)` with Logos, after the clauses' declarations and those of
the templates' script, without the assumptions of the body, which Logos
doesn't read in a term: `(assume c b)` is `b`. The equation then holds on the
calls that have values, whose evaluation went through the assumptions they met.
A model is `Good` when it satisfies each equation for all
the canonical values of the sorts of its parameters:

```lean
def Good (eqs : List Equation) (M : SmtModel) : Prop :=
  ∀ e ∈ eqs, ∀ vs, List.Forall₂ (Typed M) e.params vs →
    __smtx_model_eval (setConsts M (bindValues e.params vs)) (__eo_to_smt e.term) =
      SmtValue.Boolean true
```

`Good` doesn't include `model_wf`, since `Satisfies` does, and `Keeps`
reinterprets a constant by any value. A fact `(=> g s)` is an unfolding
(`unfoldB`) when `g` is a Boolean and `s` is, as a Logos term, a defining
equation without binders with terms `u1 … un` for its parameters, where each
`ui` has the parameter's sort and is not a selector or a tester; the terms are
found by matching, and only the equality of the terms is relied on. It holds in
every `Good` model (`holds_unfold`), since substitution commutes with evaluation
(`eval_subst`). A fresh symbol keeps the `Good` models when no equation
mentions it and it is no parameter (`keepsB`, by coincidence), which
`TermSteps.keeps` decides for all of them:

```lean
theorem no_good_model_of_unfold (sound : LogosSound) (hty : LogosTyping)
    {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldExcept (Good r.equations) (unfoldB r.equations)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Good r.equations M → ¬ Satisfies M r.base
```

`FactsHoldExcept` is `FactsHold` for the facts that are not unfoldings, and
`no_good_model_of_unfoldings` needs nothing of the facts when they all are. So
no well-formed model of the program's defining equations satisfies the query.
That such a model exists, and that it agrees with Inox's evaluation of the
functions, which follows from their termination, is a separate layer that is
not proved here.

The unfoldings covered are those of a function whose body has no `ite` and no
call to a function whose value the template names: the clause is then
`(=> start (= (f x1 … xn) body))`. The other clauses of a template mention its
own symbols (the condition `c`, the blockers of the branches `b`, the result
`e`, the values of nested calls and constructors), which hold only once those
symbols are chosen.

### The instances of templates

[`Inox/Meanings.lean`](../Inox/Meanings.lean) finds the meaning of each local
symbol of a template, a term over its parameters, from the shapes of its
clauses and its source, as the source check of the Scala checker
([`Sources.scala`](../../src/main/scala/inox/certificates/Sources.scala)) does:
the source's `where` gives the meanings of the symbols whose clauses are
guarded several times (the result of an `ite`, an `and` or an `or`, a merged
call, the typing of a value); a blocker means the conditions of its path, such
as `(and n c)` for `(= (and n c) b)`, or `(or b1 b2 ..)` for a merge; failing
these, a symbol that one clause `(=> n (= v t))` defines means `t`. The checker
states, for each `Unfold` and `Instance` rule, the definition `(= v D)` of each
of its symbols that has a meaning, with the rule's arguments for the
parameters, except the symbols that a `Define`, `Hypothesis` or `Root`
introduces, the targets of `Enables` rules, and the duplicates. Logos reads
them with the other clauses; nothing relies on how they were found.

Each definition is one more fresh-symbol step (`addDefinitions`), ordered with
the others so that each follows the steps that its term mentions. The
certificate lists the values that each instance makes (`(made …)`), and these
are the definitions: those of the values that the instance makes, but those that
the base clauses mention, such as a lambda of the query, and those of a symbol
that has two; the clauses of a counterexample's instance only define the values
that it makes, and the others are facts. An `Enables` step then
introduces its target with the blocker of the first `Enables` rule of the
target, in the order in which the solver applied the rules, and the clauses of
the later ones, which add paths that reach the target afterwards, are facts.
The check decides
that the steps are fresh, as for the others: together, they extend a `Good`
model to all the symbols of the instances, by the values of their meanings.

A clause of an instance then holds when, with the definitions of the instance's
symbols that are steps substituted (`substSmt`), it holds in every `Good` model
(`instClauseB`, deciding `verify`): an implication `(=> p q)` holds when `q`
holds under the literals that `p` being true makes known, for each disjunct of
`p`, or when `p` reduces to false under them; a term holds when it reduces to
`true` under the known literals (`red`: a known subterm is its value, an `ite`
whose condition reduces to a literal is its branch, Boolean operators of
literals are reduced, `(= x y)` is true when `x` and `y` reduce to the same
term and false when they reduce to two different integers, `eqR`, a
comparison of two terms of integers, sums and differences is decided,
`cmpR`, and the tester of a constructor applied to a constructor is decided,
`testerR`, as is one where the tester of another constructor of the same term
is known true, `otherTester`); and an instance of a defining equation holds.
The known literals include those that a true disjunction with an operand that reduces to false makes
known, those of its other operand (`unitLits`, `kSound_unitLits`): on the
branch of `(or b t)` where `b` is false, a query that states the disjunction
makes `t` known. So a result defined under the guards of both branches,
`(=> b1 (= e t1))` and `(=> b2 (= e t2))`, becomes
`(=> (and n c) (= (ite c t1 t2) t1))`, which holds since the guard makes `c`
known; and the value of a nested call, `(=> b (= lt (f' args)))`, is that call.
[`Inox/Instances.lean`](../Inox/Instances.lean) proves it: `eval_red`,
`verify_sound`, and, since a definition that holds gives its constant the value
of its term (`defBinding_sound`), interpreting the constants as those values
leaves the model unchanged (`setConsts_self`), so the substituted clause has
the value of the clause (`eval_subst`). `r.covered` is `unfoldB` or a clause of
an instance that the check accepts:

```lean
theorem holds_instanceFact (hty : LogosTyping) {r : TermSteps} {t : Term}
    (ht : t ∈ r.instanceFacts) {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Good r.equations) assums t

theorem no_good_model_of_instances (sound : LogosSound) (hty : LogosTyping)
    {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldExcept (Good r.equations) r.covered (extend r.base r.fresh) r.facts) :
    ∀ M, Good r.equations M → ¬ Satisfies M r.base
```

### The statement: the query, its expressions, the completeness assumptions

The base `r.base`, which the theorems say no `Good` model satisfies, is:

- the query's `check-sat` assumptions;
- the source expressions of the assertions: for each `Instance` rule with the
  argument `expression` whose template's source is `(expression t)`, the term
  `t` with the rule's arguments for the template's parameters
  (`Checked.expressions`; testers printed as cvc5 does). These are the formulas
  that the query asserts, which the certificate refutes, as
  `Lowering.Tables.statement` states them (see below);
- the completeness assumptions that the certificate declares under
  `(assumptions (complete …))`, which are assumptions on the models considered,
  not facts to prove.

The source expressions are in SMT-LIB 3, with markers and assumptions, which
Logos doesn't read. The base has each one lowered to the syntax of the session
(`Inox/Lowering.lean`), with the meaning that its `where` gives to each marker
(a typing `((as typing!0 S) "free" x)`, for one) in place of the marker, the
conjuncts that still have markers left out, of the expression and of the
conditions of its assumptions, and each `(assume c b)` replaced by `b`; an
expression with a marker left elsewhere is left out of the base. So the base's
clause is implied by the source expression, given the meanings of its markers:
the theorems' hypotheses are weaker than the query's assertions with their
assumptions, and the theorems stronger than about the assertions themselves.
That the meanings of the markers are those that the source gives them, and that
a typing's meaning is what the template's clauses state of the marker, is only
checked by the Scala checker (`Sources.scala`); neither checker checks that the
meaning of a typing is that of the type.

Of the latter two, those that mention a constant that a rule introduces (a
fresh symbol, whose value the steps choose) can't be assumptions of a model of
the query: such a completeness assumption stays a fact, and such a source
expression is left out of the base. The clauses of an assertion's instance are
then checked as those of a function's, given the base: the literals that the
base clauses and the constants of the root steps make known
(`TermSteps.baseLits`, by `lits`, which reads a false implication as a true
premise and a false conclusion) are known to `verify` in each clause
(`instClauseB`, `kSound_baseLits`), so the meanings of the instance's symbols,
substituted, reduce under the source expression.

So the final theorem (`no_good_model_of_instances`) reads: for each model `M`
that is well formed and satisfies the defining equations `r.equations`
(`Good`), `M` does not satisfy at once the query's assumptions, the source
expressions of its assertions and the completeness assumptions, given that the
facts that remain hold in the `Good` models (`hfacts`). `r.equations` are the
defining equations of the program's functions.

### The rules that hold in every model

A fact that `verify` accepts as it is, given the literals of the base clauses,
holds (`TermSteps.verified`, `holds_verified`). Besides reduction, `verify`
accepts:

- **Congruence** (`congEq`, `congB_sound`): `(= x y)` where `x` and `y` are the
  same term, or their equality is a known literal (of a sort other than regular
  languages, whose equality is not that of their values), or they are
  applications of the same function, or of functions that are equal by
  congruence and are not selectors or testers, to arguments equal by
  congruence. This holds in every well-formed model, since evaluation is a
  function of the values of the subterms. The `Congruence` facts of the
  certificates that remain are equalities of the instances of quantifiers
  (`(= inst!1 inst!0)`), whose argument equalities are not clauses; no
  `Symmetry` or `Transitivity` facts occur.
- **Modus ponens on the defining equations** (`mpInst`, `mpInst_sound`): `q`
  when a defining equation, with the last arguments of `q` for its parameters,
  is `(=> A q)` and `A` reduces to true under the known literals.
- **Known literals that clash** (`clash`): any fact, when a known literal
  reduces to the other value under no literals, as the base clause
  `(not (= 2 2))` of an expression whose let of a division is not used does.
  No model has the values of the literals.
- **Reflexivity**: the `Reflexivity` facts are `(=> (and g (= a b)) (eq a b))`
  for an `eq` that applies the equality symbol of a type
  (`(dynLambda!2 |eqBag[BigInt]!0| a b)`). They are not valid in every model:
  the equality symbol is a variable of the query, which its template defines as
  the closure of the type's equality function (`(@ eqBag e1 e2)` is
  `(equals e1 e2)`). The checker doesn't assume them. It covers one where the
  lambda's body calls a function that `reflFns` (`Inox/Reached/ReflCheck.lean`)
  shows true at two equal arguments, and `a` is a term of the type of the
  lambda's parameters (`reflClauses`, proved by `reflFact_sound` in
  `Inox/Reached/Steps.lean`). `reflFns` accepts a function whose body is true
  wherever two of its parameters have the same value, given the functions whose
  calls give values (`totalStrata`, recursive on their first parameter) and the
  functions it accepted before; `reflE_eval` and `refl_call`
  (`Inox/Reached/Refl.lean`) prove it, for any function and any type.
- **Decreases**: a decreases clause is `(=> b (or (> r r') diverges))`, where
  `r` and `r'` are the ranks of a call and of a call of its body, and nothing
  else constrains `diverges`. So it is a fresh symbol that may be true: the
  checker adds a root step for each symbol that the certificate lists as left
  open by the unrolling (`(unconstrained …)`: `diverges`, the `rest` of an open
  conjunction or disjunction, such as the dispatch of an application, the
  result of a typing that wasn't unrolled, and the flag of an empty type
  parameter) and that neither the base clauses nor the equations mention
  (`unconstrained`). The check of the steps decides them as for any other.
  So are the typings of the fields in the unrolling
  of a typing, `(ite (is C x) (and tp … true) true)`, and the typing constants
  that a fact `(=> b (= tp e))` unfolds (`typingConsts`), which only the base
  clauses and the equations must not mention. The result of a typing, which
  a clause `(=> b (= result e))` that Inox tags as such states, is whether
  the value is of the type, and may be false, as that of an argument of a
  function outside of its domain: where it can be a step, the clause is a
  guarded definition of it, and the constant is not a root. The constants of
  the root steps are then known
  literals (`TermSteps.roots`, `roots_subset_extend`), under which the clause
  reduces to true. The clauses say nothing of the termination of the calls,
  which the theorems about the semantics take as a hypothesis (`Total`) or do
  without, for the calls that evaluation goes through
  (`Inox/Reached/Theorem.lean`).
- **The typing of a set**: a variable or a parameter of a type of sets has
  clauses for the typing of its elements,
  `(=> nonEmpty (= s (set.union (set.insert e empty) rest)))` with the typing
  of `rest` in turn, where `e` and `rest` are symbols of the template that
  nothing else constrains: any element of a set that is not empty and the
  others. The source gives the typing as
  `(ite (= s empty) true (assume (= s (union {e} rest)) typing(rest)))`, which
  `Meanings.setTyping` recognises: it reads `e` as `(set.choose s)`, the
  element that Logos chooses of `s`, `rest` as
  `(set.minus s (set.singleton e))`, and the typing as `true`. These are
  definitions of fresh symbols like the others, and the clause is then the
  split of a set that its guard makes known not to be empty, which `verify`
  accepts (`setSplit`, `setSplit_sound`, by `choose_mem` and `split_eq` of
  [`Inox/Sets.lean`](../Inox/Sets.lean)). The typing of the rest is a parameter of
  the instance that unfolds it, so the definitions of the symbols that are
  `true` are in place in the clauses of every instance. Where the elements
  have typings of their own, the typing of `rest` is in conjunction with those
  of `e`: its refinement, that of its components where it is a tuple, or, where
  it is a set, its own typing, inline, which names an element and a rest of
  `e` in turn, read the same way (`innerSplits`), and the typing of the reads
  of `e`. The typing of a free set of such elements is also in conjunction with
  the typing of the values that the formula reads from it, `(and r reads)`:
  `setTyping` then gives the meanings of `e` and `rest` and leaves those of
  the markers, which are not true of every set, except in the domain of a
  quantifier, where the meanings of the elements of its counterexample leave a
  definition of the instance that unfolds the typing of the rest out of the
  steps (one more fact of `domain-set-with-refined-elements` would be
  trusted). So the splits are steps, and
  what remains of these typings is that they hold: that the elements are of
  their type, which is a fact about the values of the input.
- **The symbols that other instances mention**: a symbol of an instance may be
  in an argument of another, as the typing of the rest of a set is, or the
  value of a constructor with an invariant, `adt`, which the query defines and
  the calls take. So the definitions of the symbols that are `true`, and of
  those that name a value over no defined symbol, are in place in the clauses
  of every instance (`TermSteps.shared`), and the definitions are put in place
  twice (`subst2`, `eval_subst2`), since a definition of an instance may
  mention such a symbol. `Paths` reads the definitions of the blockers with
  them in place too (`sharedBindings`).

`inox-check --terms` prints, for each certificate, how many facts are
unfoldings, how many are clauses of instances that the check accepts, how many
hold as they are (by rule kind), and how many remain, by category: `decreases`
(the clauses of the `diverges!` symbols that are constrained), `contract` (the
clauses of an `Unfold` rule that are not about its symbols' meanings:
preconditions, postconditions, ADT invariants, refinements), `assertion`
(`Instance` rules), `typing` (the `tp!` predicates),
`definition without source` (a template whose source is not a function),
`binder`, `completeness`, and the other rules by kind; how many definitions of
local symbols are steps; the base: how many of its clauses are the query's, how
many of the source expressions and completeness assumptions are base clauses. `--remaining` also prints the remaining facts
and the definitions left out. On the 31 regression certificates that Logos
reads, 1,825 facts remain once the 46 completeness assumptions are in the base,
and 1,360 are covered (24 unfoldings, 1,311 clauses of instances, of which the
180 decreases clauses, 25 directly: 12 `Reflexivity`, 13 `Congruence`); 30 of
the 32 source expressions are base clauses, and 771 of the 805 definitions are
steps (5 fewer than without the source expressions and completeness assumptions
in the base, which mention their symbols).

The soundness of Logos is a hypothesis of the theorems, `LogosSound`, which is
the statement of Logos's own theorem. They then only need the definitions of
Logos, its proof that a well-formed model exists, and Mathlib for its reals and
their cardinality: the [`verification`](../verification) project builds them in
minutes, and the `Lean proofs` workflow does when this directory changes.

```sh
cd proofs/lean/verification && lake exe cache get && lake build
```

[`Inox/Closed.lean`](../Inox/Closed.lean) discharges the hypothesis with the
theorem of Logos. It needs the proofs of Logos, which take hours to build, once
for each version of Logos (the workflow builds it when run by hand with
`closed`):

```sh
cd proofs/lean/verification && lake build InoxClosed
```
