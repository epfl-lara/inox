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
  define), and the proof only assumes asserts of the script. Clauses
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
proof (from `no_good_model_of_accept` to `no_input_solution`) take as a
hypothesis that what they conclude holds in every model
(`TermSteps.TrustedHold`), which holds of a proof without any.

Logos reads neither the constant arrays of SMT-LIB, `((as const (Array K V))
v)`, nor floating-point numbers. Before Logos reads a proof and the clauses,
the checker makes each of these a symbol that the proof declares
([`Inox/Opaque.lean`](Inox/Opaque.lean), `Checked.abstracted`): a constant
array the application `(inox.const v)` of a function of the sort of its values
to that of the arrays, a floating-point sort `(_ FloatingPoint e s)` the sort
`inox.fp!e!s` and `RoundingMode` the sort `inox.RoundingMode`, both declared
without parameters, a literal, a special value or a rounding mode a constant of
these sorts, and an operation on floating-point numbers the application of a
function of the sorts of its operands (`inox.fp.lt` for `fp.lt`,
`inox.to_fp!e!s` for `(_ to_fp e s)`). Logos tells functions of one name apart
by their sorts. It reads these symbols as uninterpreted ones, so that a step
that needs what they mean is not one it checks: cvc5 gives the steps about
floating-point numbers as trusted ones, and the step of the rule
`arrays-select-const`, whose conclusion is its argument, becomes one. What
these trusted steps conclude doesn't hold in every model, only in those where
the symbols mean what SMT-LIB says: the checker makes them facts of the kind
`Trusted` (`termSteps`), which the theorems take as hypotheses as they take the
other facts (`hfacts`), and doesn't refuse them without `--trusted`
(`Checked.trustedSteps`). A term whose sorts the abstraction doesn't find, and
the skolems that cvc5 introduces when it reduces floating-point numbers to
bit-vectors (`(@fp.SIGN (_ BitVec 1))`, printed without the term they are the
sign of, so that two of them can't be told apart), stay as they are, and Logos
refuses to read them.

A constant map of the input, `(FiniteMap [] d K V)` of primitive keys and
values, is lowered to the call of the function that Logos reads `inox.const`
with (`Lowers.constMap`), a free function of the query from the sort of `V` to
the maps of `K` and `V` (`constCheck`, `Link.cs`), whose graph is the constant
map of its argument (`Inox.Lowered.constG`, `const_graph`), so that the call
evaluates to the constant map of what `d` is lowered to (`ConstOk`). The facts
of `arrays-select-const` then say what this graph gives.

With `--rules`, it checks the rules only. With `--terms`, it also checks the
rules on the terms that Logos reads, and prints which facts it covers (see
below); `--remaining` also prints the facts that remain.
`check.sh DIR [JOBS] [FLAGS]` runs it on the files of `DIR`, which is what CI
does on the corpus of the Scala checker, with `--terms` (the `certificates`
job).

## What is proved

[`Inox/Correct.lean`](Inox/Correct.lean) states what an accepted certificate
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

[`Inox/NoModel.lean`](Inox/NoModel.lean) states it of the assumptions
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

[`Inox/Fresh.lean`](Inox/Fresh.lean) is a first step towards the rules: the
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

[`Inox/Extend.lean`](Inox/Extend.lean) lifts these lemmas to the terms Logos
reads from a proof and to `Satisfies`: a model of a list of assumptions extends
to a model of the list with the clauses of a fresh-symbol rule appended
(`define_extends`, `define_guarded_extends`, `root_extends`,
`hypothesis_extends`, `enables_extends`), and so to one of the list with the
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

[`Inox/RuleSteps.lean`](Inox/RuleSteps.lean) ties this to the certificate. It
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
([`Inox/Terms.lean`](Inox/Terms.lean), which `inox-check --terms` runs) decides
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

The theorem without `Total` uses it (`no_solution_of_reached`, below).

[`Inox/Unfold.lean`](Inox/Unfold.lean) discharges `hkeep`, and `hfacts` for
the unfoldings of functions without branches, with `Good` the models of the
program's defining equations. The checker keeps the source of each template
that is a function, `(function (f x1 … xn) body)` or the body of the function's
definition that `(definition (f x1 … xn) ..)` instantiates (also without the
names of its subterms, when it lowers without them), and `equations` reads each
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

[`Inox/Meanings.lean`](Inox/Meanings.lean) finds the meaning of each local
symbol of a template, a term over its parameters, from the shapes of its
clauses and its source, as the source check of the Scala checker
([`Sources.scala`](../src/main/scala/inox/certificates/Sources.scala)) does:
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
[`Inox/Instances.lean`](Inox/Instances.lean) proves it: `eval_red`,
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
defining equations of the program's functions and the reflexivity axioms below.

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
  for an `eq` that applies the program's equality on a type
  (`(dynLambda!2 |eqBag[BigInt]!0| a b)`). It is not valid in every model: `eq`
  is made of symbols of the query. From the certificate's `Reflexivity` rules,
  the checker states, once for each such `eq`, the axiom
  `(=> (= x y) (eq x y))` over two new constants as a defining equation
  (`reflexivities`), when `eq` is made of constants of the query whose names
  Logos does not reserve (`constApp`; a built-in relation such as `<` would
  leave no `Good` model) and it mentions no fresh symbol. So the `Good` models
  are those where `eq` is reflexive, and the facts are its instances by modus
  ponens. That this holds of the program's equality is a fact about Inox, as
  the defining equations are.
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
  (`no_solution_of_reached`).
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
  [`Inox/Sets.lean`](Inox/Sets.lean)). The typing of the rest is a parameter of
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
many of the source expressions and completeness assumptions are base clauses;
and how many reflexivity axioms. `--remaining` also prints the remaining facts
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
their cardinality: the [`verification`](verification) project builds them in
minutes, and the `Lean proofs` workflow does when this directory changes.

```sh
cd proofs/lean/verification && lake exe cache get && lake build
```

[`Inox/Closed.lean`](Inox/Closed.lean) discharges the hypothesis with the
theorem of Logos. It needs the proofs of Logos, which take hours to build, once
for each version of Logos (the workflow builds it when run by hand with
`closed`):

```sh
cd proofs/lean/verification && lake build InoxClosed
```

## The bridge to the semantics (partly proved)

The theorem of an UNSAT answer is about Inox's semantics: no values of the free
variables make the query evaluate to `(Ok true)`. The semantics is
[`semantics.md`](../semantics.md), and its Lean form,
[`proofs/semantics/Inox/Semantics.lean`](../semantics/Inox/Semantics.lean), is
generated from it, as its Scala form is (`inox.semantics.Codegen`): the
inductive types `Value`, `Expr`, `Ty`, `Program` and `Env` of its `inox-sem`
blocks, and total definitions `eval O P fuel env e` and
`call O P fuel f tps tenv vs`, by well-founded recursion on `fuel.toNat`. They
are relative to an oracle `O` for the functions that quantify over values, and
`O.Sound` states that it gives them as the semantics defines them. The checker
and Logos, on the other side, work on SMT-LIB terms and on `SmtValue`s. This
section says what connects them. The proved part is the first-order fragment of
integers, Booleans, reals, bit-vectors, datatypes without type parameters and
sets, against the generated evaluator (see [What is proved of it so
far](#what-is-proved-of-it-so-far)).

### The fragment

The first-order core: `Variable`, `Let`, the literals of integers, Booleans and
unit, `IfExpr`, `And`, `Or`, `Implies`, `Not`, `Equals` on values that are not
closures, `FunctionInvocation` without type arguments, `ADT` without type
arguments, `IsConstructor`, `ADTSelector`, `Assume` and `Error`, in a program
whose functions have no type parameters and whose sorts may have invariants.
Lambdas, applications, quantifiers, sets, bags, maps, strings, reals,
bit-vectors and floating point come after it. Each needs the same three pieces:
a translation, a case of the agreement theorem, and the clauses of its
templates.

### The translation

A translation `tr Γ` from the semantics to Logos, for this fragment:

- types: `IntegerType` to `Int`, `BooleanType` to `Bool`, `UnitType` and
  `ADTType s []` to the datatype of the script's encoding, by name;
- values: `IntV i` to `Numeral i`, `BoolV b` to `Boolean b`, `UnitV` and
  `ADTV c vs` to the constructor `DtCons` of `c` applied to the translations of
  `vs`;
- expressions: a variable to the constant of its symbol (`UConst x T`, with `T`
  from `Γ`), `IfExpr` to `ite`, `And` and `Or` to nested `and` and `or`,
  `Implies`, `Not` and `Equals` to `=>`, `not` and `=`, an invocation of `f` to
  the application spine of `f`'s symbol, `ADT` to the constructor's, and
  `IsConstructor` and `ADTSelector` to the tester and the selector. `Let`
  becomes a fresh symbol bound in `Γ` with its definition, as the templates
  name it. `Assume` and `Error` have no term: they show up as clauses (see
  below).

`Γ` is needed because the semantics' expressions don't carry the types of their
variables: `FunDef` has `params (List Id)` and no types. The types come from
the certificate (below). The names come from the same place: the certificate's
symbols map back to Inox identifiers (`Proofs.scala`), and the translation is
that map read backwards.

### The intended model

Given a program `P` and a solution `σ` of the query, the intended model
`M(P, σ)` is the `SmtModel` that:

- gives each free variable of the query `tr σ(x)`;
- interprets the symbol of each function `f`, on the translations of values
  `vs` of its parameter types, by `tr v` when `call O P n f [] [] vs = Ok v`
  for some fuel `n` (unique by the fuel lemma), and by an arbitrary value of
  the return type otherwise;
- interprets a function symbol of arity `k > 1` applied to fewer arguments as a
  `Fun` value whose code names the function and the arguments so far, so that
  `__smtx_model_eval_apply` reaches the call when the last one comes;
- interprets sorts, constructors, selectors and testers as Logos does.

[`Inox/Model.lean`](Inox/Model.lean) builds this model over an arbitrary
interpretation `interp` of the functions, and proves it well formed whatever
`interp` is. The bridge instantiates `interp` with `call`. It takes one fact as
a parameter: an injection of names, types and argument lists into the nonzero
codes of `Fun` values (`Codes`). One exists (`Codes.nonempty`,
[`Inox/Codes.lean`](Inox/Codes.lean)): `ModelId` is `ℝ`, the sorts are
countable, and a value is written injectively as a list of reals and naturals
(`ser_inj`), so there are no more partial applications than reals.

### The agreement theorem

For `e` in the fragment, well-typed in `Γ`, and `env` matching `Γ`: if
`eval O P n env e = Ok v`, then Logos evaluates `tr Γ e` in `M(P, σ)`, with the
constants of `Γ` set to `tr env`, to `tr v`.

It is proved by induction on `n` and then on `e`. The cases follow `eval`'s
equations: the connectives because `Ok` means the operands needed were `Ok`,
which is what Logos's total `and`/`or` need on the values; invocations because
`call` is `Ok` with the same fuel, so the model's interpretation is that value.

Only `Ok` results say anything. `Stuck` and `OutOfFuel` give no value, and the
translated term may then have any value in the model. This is where the rest of
the certificate comes in.

### Where `Stuck` and `OutOfFuel` show up

- **The defining equations.** `Good` asks that each function's equation
  `(= (f x1 … xn) body)` hold for all arguments. In `M(P, σ)` it holds where
  `call O P n f [] [] vs` is `Ok` for some `n`. Elsewhere the interpretation is
  arbitrary, and so the equation may fail. For a program whose functions
  terminate and never get stuck on values of their parameter types, `M(P, σ)`
  is `Good`, and the current theorems apply to it as they are, with the facts
  that remain as their hypothesis. In general, `Good` has to be relativized to
  the calls that are `Ok`. The rules of the templates only use the equation of
  a call under the blocker that guards it. A blocker holds iff evaluation
  reaches its path (`RuleKernel`), and a call reached on the way to `Ok true`
  is itself `Ok`.
- **Contracts** (`Assume`, `Error`, invariants, partial operations). These are
  `Stuck` in the semantics. In the certificate they are clauses that say the
  condition holds on the path that reaches it. In a solution, every reached
  `Assume` holds and every reached constructor satisfies its invariant, since
  otherwise evaluation would be `Stuck`, not `Ok true`. So the contract clauses
  hold in `M(P, σ)` under the blockers' intended meaning. To prove that, the
  agreement theorem's induction has to carry the blockers: each blocker is true
  in the model iff `eval` reaches the guarded subexpression with `Ok` results
  so far.
- **Decreases** (`diverges`, ranks). `OutOfFuel` for every fuel is divergence.
  The decreases clauses give each call a rank from the termination measure, and
  `diverges` stands for calls that may not terminate. Their intended meaning
  is: the rank of a call bounds the fuel its evaluation needs, and `diverges`
  is false exactly when every reached call has a rank. With it, a reached call
  of a solution is `Ok` at fuel equal to its rank. The checker needs this so
  that the relativized `Good` covers every call that the rules use.

### What the certificate has to carry

Today the sources are SMT terms, `(function (f x1 … xn) body)` and
`(expression t)`. To tie them to the semantics, the certificate needs:

- the program `P` as a value of the semantics' `Program`, printed as the
  `inox-sem` datatypes' s-expressions;
- the query as an `Expr`, with its free variables and their types;
- a typing environment for the translation: the parameter and return types of
  each function, and the field types of each constructor;
- the map between the script's symbols and the program's identifiers (the
  `Sym`s already hold it).

The checker would then check that each `(function …)` source is `tr` of the
function's body in `P`, and that each `(expression …)` is `tr` of the query.
One gap remains: the body in a source is the one the solver unfolds, after its
simplifications. Either the certificate gives the unsimplified body, or the
simplifications have to be shown to preserve `eval`. The first is simpler.

### What the proofs need from the generated Lean

The generated file already gives the form the proofs need. `eval`, `eval_list`,
`call` and `apply` are ordinary definitions, not `partial` ones, so their
equation lemmas (`eval.eq_def`) unfold them; since the recursion is
well-founded, `rfl` and `decide` don't. There is one inductive per `datatype`
and one constructor per constructor, with the names of `semantics.md`, `Id` is
`String`, and `Result` is its own inductive. The functions that quantify over
values or compare closures (`forall_result`, `closures_equal`, `value_eq`, the
typing of values) are fields of the oracle, so a theorem about `eval` assumes
`O.Sound` where it reaches them.

What is still missing:

- **Fuel monotonicity.** "More fuel never changes a result other than
  `OutOfFuel`" is the lemma the intended model needs, since it makes a call's
  value independent of the fuel that finds it. It is proved for the fragment
  (`Inox/Mono.lean`), by induction over `eval`'s cases against the generated
  definitions, and is still missing for the rest of `eval`.

### What is proved of it so far

**The intended model** ([`Inox/Model.lean`](Inox/Model.lean)). A program is a
signature: each `Def` has the constant it defines (`name`, `ty`), its `params`
and its `ret` sort. Over `interp : Def → List SmtValue → SmtValue`, a model
`M0` for the sorts and the other function values, a model `N` for the free
variables, and `cd : Codes`, `star P interp M0 cd N` interprets:

- a constant that `d` defines by `interp d []` if `d` has no parameters, and
  otherwise by the function value `funVal cd d []`, of sort
  `arrow d.params d.ret`, whose code is `cd.code d.name d.ty []`;
- the function value that codes `d` applied to `vs`, applied to `i`, by
  `funVal cd d (vs ++ [i])` while parameters remain, and by
  `interp d (vs ++ [i])` once none do (`applied`);
- everything else as `N` (the values of constants) and `M0` (function values,
  sorts) do.

Where `interp` doesn't give a canonical value of the expected sort (the
evaluation is stuck, out of fuel, or ill-typed), the model falls back to `N` or
`M0` (`typedOr`). So it is a model for any `interp`:

```lean
theorem wf_star (hwf : model_wf M0) {N : SmtModel} (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) : model_wf (star P interp M0 cd N)
```

and `star_def`, `fns_code` and `star_undef` state that it interprets the
constants and the partial applications as above, where `interp` gives a
canonical value of the expected sort.

**`Good` relativized** ([`Inox/Relative.lean`](Inox/Relative.lean)). For a
predicate `ok` on equations and argument values (for the bridge: the calls that
are `Ok`), `GoodOn ok eqs M` asks that each equation evaluate to a Boolean for
all arguments of its parameter types, and to `true` for those that `ok`
selects. `Good` is the case `ok = fun _ _ => True` (`good_iff_goodOn`). An
unfolding `(=> g s)` of an equation holds in the `GoodOn` models when its guard
only selects calls that `ok` selects:

```lean
def GuardOk (ok : Equation → List SmtValue → Prop) (eqs : List Equation)
    (assums : List Term) (c : Term) : Prop :=
  ∀ M, GoodOn ok eqs M → Satisfies M assums →
    ∀ g s, __eo_to_smt c = SmtTerm.imp g s →
      __smtx_model_eval M g = SmtValue.Boolean true →
      ∀ e ∈ eqs, ∀ us, instB e g s us = true →
        ok e (us.map (__smtx_model_eval M))

theorem no_good_model_of_unfold_on (sound : LogosSound) (hty : LogosTyping)
    (ok : Equation → List SmtValue → Prop)
    {certificate : Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hfacts : FactsHoldBy (GoodOn ok r.equations)
      (GuardedUnfold ok r.equations) (extend r.base r.fresh) r.facts) :
    ∀ M, GoodOn ok r.equations M → ¬ Satisfies M r.base
```

where `GuardedUnfold ok eqs assums t` is
`unfoldB eqs t = true ∧ GuardOk ok eqs assums t`, and `FactsHoldBy` asks each
fact to hold in the `GoodOn` models or to be justified so.
`no_good_model_of_unfold_on_closed` ([`Inox/Closed.lean`](Inox/Closed.lean))
discharges `sound` and `hty`.

The guard obligation is the blocker meaning of [Where `Stuck` and `OutOfFuel`
show up](#where-stuck-and-outoffuel-show-up): a guard that is true in the
intended model selects a call that evaluation reaches, and so one that is `Ok`.
Proving it needs the agreement theorem. The instance and verified facts of
`no_good_model_of_instances` are not relativized yet: their proofs use the
equations at the instance's arguments without a guard, so restating them needs
the same obligation at each use of an equation. The gap is large: on the
regression corpus, `no_good_model_of_unfold_on` covers the 24 unfoldings of the
1,360 facts that `no_good_model_of_instances` covers, and the other 1,336 stay
in `hfacts`.

**Fuel monotonicity** ([`Inox/Mono.lean`](Inox/Mono.lean)), against the
generated `eval` of [`proofs/semantics`](../semantics). `Le r r'` is
`r = OutOfFuel ∨ r' = r`. For a program whose function bodies are in `Frag`
(`ProgFrag`), and for `e` in `Frag`:

```lean
theorem eval_mono (hP : ProgFrag P) (hnm : n ≤ m) {e : Expr} (he : Frag e)
    (env : Env) : Le (eval O P n env e) (eval O P m env e)
theorem call_mono' (hP : ProgFrag P) (hnm : n ≤ m) (f tps tenv vs) :
    Le (call O P n f tps tenv vs) (call O P m f tps tenv vs)
```

with `eval_ok_mono` and `call_ok_mono` for `Ok` results. `Frag` covers
`Assume`, `Variable`, `Let`, `Lambda` (a value, so fuel-independent), `Error`,
`FunctionInvocation`, `IfExpr`, the literals of characters, bit-vectors,
integers, fractions, Booleans, strings and unit, `ADT`, `IsConstructor`,
`ADTSelector`, `Equals`, `And`, `Or`, `Implies`, `Not`, `Plus`, `Minus`,
`UMinus`, `Times`, `Division`, `Remainder`, `Modulo`, `LessThan`,
`GreaterThan`, `LessEquals` and `GreaterEquals`. It leaves out `Application`
(it calls the closure's body through `apply`), `Forall` and `UninterpretedCall`
(they go through the oracle and classical choice), the floating-point literals
and rounding modes, and the string, bit-vector and floating-point operations.

[`Inox/MonoAll.lean`](Inox/MonoAll.lean) proves it of every expression, in
every program, where the oracle is sound (`eval_mono_all`, `call_mono_all`,
`apply_mono_all`): a quantifier's result is that of its instances at the same
fuel (`le_forall`), and the other answers of the oracle don't depend on the
fuel. So a closure applied to values has at most one result, whatever the
fuel (`apply_ok_unique`).

**The agreement theorem** ([`Inox/Bridge.lean`](Inox/Bridge.lean)). The
translation is for integers, Booleans, reals, bit-vectors, datatypes without
type parameters and sets ([`Inox/Data.lean`](Inox/Data.lean)). `D : List Data`
gives each datatype its name, its declaration in Logos and its constructors
with their fields. `trT D` sends `IntegerType`, `BooleanType` and `RealType` to
`Int`, `Bool` and `Real`, `BVType s w` to `BitVec w`, whatever the sign `s`,
and `ADTType d []` to the datatype of `d`, `trV D` sends `IntV i` and `BoolV b`
to `Numeral i` and `Boolean b`, `RealV n d` to the real number of the fraction
`n / d`, `BVV s w x` to `Binary w x` and `ADTV c vs` to the constructor of `c`
applied to the translations of `vs`, and `tr D S Γ e` sends an expression to a
Logos term: a variable `x` of type `T` in `Γ` to `UConst (nm x) (trT D T)`, an
invocation of `f` to the application spine of `f`'s constant, `ADT`,
`IsConstructor` and `ADTSelector` to the constructor, the tester and the
selector of Logos, which are indices into the declaration, a `FractionLiteral`
to the division of its integers, as Inox prints it (`(/ (- 1) 2)`), and the
operators to their SMT-LIB counterparts. Those of the integers are also those
of the reals, except `/` for `Division`, and the bit-vectors have others
(`bvadd` for `Plus`, `bvudiv` or `bvsdiv` for `Division`, `bvult` or `bvslt`
for `LessThan`): `isBv`, `isSigned` and `isReal` say which an expression is of,
from its variables, its literals and the signatures. `S : List Sig` gives each
function its parameters and return type, which the semantics' `FunDef` doesn't
carry. `HasTy D S Γ e T` is the typing of the fragment: variables, the integer
and Boolean literals, `IfExpr`, `And`, `Or`, `Not`, `Implies`, `Equals`,
`Plus`, `Minus`, `Times`, `Division`, `Remainder`, `Modulo`, `UMinus`,
`LessThan`, `GreaterThan`, `LessEquals`, `GreaterEquals`, `Assume`,
`FunctionInvocation` without type arguments of a function of `S`, the literals
of the reals, with a denominator that is not zero, with `Plus`, `Minus`,
`Times`, `Division`, `UMinus` and the four comparisons on them, the literals of
the bit-vectors with `Plus`, `Minus`, `Times`, `Division`, `Remainder`,
`Modulo`, `UMinus`, `BVNot`, `BVAnd`, `BVOr`, `BVXor`, the three shifts and the
four comparisons on them, signed or not, `BVUnsignedToSigned` and
`BVSignedToUnsigned`, which translate to their operand, `BVNarrowingCast` to a
smaller width and `BVWideningCast` to a larger one, `BVToInt` of a bit-vector,
to `ubv_to_int` or `sbv_to_int` by its sign, and `IntToBV` of an integer to a
positive width, to `int_to_bv`, and `ADT`, `IsConstructor`
and `ADTSelector` of a constructor or a field of `D`. A bit-vector of the
semantics is its unsigned integer with a sign, which says how the division, the
remainder, the modulo and the comparisons read it, and Logos defines the signed
operators of SMT-LIB from the unsigned ones by the cases of the top bits:
[`Inox/Signed.lean`](Inox/Signed.lean) proves that they agree (`bvsdiv_eq`,
`bvsrem_eq`, `bvsmod_eq`, `bvsgt_eq`, `bvsge_eq`). The two signs have one sort.
[`Inox/Bits.lean`](Inox/Bits.lean) proves the agreement of the bitwise
operators, which the semantics defines by recursion on the bits and Logos by
those of `BitVec` (`bvand_eq`, `bvor_eq`, `bvxor_eq`), of the shifts, where the
semantics cuts the amount at the width and the arithmetic one of Logos is by
the cases of the top bit (`bvshl_eq`, `bvlshr_eq`, `bvashr_eq`), and of the
casts, which Inox prints as `extract`, `sign_extend` and `zero_extend`
(`extract_eq`, `sign_extend_eq`, `zero_extend_eq`). The integer of a signed
bit-vector is its two's complement, as `sbv_to_int` has it (`uts_eq`), and the
bit-vector of an integer is the integer modulo `2 ^ w`, as `int_to_bv` has it.
`back` reads `ubv_to_int`, `sbv_to_int` and `int_to_bv` back as `BVToInt`, the
`BVToInt` of the signed view, and the unsigned `IntToBV`. The reals of the semantics are the fractions in lowest terms, and
those of Logos the real numbers: the operators agree on the fractions
(`real_eq`, `ratOf_add` and the like), and a real number that is not a fraction
is the translation of no value. `DataOk D` asks that the names of the
datatypes, of the constructors and of the fields be distinct, that the fields
have types of the fragment, and that each declaration be well-formed and the
one that Logos types its datatype with. Under it a value translates to a value
of Logos of its type (`typed_trV`), each canonical value of Logos of a type
without reals (`NoReal`), in datatypes without real fields (`RealFree D`), is
the translation of one (`typed_inv1`), and `value-eq` on two values of a type
says whether they are the same value of Logos (`value_eq_hasV`). `ProgData D P`
says that the program has the constructors and the sorts of `D`, without
invariants. For a model whose function constants agree with `call` at fuel `n`
(`CallsOk`) and whose variable constants agree with the environment (`VarsOk`):

The sets are those of a type of the fragment: `trT D` sends `SetType A` to
`Set` of the sort of `A`, and `HasTy` has `FiniteSet` of no element or of one,
`SetAdd`, `ElementOfSet`, `SubsetOf`, `SetUnion`, `SetIntersection` and
`SetDifference`, which `tr` sends to `set.empty`, `set.singleton`, the union
with a singleton, `set.member`, `set.subset`, `set.union`, `set.inter` and
`set.minus`. Inox prints a set of several elements as insertions into a set of
one or of none, which is how the certificate is read: as `SetAdd`s. A set of
the semantics is the list of its elements in the order of their insertion, with
the type of its elements, and a set of Logos is a map to the Booleans whose
entries are sorted and none of which is the default, so that two sets with the
same elements are the same value. [`Inox/Sets.lean`](Inox/Sets.lean) builds the
set of Logos of a list by inserting its elements (`setOf`) and proves that it
is canonical, that its members are those of the list and that it depends on
them only (`setOf_lookup`, `setOf_ext`), that the operators of Logos on such
sets are those of the lists (`union_eq`, `inter_eq`, `minus_eq`, `member_eq`,
`subset_eq`), and that every canonical set of Logos is the set of the list of
its keys (`set_inv`). `trV D` sends `SetV A xs` to the set of the translations
of `xs`. Two lists with the same elements in another order are two values of
the semantics with one translation, so the translation is no longer injective:
`value-eq` on them is true, the agreement theorem is up to it, and the function
of the intended model is well defined because the calls to values with the same
translations give values with the same translation (`call_congr`: the value of
a call is that of the term of its body in a model that depends on the
translations of the arguments only, by the agreement theorem and induction on
the fuel).

The tuples are those of types of the fragment. SMT-LIB has no tuples, and Inox
declares a datatype of one constructor for each type of tuples that a query
has. A datatype of `D` is marked when it is one of these (`Data.tuple`), and
`trT D` sends `TupleType Ts` to the first marked datatype of `D` whose
constructor has fields of the sorts of `Ts` (`findTuple`, on the sorts as the
declaration has them, `tupSorts`). `trV D` sends `TupleV vs` to the constructor
of the datatype of the sorts of the translations of `vs`, applied to them: a
value doesn't carry its type, and the sorts of its components are all that the
datatype depends on. `HasTy` has `Tuple`, of a type of tuples that has a
datatype, and `TupleSelect` of an index from one, which `tr` sends to the
constructor applied to the terms of the components and to the selector of the
field of the index. Their datatype is that of the type of the expression, which
`tyE` computes from the variables, the literals and the signatures, as `isBv`
does for the operators. `DataOk D` asks that a marked datatype have one
constructor, so that each canonical value of its sort is the translation of a
tuple (`typed_inv1`), and `value-eq` on two tuples of a type compares their
components, as the equality of Logos does (`trV_tuple_eq`). The reading of the script marks the datatypes that `r.tuples` names (see
`Inox/Source.lean` below).

```lean
theorem ev (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy O P D S n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Ev O P D S n Γ e T
-- Ev: eval O P n env e = Ok v → HasV D v T ∧
--   ∀ M, model_wf M → CallsOk O P D S n M → VarsOk D Γ env M →
--     __smtx_model_eval M (tr D S Γ e) = trV D v
```

The intended model is `Model.star (defs D S) (interpOf G O P D S) M0 cd N`,
with `interpOf` giving the function of `s` on `vs.map (trV D)` the value of
`fcall G O P n s.name [] [] vs` for some fuel `n` where it is `Ok` (unique by
fuel monotonicity, and the same for the values with these translations, by
`call_congr`). `callsOk_star` shows that it satisfies `CallsOk` at every fuel.
`goodOn_star` then shows that it satisfies the defining equations (the equation
of `s` relates the spine of its constant to `tr D S s.params body`, `EqFor`) on
the arguments where the calls give values (`okCall`), and so:

```lean
theorem no_star_model (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G D S P) (hdis : Discrete D S)
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e)
    (hfacts : FactsHoldBy (GoodOn (okCall G O P D S) r.equations)
      (GuardedUnfold (okCall G O P D S) r.equations)
      (extend r.base r.fresh) r.facts)
    (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N)
    (hu : N.usortDom = M0.usortDom) :
    ¬ Satisfies (Model.star (defs D S) (interpOf G O P D S) M0 cd N) r.base
```

`GuardOk (okCall G O P D S)` is discharged for programs whose functions all
terminate on values of their parameter types (`guardOk_total`). For others it
stays a hypothesis, inside `hfacts`.

**The calls that evaluation goes through have values**
([`Inox/Reach.lean`](Inox/Reach.lean)). A solution doesn't need every call to
give a value, only those that its evaluation goes through, and they do: a call
that is stuck or out of fuel makes the expression around it so. `reaches K c t`
decides on terms that evaluating the expression of `t` goes through the call
`c` in the models where the literals `K` have their values: `c` is `t`, or it
is reached in an operand that is evaluated. The operands of `ite`, `and`, `or`
and `=>` after the first are evaluated only when the first has the value that
selects them, which `red K` has to give.

```lean
theorem called_of_reaches (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy D S P) {n : Int} (hct : CallTy O P D S n) {Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} (h : HasTy D S Γ e T) {env : Env} {v : Value}
    (hE : EnvTy D Γ env) (he : eval O P n env e = .Ok v) {M : SmtModel}
    (hw : model_wf M) (hc : CallsOk O P D S n M) (hV : VarsOk D Γ env M)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {c : SmtTerm}
    (hr : reaches K c true (tr D S Γ e) = true) : Called O P D S M c
```

`Called O P D S M c` says that `c` is a function of `S` applied to terms whose
values in `M` are those of values of its parameters' types, on which the call
is `Ok` at some fuel. `called_of_call` is the same of the body of a function
whose call is `Ok`, with the arguments of the call for its parameters.
`reaches` is `reachesW` with the terms as they are, and `reachesW` sees them
through a substitution, so that the body is compared with the terms of the
certificate without counting the calls of the arguments.

**The query has no solution** ([`Inox/NoSolution.lean`](Inox/NoSolution.lean)).
For a program whose calls all give values (`Total O P D S`: each function of
`S`, on values of the types of its parameters, is `Ok` at some fuel, and no
real is among the parameters and the fields of the datatypes, `Discrete D S`,
so that the arguments of a model are all values of the semantics), the intended
model satisfies the defining equations for all arguments
(`good_star`), so `no_good_model_of_instances` applies to it with all that it
covers, not only the unfoldings. A solution of the query gives the model `N`:
`varsModel D M0 Γ vs` sets the constants of the free variables `Γ` to their
values `vs`, and the intended model over it satisfies each base clause that is
the translation of an expression of the query that the solution makes true
(`satisfies_star`, by `ev` and `varsOk_star`). So:

```lean
def Solution (G : Graph) (O : Oracle) (P : Program) (D : List Data)
    (Γ : List (Id × Ty)) (qs : List Expr) (vs : List Value) : Prop :=
  List.Forall₂ (HasV D) vs (Γ.map Prod.snd) ∧
    ∃ bs, bind_all (Γ.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ qs, ∃ n, feval G O P n (Env.Env [] bs) q = .Ok (.BoolV true)

theorem no_solution (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G D S P) (htot : Total G O P D S)
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hE : ∀ e ∈ r.equations, ∃ s ∈ S, EqFor G P D S s e)
    (hΓ : VarsFresh D S Γ) (hbase : BaseFor D S Γ qs r.base)
    (hfacts : FactsHoldExcept (Good r.equations) r.covered
      (extend r.base r.fresh) r.facts) :
    ∀ vs, ¬ Solution G O P D Γ qs vs
```

`BaseFor D S Γ qs base` says that each base clause is `tr D S Γ q` for a
Boolean expression `q` of the query, and `VarsFresh` that the free variables
have types of the fragment and are named after no function. This is the theorem
of an UNSAT answer for this fragment, up to its hypotheses: `Total`, the two
that relate the certificate to the program and the query (`hE`, `hbase`), and
`hfacts` for the facts that the check doesn't cover. A solution gives the free
variables values of the semantics, so a real variable a fraction: the theorem
says that the query has no rational solution, where the certificate shows that
it has no real one.

**The program and the query of a certificate**
([`Inox/Source.lean`](Inox/Source.lean)). `no_solution` is about a program and
a query, and asks that the equations and the base clauses of the certificate
are their translations. `no_solution_of_check` takes them from the certificate:
`back` reads a term of Logos as an expression, `dataOf r` is the datatypes that
its terms and their sorts mention, `programOf (dataOf r) r.equations` is the
program of their constructors and of the functions that the defining equations
read as, with the signatures `sigsOf r.equations`, and `queryOf r.tuples
r.query` the expressions that the base clauses read as, over the free variables `varsOf`,
where `r.query` is the base with the assumptions that are inside the source
expressions marked, as for the bodies (see below). Logos names a constructor by
its datatype and its index, so the program has the constructors and their
fields under names made from these (`ctorName`, `fieldName`), not under those
of the script, and a sort `BitVec w` is read as the unsigned type, since
SMT-LIB has one sort for the two: a signed operator is read as the operator of
Inox on its operands turned signed (`BVUnsignedToSigned`), and `bvsdiv`,
`bvsrem` and `bvsmod` with their result turned unsigned. The datatypes that
`r.tuples` names are read as the tuples of the bridge: `dataOfDecl` marks
them, their sort is read as the type of the tuples of its fields (`tyOf`), an
application of their constructor as a `Tuple` and an application of a selector
as a `TupleSelect` (`backG`), and `infer` types the two. The names are a hint
that nothing relies on, since the reading is translated and compared: they are
the argument `tups` of `termSteps`, and `inox-solution` gives it the sorts
that the certificate's table of the solver's symbols has for types of tuples.
The function values are read from hints of the same standing (`FnHints`, the
argument `fns` of `termSteps`, whose types `fnTy` reads): `fns.apps` names the uninterpreted functions
that are dispatchers with the type of the functions that each applies, and
`fns.vars` the free variables that are function values with their types. A
call of a dispatcher is read as the `Application` of its first argument to
the others (`backG`), its signature has that argument at the type of the
functions and is marked (`freeSigH`), a variable of `fns.vars` has its type
in place of the one of its sort (`varsOf`), and `infer` types an application
by the dispatcher of the signatures for the types of its callee (`findApp`).
The equations have the hints too: a parameter that they name has its type
(`sigOf`), and a body reads the calls of the dispatchers as applications
(`bodyOf`).
The types of the fields of the datatypes, of the elements of sets and of the
keys and values of maps stay first-order (`K.isFo`), and so do the two sides
of an equality. The theorems ask of a dispatcher what the typing of the
program asks (`FreeOk`, with `AppSig`).
Nothing is proved of `back`. Instead `sourceCheck r` translates what it gives and compares the
result with the terms, types the bodies and the query (`infer`, with
`infer_sound`), and checks the names, the types and the datatypes
(`dataCheck`), which gives `DataOk`, `ProgData`, `EqFor`, `BaseFor`, `SigOk`,
`ProgTy` and `VarsFresh`:

```lean
theorem no_solution_of_check (sound : LogosSound) (hO : O.Sound)
    (hty : LogosTyping)
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r)
    (hcheck : r.check = true) (hkeeps : r.keeps = true)
    (hsrc : sourceCheck r = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G (programWith (dataOf r) r.equations extra) (dataOf r)
      (sigsR r) (freeSigs r))
    (htot : Total G O (programWith (dataOf r) r.equations extra) (dataOf r)
      (sigsR r))
    (hfacts : FactsHoldExcept (Good r.equations) r.covered
      (extend r.base r.fresh) r.facts) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf (sigsR r) r.query) (queryOf r.query) vs
```

The programs of these theorems, and that of the input (`InputRead.program`), have
partial function types (`PartialFunctions` in `semantics.md`), whatever the
certificate's `(function-types ...)` says: the theorems of total function types,
the mode of `--assume-checked`, are still to be proved.

The program read is the one that the certificate states, as Logos reads it: its
names are those that Logos gives the constants, an n-ary operation is nested
with its unit (`(+ a b)` reads as `a + (b + 0)`), and a body is the one that
Inox unfolds, after its simplifications. That it is the program that Inox
answered about is what the certificate's sources state, and is not proved. A
call of a function without parameters is read as a variable, so the check
refuses a certificate that has one.

When the check of the certificate covers every fact (`r.facts.all r.covered`),
`no_solution_of_covered` has no hypothesis on the facts: what is left is
`Total` and the oracle.

On the certificates that Inox prints for two inputs of the fragment, a
recursive function over the integers and a recursive predicate with a query
that has free variables, the checker accepts and `sourceCheck` holds, and the
check covers every fact of both, so `no_solution_of_covered` applies. They are
not kept here. On the regression certificates, which are mostly about ADTs and
first-class functions, it only holds of a few that define no function.

**The query has no solution, whatever the calls**
([`Inox/Reached.lean`](Inox/Reached.lean)). The models of a solution satisfy
the defining equation of a function only where its call gives a value
(`goodOn_calls`), so the certificate has to use the equations on such calls
only. It does, and `reachedCheck` decides it:

- an instance of a defining equation is guarded by the activation literal of
  its call, `(=> d (= (f u1 … un) body))`, as it is or once the definitions
  of the local symbols of its instance are in place (`guardedEq`);
- the literal holds only if one of its blockers does (`Step.Only`);
- under each blocker, with the literals that its definition and those of the
  constants it mentions make known, with the only blocker of each activation
  literal that they make true (`closeK`, `Paths.ones`), and the tester of the one
  constructor of a term that they don't make false where they make those of
  all the others false (`testerUnits`), evaluation goes through the call
  (`Paths.guards`): a base clause reaches it, or the body of a call that is
  already guarded, by a literal that is known, reaches it (`reachedBy`). A
  term reaches the calls of its operands that are evaluated: those of a branch
  of an `ite` whose condition is known, and those that both branches make;
- the other facts hold without the equations (`TermSteps.covered` with none),
  or are instances of a universal quantifier that the query assumes
  (`Paths.instQuery`, by the theorem of Logos on its rule `instantiate`, in
  [`Inox/Instantiate.lean`](Inox/Instantiate.lean)), maybe implied by the
  typing of their terms, `(=> τ φ)`, as an instance of a template of Inox
  states it (`instanceOfW`), as they are or with the definitions of the local
  symbols of their instances in place (`substitutedE`, where the definitions as
  terms of Eo translate to the substituted clause), or follow from the clauses
  of the steps and the facts accepted otherwise (`entailedBy` of
  [`Inox/Entailed.lean`](Inox/Entailed.lean)): under each value of a Boolean
  that is the premise of an implication, the literals that the clauses make
  known make the fact true, a clause false, or a term both true and false
  (`conflict`). The clauses make literals known
  until a round makes none known that it didn't, an equality among the
  conjuncts of a clause gives one side the value of the other, and `(=> true
  q)` makes known what `q` does. The entailment is that check
  (`entailedPlain`), with one tried first whose splits start from the literals
  that the clauses make known without a split and keep the clauses that those
  leave open (`entailedQuick`): it is sound too, and since `entailedBy` is
  either, it accepts each fact that the check alone accepts
  (`entailedBy_of_plain`). What the entailment computes from the clauses alone
  is computed once for the facts of a certificate (`EntailCache`,
  `entailCache_entailedBy`), and the literals are looked up in a hash table
  (`redM`, `propagateFast`, `closeUnderFast`, `unitLitsFast`): these are
  compiled in place of the functions that the proofs are about, each by a
  proof that it is the same function (`@[csimp]`). A guarded definition of a
  Boolean is true where its guard is false (`Step.Only`), which the facts may
  use too (`guardedTrue`), which is the constant itself where its value is
  `true`, and so is the target of an `Enables` rule false where its blockers
  are, `(=> c (or b ...))`. The rules of a function that calls itself through
  a quantifier or a matcher can make a target enable one of its own blockers:
  `(=> bs m)` where `bs` is defined from a literal that `m` enables. No order
  of the steps then has each blocker before its target, so the target is
  introduced with its other blockers and the clause of that blocker is a
  fact (`ruleSteps`), which follows from the clauses above where each target
  on the way back holds only if one of its blockers does. And so may the
  disjunction of the testers of the
  constructors of a term of a datatype that a tester is applied to
  (`exhaustClauses`), and so may the clauses of the instances that are
  clauses of the steps or facts accepted otherwise, with the definitions of
  their local symbols in place (`substClauses`), and the refinements of the
  results of the calls that the definitions name, under the guards of the
  guarded definitions under which evaluation goes through them
  (`refClauses`, with the refinements `Ra` below): the typing of a variable
  of function values, `(=> start tp)`, follows from the definitions of the
  results of the typings of its applications and from these. Variables of
  the same type of function values are applied by the same function of the
  query, and the typing of each is stated of the applications of the others
  too, each under the equality of the two variables: the refinement of a
  variable is a clause at the applications of another under the blocker of
  the application, which gives that equality (`chainB`).
  The typing of a variable of function values `(=> start tp)` is checked as
  Inox defines it, without entailment (`typedFn`): a step defines `tp` under
  `start`, as a conjunction along the definitions of its constants
  (`typedChain`) of the typings of the results of the applications, each
  under the literal of its application. The typing of a result is a constant
  that a step defines under the blocker `tb` of the application
  (`typedApp`): it is true where `tb` is false (`Step.Only`), and where `tb`
  is true it is, with the definitions that `tb` guards and those without a
  guard in place, syntactically the refinement of that application of
  `refClauses` under `tb`.
  An implication `(=> g φ)` also follows where `(=> g φ')` does, `φ'` being
  `φ` with the definitions of the guarded steps that `g` guards in place
  (`guardedSubst`). A fact also follows where it does with the definitions
  without a guard of the symbols that are not Booleans in place
  (`plainSubst`, `plainSubst_sound`): a fact states the value of the
  application of a lambda as the local symbol of its body, where the clause
  of the closure states it as the body.
  The counterexample `(=> g (= c u))` of a quantifier
  that the query negates defines its symbol `c`, a fresh-symbol step, and the
  source expressions have `u` in its place (`cxDefs`), so that the constants of
  its variables are variables of the query. The certificate states the counterexample
  of each such instance (`(counterexample k …)`): the constant of a quantifier
  of one variable is that `k`, and the instance is at no constant for a
  quantifier of several (`statedCounterexample`). A clause of a counterexample
  instance is such a step only where it defines a constant that no rule and
  no earlier clause of the instance defines: the equation of a path that is
  stated with its literal on the right, `(= (and b c) p)`, or of a path that
  is its blocker, `(= start b)`, and the second case of a definition by
  cases, are facts, as they are in the other instances (`ruleSteps`). `u` has the definitions of the
  other local symbols of the counterexamples under the same guard in place
  (`closeAll`), such as that of the variable of the refinement of a parameter,
  in `(=> (> lt 0) (> x 0))` where `lt` is `x`, so that the root of the query,
  `(=> start (not c))`, follows from its source expression by `guardedSubst`.
  A source expression that this leaves with a local symbol of another guard,
  such as the typing of a counterexample of a sort, has the definitions of the
  symbols that name values in place too (`closeDefs`), unless that applies a
  function of the query to a variable, such as the invariant of a sort to the
  counterexample (`appliesConst`), which the link doesn't lower typings to;
  the instance `(=> g u)` that it
  states of a quantifier that the query assumes may be used too (`cxInst`);
- no fresh symbol is a function of the program or a variable of the query
  (`apart`).

Then a guard that holds implies that its call gives a value, by induction along
the guarded calls (`inv_calls`), and so each fact holds in the models where the
calls and the variables agree (`Agrees`), which the intended model of a
solution is one of:

```lean
theorem no_solution_of_reached {G : Graph} {O : Oracle} (sound : LogosSound)
    (hO : O.Sound) (hty : LogosTyping) {certificate : Logos.Sexp}
    {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked)
    (hr : termSteps checked tups = .ok r) (hcheck : r.check = true)
    (hsrc : sourceCheck r = true) (hreached : reachedCheck r = true)
    {extra : List FunDef} (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G (programWith (dataOf r) r.equations extra) (dataOf r)
      (sigsR r) (freeSigs r)) :
    ∀ vs, ¬ Solution G O (programWith (dataOf r) r.equations extra)
      (dataOf r) (varsOf (sigsR r) r.query) (queryOf r.query) vs
```

The functions that the query and the equations call and that no equation
defines (`freeSigs`) are parameters: the query has no solution whatever they
are, bodies of their types among the functions `extra` of the program, or any
graph `G` of their types (`FreeOk`, `GraphTy`). A graph answers the calls of
the functions that it gives in `feval G`
([`Inox/FEval.lean`](Inox/FEval.lean)), a copy of `eval` with that one change,
of which `Solution` is; it gives the same value of Logos to arguments with the
same values of Logos, and `feval` without a graph is `eval` (`feval_none`, in
[`Inox/FMono.lean`](Inox/FMono.lean), with the fuel monotonicity of `feval`).
`no_solution_of_reached_closed` is the theorem when there is none, in the
program of the equations. The query may assume universal quantifiers of one
parameter or more, of distinct names, over integers, Booleans and datatypes
whose fields are such values ([`Inox/Quant.lean`](Inox/Quant.lean)), which its
translation leaves out: each value of Logos of such a datatype is that of a
value of Inox (`value_of_sort_k`), so the quantifier of Logos is true where
that of Inox is (`ev_forall`, and `ev_foralls` for several parameters, whose
values are pushed in turn).

The program of a certificate may also refine the fields of its constructors,
as the input's do (`programWithR`, with a refinement `(c, f, y, p)` for the
field `f` of `c`, of type `{y | p}` of the field's type): its constructions are
those of `programWith`, which `programWithR` is without refinements
(`programWithR_nil`), and its quantifiers range over the values whose fields
satisfy their refinements. `ProgData` allows such fields, and the agreement of
a quantifier over a datatype asks for the program without them (`ProgPlain`),
in which every value of Logos of the sort is that of a value of the type.
`no_solution_of_reachedR` is the theorem in the program with refinements `Rf`,
which `reachedCheckR r Rf` decides; `no_solution_of_reached` is the one for
`Rf = []`. Where `Rf` isn't empty, the check doesn't take a quantifier that the
query assumes to hold in Logos (`isQuant`, `QHolds`): it takes its instances
at ground terms of values of the program only (`groundInstW`), constructors
applied to literals and to such terms, whose values satisfy the refinements of
their fields as a small evaluator of comparisons decides (`groundV`, `refOk`,
`peval`), whose values are of the type of the variable
(`groundV_has_type`), where the quantifier of Inox holds (`forall_at`).
`no_solution_of_reachedX` adds refinements `Rr` of the results of the free
functions (`ResultRef`: a predicate of the parameters and of the result,
where a parameter is the value of a function of no parameters), which it
assumes of the calls that give values (`RrOk`), and which `reachedCheckX r Rf
Rr` decides with them: a fact `(=> g ψ)` whose `ψ` is the predicate of a call
that evaluation goes through under `g` holds (`Paths.refined`).
`no_solution_of_reachedT` is that theorem for values of the variables of the
query of their types in the program with the refinements, and `reachedCheckT`
also takes the instances of a quantifier that the query assumes at a variable
of the query of its type, and the refinements of the fields of the variables of
datatypes of the query, and of the fields of datatypes of their fields
(`fieldClauses`, `fieldClauses_sound`): of a selector `(sel_j t)` of a term of
the base clauses or the facts, where `t` is such a variable under such
selectors (`pathOf`), whose field is an integer of a refinement `{y | p}` of
the comparisons of `peval` (`pIntKind`), the clause
`(=> (and gs (is_i t)) p[y := (sel_j t)])`, where `gs` are the testers of the
constructors along the path to `t`: the value of `t` is then of its type
(`pathOf_sound`), so is the field that the selector reads (`sel_sound`), and
the refinement holds of it, which `peval` evaluates as Logos does `p`
(`fieldRefClause_sound`). The disjunctions of the testers of these clauses
(`exhaustClauses`) come with them. `no_solution_of_reachedA` also assumes refinements
`Ra` of the results of the calls of a function where an argument is the result
of a call of another one whose first argument is a variable of the query
(`AppRef`, `RaOk`), which `reachedCheckU` decides with them (`Paths.refinedA`).
Such a refinement may be one of the calls of whose arguments a predicate
holds: the fact is then the disjunction of the negation of that predicate of
the arguments and of the refinement (`domForm`).
It also assumes that the equations `Ls` of the applications of lambdas, read
from their dispatch functions, are those of their bodies at the lambdas, which
are variables of the query, where the dispatch function is a function of the
certificate up to the names of its parameters, which are distinct and named
after no function (`LamBody`), and `reachedCheckU` then takes the instances of
these equations at the applications that evaluation goes through under their
guards (`Paths.lamEq`). The checker reads these equations apart
from those of the functions (`lambdaSources`, `lambdaEquations`), and the
representative of a lambda is a constant that it defines (`defineGuardedR`).
`no_solution_of_reachedL` is the theorem for the lambdas that are function
values: its check also takes the instances of the equations `Lc` of the
applications of lambdas (`Paths.lamClos`), each the equation of a dispatcher
at a variable of the query and the parameters of the lambda, whose body is
typed with these parameters and the variables of the query (`lamClosB`, which
`lamsOf` filters the equations of the certificate with). The body reads the
variables of the query that it mentions as variables, which is what a lambda
captures, where the body of a function reads a constant as a call of a
function of no parameters (`Equation.locals`, `globalsOf`). It says that the
query has no solution where each of these variables has the same value of
Logos as the closure of the body of its equation in the environment of the
solution, a value of its type (`LamVal`). An application that evaluation goes
through is one of a value that the script doesn't tell apart from the closure,
so the closure has a result at the arguments, the same value of Logos
(`AppSig`), which is the value of its body (`lamClos0_sound`).
`no_solution_of_reachedLTr` trusts the facts that the check doesn't cover.
`no_solution_of_reachedTr` is that theorem where the facts that the check
doesn't cover are trusted: it assumes that they hold, given the facts before
them, in every model that agrees with the evaluation of a solution and in
which the fresh symbols are only what they define (`TrustedFacts`), which
holds where the check covers every fact (`trustedFacts_of_all`).

Nothing is assumed of the calls of the program, and `r.keeps` is not needed.
The checks hold of the two certificates above, and of the certificate of a
function that doesn't terminate on negative integers, with a query that only
calls it on 0 and 1, which `Total` leaves out. Like `sourceCheck`,
`reachedCheck` is defined over the semantics, so `inox-check` doesn't run it.

**Running the checks.** `inox-solution`, an executable of the verification
package ([`SolutionMain.lean`](SolutionMain.lean)), runs the hypotheses of
`no_solution_of_reached` that are computed (`accept`, `r.check`, `sourceCheck`
and `reachedCheck`) on each certificate of its files. It prints `no solution`
for a certificate that they hold of: given the soundness of Logos, the query
that it reads has no solution in the program that it reads. For another it
prints which check fails: the part of `sourceCheck` that puts it outside the
fragment, or how many facts `reachedCheck` doesn't cover, by the kinds of their
rules, and with `--remaining` their clauses. It exits with 1 unless they hold
of every certificate. Where the certificate's table of the solver's symbols
has sorts for types of tuples, it reads the terms twice, with these datatypes
as tuples and without, and reports the reading with tuples where it shows more
and nothing less (`pickRead`); `--tuples` reports it whatever it shows. The
second reading also has the dispatchers and the function variables of the
table (`fnHints`): the rows of kind `application`, and the variables whose
row has a function type or that the script gives a dispatcher as its first
argument. A function type may be over the datatypes of the script, which the
rows of kind `sort` name the types of (`dataSorts`). Each dispatcher of the
hints has a signature, whether or not the query applies a function value of
its type (`appHints`): the facts may apply one that the query only passes to
another function. `no_input_solution` is of the reading without them. Where the
equations of lambdas of that reading are those of closures (`lamsOf`), the
reports are of `no_solution_of_reachedL` and say how many lambdas it takes as
the closures of their bodies.

```sh
cd proofs/lean/verification && lake build inox-solution
.lake/build/bin/inox-solution answers.txt
```

The link of the input with the query (`Link`), which `no_input_solution` takes
as an argument, is that of the certificate's lowering witness where it has one
(`Link.choose`, `readLowering`): the symbols of the script that the symbols of
the input stand for, as Inox names them, resolved to the names that Logos gives
them. The witnesses of the parameters of the quantifiers of the input are
read from the certificate too (`readWitnesses`): the source of a template gives
the quantifier that the literal of its instances means, and the `Instance` rule
of a counterexample binds the parameters of the instance's template to the
variables of the query, so that the parameters of the quantifier are matched
with them in order. The quantifier of the body of the equality function of a
sort, which the generator encodes in place of an equality, is not one of the
input: the source gives the application of the equality symbol the meaning of
the call of the function, which `Lowering.Tables.lowerSource` lowers to its
body, as the Scala checker does, and which nothing reads yet. Only the fields of function values of types with type
parameters, and the parameters of the quantifiers of a certificate whose sources
don't give them, are still found
by matching terms (`Link.found`), where a call of a function of the input is
matched as its body when the query has its body in its place (`pairsI`), and the link is checked whatever it is
(`linkCheck`), so that a wrong witness makes the theorem not apply rather than
apply wrongly. `--compare` says where the link that matching alone finds
(`Link.of`) gives another answer, and `--links` prints both. For a
certificate that the theorem doesn't apply to, `--input` prints the parts of
`linkCheck` that fail, and the first constraint whose lowering is refused, by
the shapes of the two terms.

The first build compiles the modules that the executable imports, those of
Mathlib too, which takes a quarter of an hour. Of the 72 certificates of the
corpus, the checks hold of 56. Most of the others have first-class functions,
which the fragment doesn't have: free variables of function types, lambdas,
and the functions that Inox lifts out of them, which have no equation. 2 have
a proof with a constant array, which Logos doesn't read.

**Assumptions.** A body with assumptions is read with them: Logos doesn't read
`(assume c b)` in a term, so the equation that the clauses instantiate is
without them (`dropAssumes`), and `equations` also reads each source with every
`(assume c b)` marked as `(ite (xor c false) b b)`, which has the value of `b`
and which no expression of the fragment translates to (`markAssumes`,
`Equation.source`). `back` reads the mark as `Assume`, so the program of the
certificate has the assumptions, and the translation of its bodies, which
leaves them out, is still the equation. Where an assumption can fail, such a
program is not `Total`, so `no_solution_of_check` and `no_solution_of_covered`
say nothing of it, and `no_solution_of_reached` is its theorem. A call whose
assumption fails is stuck, so where a call gives a value the assumptions that
its evaluation goes through hold (`assumesW`, `holds_of_assumesW`,
`assumed_of_call` in [`Inox/Reach.lean`](Inox/Reach.lean)). `reachedCovered`
then accepts a clause `(=> g ψ)` where `ψ` is, with the arguments of the call
for the parameters, the term of an assumption that the body of a guarded call
goes through, under the literals that `g` makes known, which make the guard of
the call true (`Paths.assumed`): the precondition of a call is one. A division
by zero is stuck in the same way, and SMT-LIB leaves its value open, so Inox
states that a divisor that is not a literal is not zero, in a clause
`(=> g (not (= d 0)))` under the blocker of the branch of the division
(`(not (= d (/ 0 1)))` on the reals).
`Division` is translated to `div`, and `Remainder` and `Modulo`, which are the
same on integers, to `mod`, which `back` reads as `Modulo`. Where the divisor
is not zero the terms have the values of the expressions (`ev`), `assumesW`
also finds `(not (= d 0))` for a divisor `d` that evaluation goes through, and
`reachedCovered` accepts the clause as it does that of an assumption. The
checks hold of the certificates of a recursive function with a precondition,
with a query that calls it within the precondition, and with one that calls it
outside, which has no solution for that reason, and of those of functions that
divide, one of them by zero on an argument of the query. An `Error` of a source
is read as the assumption that it is lowered to, `(assume false v)`, which is
stuck as it is: the program of the certificate has an `Assume` in its place,
and the clause `(=> g false)` of its branch is that of this assumption. The
checks hold of the certificates of a recursive function with an error, with a
query that stays away from it and with one that only reaches it. The query is
read in the same way: its source expressions are read once without the
assumptions inside them, for the base clauses, and once with them marked, for
`r.query`, which `sourceCheck` checks the base clauses to be the translations
of. `reachedCovered` accepts the clause of an assumption, of a divisor or of an
error that the evaluation of an expression of the query goes through
(`Paths.assumedQuery`), since a solution gives the query a value. The
conditions of the assumptions around an expression of the query and its
conjuncts hold where it is true (`condsE`, `cond_eval`), so those without
assumptions or binders that mention no fresh symbol are base clauses too
(`condTerms`, `BaseFor`), and the calls in them are reached. The checks
hold of the certificates of queries that divide by zero, that reach an error,
and that assume what doesn't hold. An assumption whose condition still has a
marker, such as the typing of a free variable of a type that is not a sort of
the session, is left out of the query. A mark doubles the body after it, so a
body with many nested assumptions is read slowly.

**The hypotheses that remain.**

- `Total`, for `no_solution` and `no_solution_of_covered`, not for
  `no_solution_of_reached`. It leaves out the functions that don't terminate
  on some arguments and those that are stuck on some, as a function with a
  precondition is where its `Assume` fails. Without it, `no_star_model` has
  `GuardOk` for the unfoldings, that a guard true in the intended model selects
  a call that is `Ok` at some fuel, and the clauses of instances and the facts
  verified directly are not relativized, so they stay in its `hfacts`.
- `LogosSound`, `LogosTyping` (discharged in `InoxClosed`), and `O.Sound`, that
  the oracle of `Forall` and `UninterpretedCall` agrees with the semantics
  (unused on the fragment but required by `call`).
- For `no_solution` and `no_star_model`, the shape of the program
  (`ProgTy G D S P`, `SigOk D S`) and that the equations and the
  base clauses of the certificate are the translations of its bodies and of the
  query (`EqFor`, `BaseFor`). `sourceCheck` decides them for the program and
  the query read from the certificate, so `no_solution_of_check` has
  `sourceCheck r = true` in their place. A reflexivity axiom among the
  equations is not the translation of a body, so the check refuses a
  certificate that has one; the programs of the fragment have none.
- That the program and the query read from the certificate are those that Inox
  answered about.
- For `no_star_model`, `model_wf M0`, a well-formed model for the sorts and the
  other function values, `cd : Codes`, `model_wf N` and
  `N.usortDom = M0.usortDom`. `no_solution` takes none of them: a well-formed
  model exists by the theorem of Logos (`Smtm.model_wf_nonvacuous`), and an
  injection of codes by `Codes.nonempty`.
- `hfacts`: for `no_solution`, the facts that `r.covered` doesn't cover
  (contracts, assertions and the others, see above), and none when it covers
  them all (`no_solution_of_covered`); for `no_star_model`, the facts other
  than guarded unfoldings. `no_solution_of_reached` has none: `reachedCheck`
  asks that every fact be covered.

The translation stops at integers, Booleans, reals, bit-vectors, datatypes
without type parameters and sets. Not translated: unit, `Let`, `Error`,
`Division`, `Remainder`, `Modulo`, type arguments, closures, `Forall` and
`UninterpretedCall`.

A certificate whose program has type parameters or `let`s is in the fragment
all the same, because the program that the theorem is about is the one read
from the terms of the certificate, where neither is left. Inox's session is
monomorphic: each instance of a sort or of a function at given type arguments
has a symbol of its own, `size!0` for `size` of lists of Booleans and `size!1`
for that of lists of integers, and the lowering of a template's source
(`Inox/Lowering.lean`) instantiates the definition at the type arguments of its
call. So the program of the theorem has one datatype for each instance of a
sort and one function for each instance of a function, none of them with type
parameters. A `let` of a source is a `let` of SMT-LIB, which Logos reads as its
body with the bound term in place of the variable, and that is the expression
that `back` reads. The checks were run on certificates made for this, of
functions over lists and pairs at one and at several instances, at nested ones,
and of functions with `let`s, around a recursive call too: the theorem holds of
all of them.

**What would make the generated Lean easier to prove things about.** The
generated `match`es on `Result` (one auxiliary matcher per site) defeat generic
lemmas about binding, so each proof splits them by hand (the `ok_split` macro);
a `Result.bind` with `@[simp]` lemmas would let `simp` do it. `value-eq`
decides with `open Classical`, so equalities of values go through `decide` on a
classical instance. The root module `Inox` is shared between `proofs/semantics`
(`Inox.Semantics`) and this package, so a file outside either package can't
import both. `call` takes a type environment that doesn't matter for functions
without type parameters, but only a lemma (`call_tenv`) shows it.

## What is not proved yet

- **The rules that are facts.** `no_good_model_of_accept` covers the rules that
  introduce fresh symbols, and `no_good_model_of_instances` the unfoldings, the
  clauses of instances that hold by the meanings of their symbols given the
  base, and the facts that hold as they are (congruence, the reflexivity of the
  declared equalities). The theorem to come is the one of an UNSAT answer in
  [`semantics.md`](../semantics.md): the query has no solution. `no_solution`
  states it for the first-order programs over integers, Booleans, reals,
  bit-vectors, datatypes and sets whose calls all give values, with hypotheses
  (see
  [The bridge to the semantics](#the-bridge-to-the-semantics-partly-proved)),
  and `no_solution_of_reached` for those programs whatever their calls, for the
  certificates of which its checks hold. In general it needs the bridge beyond
  that fragment, that its solutions give `Good` models (where the declared
  equalities are reflexive and the completeness assumptions hold, and for the
  programs with calls that give no value, with the clauses of instances
  relativized as the unfoldings are), and for each other kind of rule, that its
  clauses hold in them (`hfacts`): the preconditions, postconditions, ADT
  invariants and refinements of the templates (`contract`), which are
  assumptions about the program; the clauses of assertions about the instances
  of quantifiers, and those whose source expression has a binder or mentions a
  fresh symbol; the typing predicates; the templates whose source is not a
  function; the clauses with binders; and the other rules (`Dispatched`,
  `SameLambda`, the `Congruence` of instances of quantifiers, …).
- **Longer cycles of `Enables` rules.** A cycle where a target reaches a
  definition that enables it only through other definitions or targets
  (`bs := (and d s)`, `(=> m s)`, `(=> bs2 m)`, `bs2 := (and d2 x)`,
  `d2 := (or bs y)`) has no order in which each step is fresh. Its targets
  would need to be introduced together, as the least model of the `Enables`
  clauses of the cycle given the definitions, which are monotone in them.
- **The sources of the templates.** The checker lowers the source of every
  template to the syntax of the session, as the Scala checker does
  ([`Lowering.lean`](Inox/Lowering.lean), a port of
  [`Lowering.scala`](../src/main/scala/inox/certificates/Lowering.scala)), and
  refuses a certificate with a source that doesn't lower. An error of a source,
  `(error S "message")`, is lowered to an assumption that never holds,
  `(assume false v)` with `v` the `0` or the `false` of its sort, since Logos
  reads the terms of a source, and an error of another sort is refused. Only
  the Scala checker checks that the clauses of a template are those of its
  source
  ([`Sources.scala`](../src/main/scala/inox/certificates/Sources.scala)); this
  checker only checks the clauses that it covers against the lowered source
  (`unfoldB`, and the clauses of instances, given the meanings of their
  symbols).
- **The input and the encoders.** The checker checks that each encoded
  constraint of the certificate's input is what the encoders that the
  certificate names make of its constraint, as the Scala checker does
  ([`Encoders.lean`](Inox/Encoders.lean), a port of
  [`Encoders.scala`](../src/main/scala/inox/certificates/Encoders.scala)),
  and that the body of each function of the source definitions is what they
  make of its definition in the input, before the simplifications that the
  certificate gives. It doesn't check them. No theorem yet states that
  an encoded constraint has a solution whenever its constraint has one, and
  nothing relates the encoded constraints to the sources of the templates:
  the theorem is about the sources. For the encoder of bags,
  [`Bags.lean`](Inox/Bags.lean) proves the parts of that theorem that are
  about the datatype alone, over the semantics of `semantics.md`: a call of
  the encoder's `get` evaluates to the multiplicity of the element
  (`get_eval`), what the encoder makes of the empty bag, of an addition, a
  union, a difference and an intersection encodes the bag that the semantics
  gives for the operation (`enc_empty`, `enc_add`, `enc_union`,
  `enc_difference`, `enc_intersection`), a multiplicity is the call of `get`
  (`enc_get`), and the equality of the datatype, the encoder's `equals`, on
  the encodings of two bags is the equality of the bags (`enc_equal`). They
  assume that the program defines `get`, `equals` and the constructors as the
  encoder does, which the checker checks for `get` and the constructors, and
  that the elements have an equality that is an equivalence.
  [`Encoded.lean`](Inox/Encoded.lean) puts them together for programs. The
  values of the input relate to those of the encoded program by their kinds
  (`Rel`): elements, integers, booleans, sets and the other primitive values
  are the same, a bag relates to its encoding, values of the sorts of the
  program and tuples relate field by field, and two functions relate when the
  body of one is what the encoder makes of the body of the other and the
  variables that they keep have values that relate. `encodes_eval` proves, by
  induction on the fuel, that when an expression evaluates to a value in the
  program of the input, what the encoder makes of it evaluates, with enough
  fuel, to a value that relates to it in the encoded program. It covers
  variables, literals, sums, differences, comparisons, equalities, connectives,
  conditionals, lets, assumptions, the bag operations above, multiplicities,
  where integers may be the elements of bags when the elements are integers,
  the operations of sets of elements, integers or booleans, the inclusion of
  such sets in others, and the operations of maps from these to these, which
  the encoders keep, the merges of maps, which the
  encoder of merges makes calls of its function, the divisions of reals and of
  bitvectors and the casts of bitvectors between signed and unsigned, which
  they keep too, tuples, the constructors, selectors and testers of the sorts
  of the program, at any type arguments for sorts with type parameters, whose
  fields have the kinds of these, calls of its functions, whose bodies in the
  encoded program are what the encoder makes of their bodies in the input
  (`Funs`), and of its functions with a type parameter at other types than the
  elements, where the body is checked at the kinds of these, lambdas and
  applications, quantifiers over integers, booleans, elements and sorts whose
  fields are of these or refinements of these by predicates on integers, which
  both programs define as the input does ([`Typing.lean`](Inox/Typing.lean)
  proves that their values are typed alike in both), quantifiers whose bodies
  don't use their parameters, of types that have values in any program such as
  functions to integers, errors, and calls of uninterpreted functions without
  type arguments or at the elements, whose interpretations in the encoded
  program are what the encoder makes of their interpretations in the input. An
  equality is covered whatever the kind of its operands when the certificate
  says that the solver compares no functions (`function-equality` is `none`):
  the input then has no equality on functions, so an equality that evaluates
  there compares none. Otherwise, as when functions are compared extensionally,
  an equality is covered when its operands are of a kind without functions,
  which those of sorts with type parameters are not taken to be. A quantifier
  holds when all of its instances hold with the same fuel, so the theorem also
  bounds the fuel of an encoding that has no operations of bags by the fuel of
  its expression, and covers quantifiers, lambdas and functions whose bodies
  are of these. It assumes the invariant of the datatype as the encoder defines
  it, sorts of the program without invariants nor equalities, an input without
  equality on functions when the certificate says so, values of other type
  parameters than that of the elements on which both programs have the same
  equality, the function of the encoder of merges of maps in the encoded
  program, whose body calls an uninterpreted function that the program
  interprets as the merge, one type of elements, which the type parameters of
  functions and of sorts with one type parameter are instantiated with and that
  is of integers, booleans or a type parameter (integers where the input has no
  type parameter), in the input as in the encoded program, and doesn't cover
  bag literals with elements, bags of bags, quantifiers over other values nor
  the other theories yet. [`Input.lean`](Inox/Input.lean) reads the definitions
  and the constraints of a certificate's input and what the encoders make of
  them as expressions of the semantics, decides whether each encoded expression
  is what the encoder makes of its expression (`encodesCheck`, proven sound),
  and `covers_encoded` states the theorem for a certificate: where the
  constraints that are covered all evaluate to `true` in a program that has the
  functions of the input, so do their encoded terms in a program that has their
  bodies after the encoders and defines the encoder's datatype as the encoder
  does, on values of the free variables that relate. `inox-solution --input`
  says how many constraints of each certificate that covers, and what the first
  of the others has that isn't read. The sort of a parameter of a quantifier or
  of a lambda is read with its refinements: a tuple or a function sort with a
  named component is the dependent type that Inox reads it as (`SigmaType`,
  `PiType`), and a parameter whose sort has a refinement that isn't read is
  refused, where reading the sort without it would state the theorem of
  another input. The operations on floating-point numbers are read as Inox
  prints them: a literal `(fp #bS #bE #bM)` is the `FPLiteral` of its bits,
  `(_ to_fp e s)` with a rounding mode is an `FPCast`, as is
  `(_ to_fp_unsigned e s)`, whose operand is an unsigned bit-vector, and
  without one an `FPFromBinary`. SMT-LIB leaves the conversion of NaN, of the
  infinities and of the numbers out of range to a bit-vector unspecified, so
  Inox prints `FPToBV` as a `let` of the number, whose body gives NaN `0` and
  saturates the others around `fp.to_sbv` or `fp.to_ubv`: that whole form, and
  only it, is read as the `FPToBV` (`fpToBVOf`). The operations on bit-vectors
  are read as Inox prints them, where the signedness of the operator is that of
  its operands: `bvslt` and `bvult` are both `LessThan`, `bvsrem` and `bvurem`
  both `Remainder`, an extraction of the low bits is a `BVNarrowingCast`, and an
  extension a `BVWideningCast` to the width of its operand, which the sort of a
  variable, the digits of a literal or the operations around it give
  (`widthOf`), and the extension. `bv2nat` is a `BVToInt`, and `(_ int2bv w)` a
  signed `IntToBV`, which Inox marks `:unsigned` where it isn't. On the corpus it covers 48 of the 72
  constraints, among which that of `bags/split-preserves-content`, with its two
  recursive functions, and those with quantifiers, uninterpreted functions,
  errors, sets, maps, merges of maps, reals or bitvectors. The others are those
  of the `simplifications` scripts, which have operations that the reader
  doesn't read yet, such as `exists` or `str.++`, or compare functions
  extensionally. [`Joined.lean`](Inox/Joined.lean) joins
  `no_solution_of_reached` to the input.
  [`Simplified.lean`](Inox/Simplified.lean) checks the steps that the
  certificate records of the simplification of each constraint, for the rules
  `logic` (three-valued propositional reasoning over the atoms of the subterm
  that a step rewrites, under the facts of the path to it, once the variables
  of its lets are their values, and where a quantifier of a double negation
  is one of what it negates), `select` (the selection of a field of a
  construction is the argument of the field, and that of a component of a
  tuple that is constructed is the component), `bind` (a let of a subterm that
  the term always evaluates, to a variable that it doesn't mention), `expand`
  (a variable is the value of its let), `arith` (a product with a factor `0` is
  `0`, a sum with an operand `0` is the other, and an equality of an expression
  of a primitive type, or a variable of a datatype or of a type of tuples
  whose fields or components have no function values (`noFnTy`), with itself
  is `true`),
  `evaluate` (a ground term of literals, arithmetic, comparisons, conditionals,
  concatenations of strings and operations on floating-point numbers is its
  value, and two lambdas of an integer
  are different where their bodies are different values at an integer, and
  equal where their bodies are the same up to the names of their parameters),
  `eta`
  (the construction of the fields of a variable
  of a datatype is the variable), `tuple` (the tuple of the components of a
  variable of a type of tuples, in their order, is the variable,
  `tupleEtaCheck`) and `unused` (a quantifier over parameters
  whose types have values, as integers, booleans and functions into them do,
  of a ground body, is the body), also in the bodies of quantifiers, and proves
  that what the steps rewrite a constraint into refines it: wherever the
  constraint has a value, what it becomes has the same (`stepsApply_refines`).
  In the body of a lambda that is compared, where only `logic` and `select`
  steps are taken, a step must keep the result of what it rewrites, whether a
  value, stuck or out of fuel (`equivCheck`, four-valued, and
  `rewriteAt_equiv`), since comparing a function that diverges diverges.
  [`Closures.lean`](Inox/Closures.lean) checks the steps that keep the values
  up to closures with the same results: a call with literal arguments to a
  construction of lambdas is that construction where the parameters of the
  call are the arguments, a lambda or a set of lambdas is its renaming, the
  application of a lambda to a literal or a variable is a let of it, a
  closure is in a set of closures where it is equal to one of them, a tester
  of a construction is a literal, and a conditional on a literal is its
  branch, through comparisons, negations, selectors, testers, applications,
  memberships, insertions, conditionals, lets, implications, assumptions,
  conjunctions, disjunctions, the bodies of quantifiers and the fields of
  constructions of sorts without invariants, and, where functions aren't
  compared, the values of lets and the bodies of lambdas, where a variable
  bound to a lambda of a ground body is that lambda. It proves that
  the equality compares such values alike (`ext_same`), where the sorts have
  no equalities of their own, that a term that reads closures only through
  these operands has related values where they are related (`fl_ext`), so
  that what the steps rewrite a constraint into refines it up to closures
  (`stepsApplyX_refines`).
  [`Equivalent.lean`](Inox/Equivalent.lean) is about the equivalence of values
  of the semantics (`equiv_value`), where two closures are equivalent when
  their lambdas are the same up to the names they bind and their environments
  give equivalent values to the variables that this pairs. Where the oracle
  answers alike on equivalent values (`Oracle.Respects`), two expressions that
  match have equivalent results in environments that give equivalent values to
  the variables paired (`eval_respects`), for every fuel and every expression
  of the semantics, and so do two equivalent closures on equivalent arguments
  (`apply_respects`). [`Classes.lean`](Inox/Classes.lean) gathers the values
  into classes, by the least equivalence relation that holds of equivalent
  values (`Same`), and gives each class an integer (`classCode`): applying
  values of one class to arguments of one class gives results of one class
  (`apply_same`). The code of a function value in the bridge (`funCode`) is
  by default the integer of its class.
  In the bridge, an application of a function value is a call of a
  dispatcher, a function of the signatures whose first parameter is the
  function value (`Sig.app`, `HasTy.app`), and the typing of the program asks
  that the results of the applications have its type and are the same value
  of Logos for functions and arguments that are the same values of Logos,
  which have a result wherever the others do, with some fuel (`AppSig`). An equality of two
  expressions of a function type that has a dispatcher is an expression of
  the fragment (`FunEq`, `HasTy.equals`, `fnEqB` in the source check), and
  the typing of the program asks that the program's equality of two function
  values of that type says whether they are the same value of Logos, where it
  has an answer (the last condition of `AppSig`): a program that doesn't
  compare functions has none, and for the others it is a condition on the
  integers of the function values. An equality of two sets of such function
  values is of the fragment too (`setFnEqB`): the semantics compares two sets
  by whether each element of one is in the other, which says whether they are
  the same set of Logos where the comparisons of their elements have answers
  (`subset_cmp`). A variable whose type is a set of function values is read
  with that type from the hints (`FnTy.set`), as the variables of function
  values are. [`Applied.lean`](Inox/Applied.lean) proves these for the
  applications of the semantics, where the oracle types the function values
  (`apply_has_type`, `apply_same`), so that a dispatcher of function values
  whose arguments and results are integers, Booleans, bit-vectors or function
  values is one of the typing of the programs without a graph that don't
  compare functions (`appSig_noGraph`). The integers of the
  function values are a parameter of the bridge (`FunCodes`): any coding that
  gives the equivalent values one integer, by default that of the classes.
  For the programs that compare functions by their values,
  [`Extensional.lean`](Inox/Extensional.lean) takes the classes of the closures
  with the same values (`extCodes`) and proves the conditions of a
  dispatcher of functions from integers, Booleans and bit-vectors to one of
  these (`appSig_ext`): function values with the same integer have the same
  values, with some fuel, and the semantics compares two of them equal
  exactly when they have the same integer. The theorems of the check are of
  the program of the certificate with either equality of functions
  (`programWithR … fe`): the program that doesn't compare functions gets
  stuck on an equality or a membership of function values, so that a query
  that evaluates one has no solution there whatever its certificate, and the
  theorems say something of such a query for the program that compares them
  by their values. The signatures read from a certificate have the
  dispatchers that its hints name (see `Inox/Source.lean` above).
  The script also has, for a type of function values, a function that says
  where their applications fail. It is a function of the signatures
  (`Sig.fail`, read from the hints like the dispatchers). The model
  interprets it by whether the application of the function value to the
  arguments has no value, whatever the fuel (`Fails`, the last part of
  `CallsOk`, `failInterp`), and the typing of the program asks that the graph
  doesn't answer its calls and that it is no function of the program
  (`FailSig`): evaluation never calls it, and no graph could answer its calls
  so, as a closure may call it on itself and have a value exactly where the
  graph says that it has none (`no_failure_graph`). `FailSig` also asks of
  the coding of function values that two function values and arguments that
  are the same values of Logos have a value at once, so that the model is
  well defined; it follows from `AppSig` for the dispatcher of the same
  parameters (`failSig_of_appSig`).
  [`Coded.lean`](Inox/Coded.lean) discharges these conditions for the
  certificates whose functions that no equation defines are only dispatchers
  of function values from integers, Booleans and bit-vectors to one of these
  and the functions of the failures of their applications (`codedSig`): with
  the typing of the oracle and no graph, the query of an accepted certificate
  whose facts are all covered has no solution in the program that doesn't
  compare functions, with the coding by classes
  (`no_solution_of_reached_classes`), and in the program that compares them
  by their values, with the coding by the closures with the same values
  (`no_solution_of_reached_ext`). Their only hypotheses on function values
  are that the oracle is sound and answers alike on equivalent values
  (`Oracle.Respects`). What is left: the functions of other types (functions
  as arguments or results, data), which `appSig_ext` doesn't cover and
  `codedSig` doesn't accept; a certificate whose other uninterpreted
  functions need a graph, whose answers the closures of a solution may call,
  so that the typing of the oracle, which evaluates without a graph, is not
  that of the applications; the functions that order function values
  (`Sig.ord`), which `codedSig` doesn't accept: the coding by classes has a
  rank for them (`capRanked_classes`), but `OrdOk` asks that a graph answers
  them, and the dispatchers are only proven to be those of the typing of the
  programs without a graph (`appSig_noGraph`), as the closures that the
  dispatchers apply may call these functions, so that it would need the
  equivalence of evaluation (`eval_respects`) for a graph that answers alike
  on values of one class; and the hypotheses of the variants that cover
  lambda bodies (`LamBody`, `FailOk`, `WitOk`, `WitsV`), which are about the
  values of the solution. The check then takes the facts that say that an application
  doesn't fail where evaluation goes through it (`Paths.unreach`,
  `unreach_sound`): the application has a value there.
  [`FailTerm.lean`](Inox/FailTerm.lean) gives an expression its failure term
  (`failT`), a Boolean term that is true exactly where the expression has no
  value, whatever the fuel (`failT_spec`): a false assumption or a division by zero
  fails, and so does an expression one of whose evaluated parts does. An
  application of a function value fails where the function of failures of its
  type says so, and a call of a function with a body fails where its body does
  at the arguments (`failK`, to a depth), which `CallSpec` asks of what gives
  the terms of the calls. Where a lambda of the query is the closure of its body, the function
  of failures at the lambda and arguments is the failure term of the body at
  the arguments (`closFailClause`, `closFailClause_sound`), and the check
  gives these equations to what it decides by entailment, which is how the
  facts that say that an application fails where the body of its lambda does
  follow. Where the application is of another function value, the equation is
  given under the condition that this value is the lambda (`guardedAt`).
  A fact that two function values differ has variables of the query for the
  arguments where they do, and for whether their values there differ: it says
  that where the two differ, their applications at these arguments fail
  differently, or neither fails and the values differ. It holds where the
  values of these variables are such a witness (`WitV`): one function value has
  a value at the arguments and the other has none, or both have one and the
  variable of whether they differ is true, which the theorem asks of the
  solution (`no_solution_of_reachedL`), and the check then takes the clause of
  the fact (`witClausesV`, `witClausesV_sound`). Function values of different
  integers have such arguments where the integers are those of the closures
  with the same values (`witness_differ` of
  [`Extensional.lean`](Inox/Extensional.lean)).
  Where no application fails, the fact is only that the variable of whether
  the values differ is true where the two function values differ, and its
  clause holds where that is so of the values (`wit0Of`, `WitV0`).
  The application of the dispatcher to a lambda that is the closure of its body
  is the body at the arguments, or the body fails there, at any arguments and
  not only at those where evaluation applies the closure (`closValClauses`,
  `closValClause_sound`): the facts that compare two function values state
  the bodies at the variables of a witness. They state them of fresh copies of
  the lambdas, which the certificate declares without a definition, and a copy
  is defined as the lambda of the query of the same equation where it is fresh
  (`lambdaCopies` of [`Terms.lean`](Inox/Terms.lean)).
  Where the body may fail, the clause of a copy holds unless the body fails
  at the arguments, as that of the lambda does (`guardedAt`).
  The arguments are terms of integers or Booleans, or the constants of
  variables of the query, which may be function values (`argOkV`,
  `args_valsV`): another term of the sort of a function value may be the
  code of none.
  Where evaluation goes through an application of the dispatcher under the
  guard of a fact, and the literals that the guard makes known make the
  function value the lambda, the body of the lambda has a value at the
  arguments, so its failure term is false there (`closHoldClauses`,
  `closHoldClause_sound`): the application has a value, and so has that of the
  closure, which is the same value of Logos (`AppSig`). The facts that a
  divisor of the body is not zero, or that an assumption of the body holds,
  at an application of the query follow from this clause. The clause has the
  failure term reduced, so that it makes the literals of the term known, and
  it is stated without a guard where evaluation goes through the application
  whatever the guard.
  Under intensional equality, Inox orders each function value that a lambda
  captures before the lambda, so that a lambda is not equal to a function it
  captures: `(=> g (< (o y) (o' l)))`, where `o` and `o'` are the orders of the
  function values of the types of `y` and of the lambda `l`, functions of the
  script from codes to integers that no value of the program is. They are
  functions of the signatures (`Sig.ord`, read from the hints: those that the
  meanings of the capture markers compare), and the typing of the program asks
  that the graph answers them by a rank of the codes that decreases from a
  closure to the function values held by the values it captures (`OrdOk`,
  `CapRanked`, `Captures`, `Within`): a condition on the coding of function
  values. The coding by classes satisfies it, which Inox relies on:
  [`CapRank.lean`](Inox/CapRank.lean) ranks a class by the least size of its
  values (`classRank`, `capRanked_classes`). Two equivalent closures capture
  equivalent values, as the match of their lambdas pairs a variable that occurs
  free in one body and is none of its parameters with one that occurs free in
  the other and is none of its parameters (`reach_fwd_all`, `reach_bwd_all`,
  `captures_fwd`, `captures_bwd`), and equivalent values hold equivalent values
  (`within_fwd`, `within_bwd`); so a closure of the least size in the class of
  a closure `c` holds, in what it captures, a value of the class of each
  function value held by what `c` captures, and that value is smaller. The
  extensional coding doesn't satisfy it, as `() => f()` and `f` have the same
  code there, and Inox only orders captures under intensional equality. Where `l` is the closure of its body and `y` is a variable of the
  query that occurs free in the body (`occursFree`) and is none of its
  parameters, the check takes the clause `(< (o y) (o' l))` (`ordClauses`,
  `ordClause_sound`). The captures that are fields of a datatype or elements
  of a list, `(o (fn (head l)))`, are not taken: the certificates with
  function values in datatypes are outside the fragment where the hints read
  them as function values.
  The body of such a lambda may call a function whose body is an assumption
  of a pure body: the check takes the clause of each such call in the facts,
  that the call is the body where the assumption holds (`closCallClauses`,
  as `callClauses` where the lambdas are those of `LamBody`).
  The body may also call a function of the program at an application that
  evaluation goes through: an activation literal then guards the call where
  under each of its blockers the body of the lambda, with the arguments of
  the application for its parameters, reaches the call (`reachesLam`,
  `Paths.guardsL`). `guardedCallsL` adds these pairs to those of
  `guardedCalls`, and the instances of the defining equations, the
  assumptions and the refinements of these calls are covered as those of the
  other guarded calls are; the application gives a value, the function value
  is the closure, so its body has a value (`AppSig`) and so have the calls
  that it reaches (`called_of_reachesLam`).
  Two such lambdas of one dispatcher whose bodies are the same up to the
  names of their parameters, at the same positions, and to atoms where they
  part, literals of the integers or the Booleans or variables of the query of
  these types (`pairsE` of [`SameUpTo.lean`](Inox/SameUpTo.lean),
  `lamPair`), have the same results at every argument and every fuel where
  the atoms at which they part have the same values (`pairsE_feval`): no
  step of evaluation tells them apart, whether it terminates or not. Where
  the coding gives one integer to the closures of a dispatcher's type that
  have the same results (`AppExt`), the two lambdas are then equal where
  these atoms are, which is the clause that the check takes (`lamEqClause`,
  `lamEqClause_sound`). The facts `LambdaEquality`, which Inox states of two
  lambdas that it takes to the same normal structure, under the equalities of
  the subterms that this takes out, follow from it. The coding by the
  closures with the same values gives them one integer
  (`trV_eq_of_fapply_eq` of [`Extensional.lean`](Inox/Extensional.lean)),
  and the coding by the classes of equivalent closures doesn't, so
  `no_solution_of_reachedL` asks for `AppExts` only where the check takes
  such a clause, which it does for the lambdas that a fact concludes equal
  (`lamEqClauses`). A `LambdaEquality` whose subterms are function
  values, `(= lambda!2 lambda!0)`, or calls, `(= (_2!0 lt!7) l!0)`, is not
  covered.
  The reduction of the entailment reduces the arguments of applications
  (`red`, `eval_red`), so that a call at a conditional argument is the call at
  the branch that the known literals choose. A clause of a step may define a
  Boolean from a local symbol that names a value, such as whether the
  argument of a call is zero: the check also takes the clauses of the steps
  with the definitions of these symbols in place (`valueClauses`), which the
  reduction then decides.
  A fact may state that a symbol is false, under a guard or not, where the
  certificate has no definition of the symbol: the failure of a call that the
  solver never reached. Such a symbol is defined as false where it is fresh
  (`unreachedDefs`), which the fact then follows from.
  Where the certificate defines such a symbol under a guard, `(=> g (= c
  rhs))`, as the failure of a call that the solver unfolded, the symbol is
  defined as `(and g rhs)`, false where the guard is, and the guarded
  definition is then a fact that follows (`strictDefs`); so are the symbols
  that `rhs` is defined from, the failures of the calls of the body
  (`unreachedSyms`). This is only of the symbols of the rules of kind
  `Unreachable`: the model makes the other Boolean symbols of guarded
  definitions true where their guards are false (`Step.Only`).
  A set may hold function values (`SetEl` of [`Data.lean`](Inox/Data.lean)):
  the semantics compares them where it inserts one or looks one up, and such
  a comparison may have no result. Where it has one, the result is whether the
  two are the same integer, by what the dispatcher of their type says
  (`CmpV`, `cmpV_of`), so the operations of the sets that have values have
  those of their terms (`set_contains_ok`, `subset_ok`, `set_insert_hasV`,
  `set_filter_hasV`). The typing asks for a dispatcher of the type where an
  operation compares elements (`HasTy.setAdd`, `HasTy.elementOf`). The term of
  an empty set of function values has the sort of the sets of integers, and
  is read with the type of the function value that is added to the set or
  looked up in it, which the certificate names (`BackHints`, `reBase`).
  [`Lowered.lean`](Inox/Lowered.lean) relates an expression of the input to
  what Logos reads of its lowering, whose symbols have other names, whose
  errors are assumptions that fail and whose sums and products of two integers
  end in `+ 0` and `* 1`, and proves that where the expression evaluates to a
  value, so does what it is lowered to with as much fuel or more
  (`lowers_eval`). `no_input_solution` says that where `no_solution_of_reached`
  holds and the constraints after their steps and the functions of the input
  are lowered to the query and the program that Logos reads (`linkCheck`), no
  values of the variables of the input, of their types, make all its
  constraints evaluate to `true` in its program, where a value is of its type
  when Inox gives it that type (`has_type`) in the environment of the values
  of the solution, which the refinements of the types may mention: the types
  of the values other than function values mention no variable (`funTysOk`),
  so that those values are of them in any environment (`closed_indep`,
  `closed_vars`). The values of datatypes then
  satisfy their invariants, and the applications of a function value to
  arguments of the types of its parameters, where they have values, have
  values of the type of its result, refinements included, with the parameters
  of a dependent type bound to the arguments. The types of the variables of
  function values are those of parameters that are integers, Booleans, type
  parameters, datatypes without type parameters nor invariants, or datatypes
  without invariants of type arguments without type parameters, such as
  `List[Int]`, whose fields are of these types or of their type parameters
  (`argTyOk`, `groundOk`, `ctorsPlainG`; Inox types their fields where their
  type parameters are bound to the type arguments, `has_type_gr_all`), and of integer, Boolean, type parameter or function results
  (`fnTyOk`, which `funTysOk` checks), of which
  the typing of Inox gives the one that the proof uses (`FunTyped`,
  `funTyped_of_has_type`), whatever the
  interpretations of the uninterpreted functions in the program, which the
  proof doesn't depend on (`no_input_solution_at`), where the interpretations
  are function values of the types of the functions, at their type arguments,
  as the variables of function values are (`InterpsTyped`).
  It covers inputs, with
  type parameters, over integers, booleans, reals and datatypes, whose
  constructors, testers and selectors have other names in the reading of Logos,
  and whose fields of integers are known to be integers, with lets, which the
  lowering inlines or drops, and universal quantifiers over integers, booleans
  and datatypes, where each step of a constraint is of these rules, and
  variables of datatypes, which the steps remove or which are of datatypes of
  Logos. A
  construction of a sort with an invariant is lowered to the assumption of the
  invariant of its arguments (`instInv`), where the body of the invariant
  doesn't depend on the fuel or the types, and a variable of a signed
  bit-vector to the signed view of the unsigned variable of Logos, and one of
  an unsigned bit-vector to the variable of Logos. An operation on
  bit-vectors whose bits don't depend on the signedness of its operands
  (`BvBin`, `BvUn`: the bitwise ones, the shifts, the sums, the differences,
  the products and the negations) is lowered as itself on unsigned operands
  (`Lowers.bin`, `Lowers.un`, which also cover the casts), and on signed ones
  to the signed view of the operation on their unsigned views
  (`Lowers.binSigned`, `Lowers.unSigned`), and a conditional of signed
  bit-vectors to the signed view of the conditional of their unsigned views
  (`Lowers.pullIte`). The division, the remainder and the modulo of signed
  bit-vectors and the extension of a signed one, which Logos reads as the
  operation on signed views turned unsigned, are lowered to the signed view of
  that (`Lowers.resign`, `signedOut`), and the narrowing of a signed
  bit-vector whose width the form of what it is lowered to shows (`widthE`) to
  the signed view of the narrowing of the unsigned one (`Lowers.narrowSigned`,
  `twos_low`). A variable of a bit-vector has the kind of its signedness and
  its width (`LK.bv`, `varKindOfTy`), whose values are bit-vectors of the width
  whose bits are below `2 ^ w`, as Inox types them; literals of these bits,
  and the operations of `BvBin` and `BvUn` on operands of a width, keep it
  (`Lowers.bvLitW`, `Lowers.binW`, `Lowers.binSignedW`, `Lowers.unW`,
  `Lowers.unSignedW`, `bin_bits`, `un_bits`). Logos reads `bvadd`, `bvmul`,
  `bvand`, `bvor` and `bvxor` with a trailing neutral element of the width of
  their operands, as it reads `+` with a trailing `0`: a bit-vector of a width
  is the operation on it and the neutral element (`Lowers.neutral`,
  `Lowers.neutralSigned`, `BvBin.unit`, `unit_bits`), which holds because its
  bits are below `2 ^ w`. The narrowing of a signed bit-vector of a known
  width is lowered to the signed view of the narrowing of the unsigned one
  (`Lowers.narrowSignedW`), and a conditional of signed bit-vectors of a width
  to the signed view of the conditional of their unsigned views at that kind.
  `bvKindOf` gives the check the widths of operands. `BVToInt` is lowered to
  the `BVToInt` of what its operand is lowered to, the same bit-vector
  (`Lowers.bv2int`), and `IntToBV` to the `IntToBV` of what its integer is
  lowered to, or for a signed one to the signed view of the unsigned one, which
  has the same bits (`Lowers.int2bv`, `Lowers.int2bvSigned`). The functions of
  bit-vectors stay out of reach, whose parameters and results are lowered as values
  of the kinds of Logos, unsigned. A variable of characters is lowered to a
  variable of bit-vectors of 16 bits, and one of the unit type to a variable of
  the empty tuple (`LK.char`, `LK.unit`, `convEq`, `lowerV`): a literal of a
  character is lowered to the literal of its code (`Lowers.charLit`), and an
  equality of characters or of values of the unit type to the equality of what
  they are lowered to (`Lowers.eqConv`, `convKindOf`), which holds as the
  lowering of these values is injective. Their values are those that Inox types
  (`OfTy.char`, `OfTy.unit`), and the functions of characters and of the unit
  type stay out of reach. A constraint
  that the query assumes is lowered to the assumption of what it is lowered to
  (`holdsCheck`), the query may assume boolean variables of its own (`litOk`),
  and the functions that it calls and that no equation defines have the bodies
  that those of the input are lowered to (`freeBodies`), which the theorem of
  `no_solution_of_reached` allows. A variable of function values of integers
  and values of datatypes to integers or booleans is lowered to an integer, its
  code, and its applications to calls of the function of Logos of its type with
  the code and the arguments (`Lowers.app`), which no equation defines: the
  theorem of `no_solution_of_reached` is that of the graph whose function of
  the code of a variable is the application of its value to the values of the
  input that are lowered to the arguments (`appGraph`), which are unique where
  distinct constructors are lowered to distinct ones (`vr_unique`), as values
  of the datatypes of Logos that are the same SMT values are (`trV_inj_plain`).
  A field of function values of a datatype is lowered to a field of integers,
  the codes of its values (`lowerV`, `fieldsMatch`), and the applications of
  its selections to calls of the function of Logos of its type
  (`Link.fieldKind`). The function of Logos of the applications of function
  values has no value where the application has none (`appFun`), as a function
  value is typed only where it has a value, so that where its calls have
  values, they are applications of the function value (`appFun_ok`). A variable of such a datatype is one whose
  function values in fields are of the types of their fields
  (`InputSolution`, `FieldFns`, `Link.fnSort`).
  A value of a type of tuples is a tuple of values of the types of its
  components (`OfTy.tuple`), of any kind (`kindOfTy`). A variable of a type of
  tuples is lowered to a variable of the query of the type of tuples of what
  its components are lowered to: types that `fieldTyOk` lowers, or tuples of
  these (`tupTyOk`), where the query has a datatype for these tuples, and its
  value is the tuple of the values of its components (`lowerV`,
  `lower_tup`, `lower_tup_typed`). Where its components are integers, Booleans,
  reals, values of the sorts of `dataKind` or tuples of these (`compKind`), it is
  of the kind of the tuple of their kinds (`Link.ctxD`, `comp_has_vk`); its
  other types of tuples are of any kind. The parameters and the results of the
  functions of the input of such types of tuples have these kinds too
  (`tupSortKinds`).
  A curried variable of function values of integers and booleans to function
  values of integers and booleans to integers or booleans (`isCurried`) is
  lowered as the others are, where the results of its applications are the
  codes of the function values that they are (`Link.resCode`), whose
  applications call the function of Logos that `ψr` matches with the variable
  (`rappCheck`). Where the calls of the function of Logos of the applications
  of the variable have values, they are applications of the variable, whose
  results are function values whose applications, where they have values, have
  values of the type of their results (`FunInner`), as Inox types them. Where
  the results of a variable of function values of integers are refined
  integers, the query may assume the refinement of the results of the calls of
  the function of the variable at the variable of the query
  (`Link.appRefs1`), and where its results of results are, that of the results
  of the calls of the function of `ψr` at the codes of the results of the
  calls of the function of the variable (`Link.appRefs2`), down a chain of
  applications (`ChainV`): both hold where the value of the variable is of its
  type (`raOk_link`), as a call that has a value is an application that has
  one, of the type of its result. One of the parameters of the variable may be
  a refined integer, whose predicate compares it with literals (`refNames`,
  `pBoolOf`): the refinement of the results is then that of the applications
  to arguments of which the predicate holds, as Inox types the results of the
  others without their refinements only. A variable is only read at such a
  type where each refinement mentions its own variable only (`closedRefs`): a
  sort whose refinements mention the variable of a parameter is a dependent
  type: the variable is then read at the dependent type of function values of
  its parameters, the refined one named by its variable (`readPiSort`), whose
  refinement of the results may mention the parameters (`Link.appRefsPi`,
  `piNames`, `raOk_linkPi`). The predicates of such a type may also mention
  integer variables of the input: a function value is then of its type in the
  environment of the values of the variables of the input (`tyEnv`,
  `FunTypedE`), and the refinements that the query may assume are of the
  variables of the query that the link gives those variables
  (`Link.outerInts`, `AppRef.os`, `OuterV`), which have their values
  (`outerInts_spec`).
  An uninterpreted function of the input without type parameters that no
  definition calls is read as such a variable, whose calls are its
  applications (`unintApps`), so that the solutions are of all its function
  values, its interpretations among them; the others are called in the
  program, of any interpretations, one per type instance. A call of one
  without type parameters is lowered to the application of the code of its
  interpretation, which a function of Logos of no parameters gives
  (`Lowers.unint`, `unintsCheck`), so that its interpretation is a function
  value of its type without refinements (`InputRead.fvTy`). A function of
  the input with type parameters whose body calls such a function with type
  arguments is lowered at the one instance of the function of Logos that it
  is matched with (`Link.θs`, `LSig.finst`), where its type parameters have
  the types of the instance (`LSig.scope`, `TyOk`), its calls with type
  arguments of those types (`TysAt`), and a call of an uninterpreted
  function with type arguments of the types of its one instance is lowered
  to the application of the code of its interpretation at that instance
  (`Lowers.unintT`), whose interpretations are of their types at their type
  arguments (`tyAt`). Boolean arguments of these applications are of the
  kind of the Booleans (`LK.bool`). Where that type
  is a dependent type of integers to integers whose result is refined by
  comparisons, the refinement of the results of the calls of the function of
  Logos of its applications, with its code, is assumed (`Link.resultRefs`),
  which holds since the interpretation is of that type (`rrOk_link`).
  A call of an uninterpreted function without type parameters whose result is
  refined, of a dependent type of integers and Booleans, may also be lowered
  under the assumption of the refinement, where its parameters are the lowered
  arguments and its result is the lowered call (`Lowers.unintRef`,
  `Link.refsOf`), which holds since the interpretation is of that type
  (`ref_holds`). The refinement is lowered with the functions whose bodies
  assume none (`LSig.base`, `Link.rfreeOf`, `base_sound`). The fuel that what
  an expression is lowered to needs is bounded per expression, uniformly in the
  values where no refinement is assumed, which the lowering of universal
  quantifiers needs, so these are lowered only where none is, and the input is
  first checked without assuming any (`linkCheck`).
  A variable of a sort whose constructors are all lowered, and whose fields
  are integers and values of such sorts, is of the kind of the values of the
  sort (`Link.dataSorts`, `has_data_of_ofTy`), so that its selections are
  lowered, and a conjunction is lowered to one whose conjuncts are those that
  it holds through (`conjs`, `alignBy`). A let whose variable its body doesn't
  mention is lowered to the conjunction of the equality of what its value is
  lowered to with itself, which holds where the value is an integer or a
  primitive value, and of what its body is lowered to.
  Their results may be refined, by their parameters where those are named, as
  Inox's dependent types of function values do: the solutions are of these
  types (`funTys`), which are lowered without their refinements, nor those of
  their parameters where their results aren't function values (`plainTy`).
  A call of a
  function of the input may be lowered to its body, where its parameters are
  its arguments, variables or integers (`Lowers.inline`), the application of a
  lambda, or of a call of a function without parameters whose body is a lambda,
  to the body of the lambda, where its parameters are the arguments and the
  variables that it captures are what they are lowered to (`Lowers.beta`,
  `Lowers.betaInl`), the bound variable
  of a quantifier may be renamed, a constraint that holds through a
  conditional is lowered to the conditional of what its branches are lowered
  to, a conditional whose else branch is `true` and whose then branch is a
  conjunction, a disjunction, a negation or a literal to the disjunction of
  the negation of its condition and of its then branch (`Lowers.iteOr`), as
  Inox lowers the invariants of recursive datatypes, and the selection of a component of a tuple that is constructed to the
  component (`Lowers.tupleSel`). A tuple of components of kinds that relate
  them as any values is lowered to the tuple of what they are lowered to, as
  any value, and the selection of a component of such a tuple to the selection
  of the component (`Lowers.tupAny`, `Lowers.tupSel`, `nth_vrs`): these are the
  tuples of the reading of the script with tuples. A tuple is lowered to a
  tuple of the kinds of its components where what its components are lowered
  to are of these kinds (`Lowers.tupleCons`), a tuple of kinds that relate
  their values as any values is of any value (`Sub`), and the selection of a
  component of a tuple of the kinds `ks` is the selection of that component of
  what the tuple is lowered to, of the kind of the component
  (`Lowers.tupSelK`, `nth_vks`), whose kinds `tupKindOf` gives the check. The operations that build a
  set of elements of a kind of `EK` (integers, booleans and other primitive
  values, the wrapped values of an uninterpreted sort, or the values of a
  datatype of `Link.eqList`) are lowered to the
  same operations on what their operands are lowered to: the finite set, the
  addition of an element, the union, the intersection and the difference
  (`Lowers.finiteSet`, `Lowers.setAdd`, `Lowers.setUnion`, `Lowers.setInter`,
  `Lowers.setDiff`), as the elements of the results are lowered position by
  position (`set_insert_pw`, `set_insert_all_pw`, `set_filter_pw`): the
  semantics compares the elements of a kind as it compares what they are
  lowered to (`vh_eq`), which is what these operations need of the relation
  between them (`EqOn`). The value of a key in a map, and the map with the
  value of a key updated, of keys and values of kinds of `EK`, are lowered
  to the same operations on what their operands are lowered to
  (`Lowers.mapApply`, `Lowers.mapUpdated`, `map_get_pw`, `map_put_pw`), as
  the entries of the maps are lowered position by position. The empty set
  with one more element is lowered to the set of that element (`Lowers.addEmpty`), which is how the script writes
  it. Inox may also write the elements of a set in another order than the
  input does, and once where the input repeats them, which the positions do
  not follow: a set is then related to a set of Logos member by member (the
  kind `LK.mset`, `MS`, `Pm`): each of its elements is lowered to one of those
  of the set of Logos, and each of these is what one of its elements is
  lowered to. A set that is built of elements, a finite set with more
  elements added (`flat`), is lowered at that kind to a set that is built of
  what each of them is lowered to, each of which is what one of them is
  lowered to (`Lowers.foldSet`, `flat_eval`, `flat_low`), and the membership
  in a set of that kind is lowered to the membership (`Lowers.memberM`,
  `set_contains_pm`). This holds for the elements of each kind of `EK` whose
  equality is kept: the semantics builds a set of values keeping one of
  those that it finds equal, which may differ in their type arguments
  (`SetOf`, `insert_all_setOf`, `insert_all_ok`), and a value of such a kind
  is lowered to what a value that it is equal to is lowered to (`vh_close`,
  `vr_close`), so that the sets are related member by member (`pm_setOf`).
  The check picks, for each element, the first that it is lowered to
  (`foldArm`, `foldOk`, `foldOk_spec`), and finds the kind of the elements
  of a set from the type of its elements or from an element of a datatype
  whose equality is kept, since the input names the type of the empty set of
  values of a datatype by its sort (`elemKindOf`, `dataElemOf`). The
  operations on sets keep that
  relation: the addition of an element, the union, the intersection and the
  difference of sets related member by member are lowered at that kind to
  the same operations on what their operands are lowered to
  (`Lowers.setAddM`, `Lowers.setUnionM`, `Lowers.setInterM`,
  `Lowers.setDiffM`, `set_insert_pm`, `set_insert_all_pm`, `set_filter_pm`),
  so that a set of elements in another order may be an operand of them, and
  a set of the input, whose elements are related position by position, may be
  one too. The inclusion of a set in another and the equality of sets are
  lowered at that kind to the inclusion and the equality of what they are
  lowered to (`Lowers.subsetM`, `Lowers.eqSetM`, `subset_pm`, `seteq_pm`):
  the semantics compares sets by their members. The
  equality of two values of a datatype is lowered to the equality of what they
  are lowered to (`Lowers.eqData`), for the datatypes of `Link.eqList`: those
  whose fields are integers, booleans, other primitive values or values of
  these datatypes, where no sort has an equality of its own. The semantics
  compares such values constructor by constructor and field by field, as it
  compares what they are lowered to, whose constructors are theirs up to an
  injective renaming (`vr_eq`). The values of such a datatype are then
  elements of sets, and keys and values of maps that are read, as the
  primitive values are (`EK.data`, `EK.ok`); the merges of maps keep to keys
  and values that are primitive or wrapped (`EK.key`), which the function that
  they are lowered to compares. A variable of the input of a set or a map of
  values of such a datatype without type parameters, of the sort of a variable
  of the query (`Link.elemData`), is of the kind of such sets or maps
  (`smKind`, `ekOf`), and its value of the query is the set or the map of what
  its elements are lowered to (`lowerQ`, `lowE`), whose type is that of the
  datatype of Logos that the link matches with the datatype (`lowTy`,
  `lowData`, `sm_hasV`), and whose elements are distinct, as those of the
  input are, since the semantics compares them as it compares what they are
  lowered to (`distinct_pw`, `sm_has_type`). The functions of the input whose
  parameters or results are such sets or maps are read (`elemKind`), and the
  empty set and the constant map of the input are of the type of the sort
  that they are written with (`tyOf`), so that an empty set of values of a
  datatype is of the kind of its elements (`elemKindOf`). The value of a key
  of a map of values of a datatype is of that datatype (`dataKindOf`), so
  that its equality is lowered. The
  parameters and the results of the
  functions of the input of sets and maps of integers, booleans and values of
  datatypes may have
  the kinds of sets and maps, in place of the kind of any value, so that the
  bodies read their members: `readInput` takes whether they do, and whether
  their sets are related member by member (`LK.mset`), which a set that is
  an argument needs where the script writes its elements in another order,
  the theorems are stated for all the readings, and `inox-solution` reports
  the reading with these kinds where the other trusts something and this one
  trusts less, and the reading by members where that still trusts something
  and this one trusts less (`joined`). The query may assume the invariant of a
  variable of a datatype without type parameters, and that of a field
  of a variable of a datatype with one constructor, as Inox assumes them of the
  values of the datatypes where it reads their fields (`typings`), which hold of
  the values that Inox gives their types (`var_typing_holds`, `typing_holds`),
  with enough fuel; the parameter of an invariant is of the kind of the values of
  its datatype, so that its body reads their fields; and what a constraint of the
  input, after its steps, is lowered to, as that holds where the constraints
  do. A variable of a refinement of an integer, a Boolean, a real or a
  bit-vector whose predicate mentions its own variable only is read as a
  variable of the base sort, with its refinement as one more constraint of
  the input, `(let y x p)` (`refinedVars` in `readInput`): its values of the
  refined sort are those of the base sort where the constraint holds, and the
  query, which assumes the refinement of the variable, may assume it as what
  that constraint is lowered to. A variable of a set of such refined
  elements is read the same way, as a variable of a set of the base sort with
  the constraint `(forall ((y B)) (=> (member y x) p))` on its members,
  except where the predicate is `false`, as the set is then empty and its
  sort is read as such. A constraint that is the
  negation of a quantifier over integers and booleans is lowered to the
  negation of what its body is lowered to, where variables of the query
  witness its parameters (`falseCheck`), whose values are values of the
  parameters that make its body false (`witness`, `false_sound`), and an
  implication from `true`, as Inox lowers the body at the skolems, is false
  where its conclusion is. The negation of a call of a function without type
  arguments is lowered as the negation of its body is, where its parameters
  are its arguments, and the variables of the query witness the parameters of
  the quantifiers of the body at the values of the arguments (`witsC`,
  `argVals`, `witKeysC`). A
  parameter of a refinement of these types is witnessed the same way, and
  where it is the only parameter, the quantifier may be lowered to
  `(=> τ b)`, as Inox lowers it to its instance at a skolem, where `τ` is
  what the refinement is lowered to at the witness, which holds since the
  witness is of the parameter's type, and `b` what its body is lowered to,
  which is false. A parameter of a tuple of integers and booleans, or of a
  dependent pair of these, is witnessed by a variable of the query of the
  tuple (`witKindT`, `witTupOk`), and a quantifier over a dependent pair may
  be lowered to `(=> τ b)` too, where `τ` is what the refinement of its first
  component, or that of its second one where the first is its first
  selection, or the conjunction of both, is lowered to (`sigGuardOk`,
  `sigGuard_sound`). Where the body of such a quantifier is a conjunction, Inox
  makes a quantifier of each conjunct, whose counterexample has a skolem of
  its own: the quantifier is lowered to the conjunction of what its conjuncts
  are lowered to, each at the variable of the query that witnesses the
  parameter there (`splitCheck`, `split_sound`), and all these variables are
  of the value of the one witness of the quantifier (`more`), at which each
  conjunct has the value of what it is lowered to, so that the conjunction is
  false as the body is. The typing of a witness of nested refinements is
  lowered to the conjunction of what their predicates are lowered to, the
  innermost first (`typCheck`). A parameter of a sort, whose type arguments
  are closed (such as a list of positive integers), is witnessed the same way,
  by a variable of the query of the datatype of Logos that the sort at these
  arguments is matched with: the quantifier may be lowered to `(=> τ b)`,
  where `τ` is what Inox's unrolling of the typing of the witness is lowered
  to, which `typIn` rebuilds from the constructors of the sort and the
  refinements of their fields (`typIn_true`, true of any value of the sort),
  and the value of the witness is related to its lowering through its typing
  (`lower_vh`), without a sort of the input being lowered to one datatype only
  (`awit_vh`). Such a witness is that of a negated quantifier that is a
  constraint of the input (`adtWitOk`), so that it has a value in a solution of
  the input. Negations of comparisons and conjunctions are lowered to the opposite
  comparisons and to disjunctions, and implications to disjunctions. A
  constraint that is a quantifier, or a call of a function whose body is one,
  is lowered, where it holds, to a quantifier over several parameters, whose
  values are those of the quantifiers of the constraint and of its conclusions
  (`trueCheck`, `true_sound`). A disjunction that holds is lowered to a
  disjunction where its disjuncts before the last are lowered to those at
  their positions, and the last, which holds where they are false, as
  constraints that hold are (`or_cons_true`), so that a quantifier may be its
  last disjunct. Where it
  holds, a quantifier of one parameter may also be lowered to `(=> true b)`,
  where `b` is its body at an integer variable of the query that no variable
  of the input is matched with, as Inox lowers a quantifier to its instance at
  a skolem; a call of a function without type arguments is lowered as its
  body is. A quantifier of one parameter of refinements of the integers, which
  compare it with literals, is lowered to a quantifier over the integers whose
  body is implied by what the conjunction of the refinements is lowered to, as
  Inox guards the source of an axiom by the refinements of its domain
  (`refGuardOk`): where the refinements hold of the integer of the query, it is
  of the domain and the body holds of it, and they are false otherwise, since
  they evaluate wherever their variable has a value (`gPred_eval`,
  `refChain_has`). The `let`s of propositions of a constraint are lowered this way
  where they hold, as conjuncts, or as equal to a conjunct (`letsCheck`,
  `lets_sound`). The link holds whatever integers it gives such skolems, so
  that the base clauses hold at any value of one of them (`SkolemsFree`); the
  instance at a skolem that follows from the base clauses then holds only if
  its quantifier does (`cxCheck`, `cxOk_of_free`), and so do the facts that
  follow where it does (`justCovered`, `no_input_solution_cx`). A set of
  integers of the input whose members a constraint refines,
  `(forall ((y Int)) (=> (member y x) e))`, holds the members of the set that
  the variable of the query is matched with, in a solution of the input
  (`setPredsOf`, `setQs`, `SetBsOk`, `setForall_members`), so that the facts
  that follow from clauses of the members of that set are not trusted either
  (`Inox/SetRefs.lean`): that the set is empty or `e` holds of its
  `set.choose`, and of a member that it is read at, along the chain of the
  sets that remove their `set.choose` (`setClauses`, `setClauses_sound`), and
  that removing it changes a set that is not empty; with the typing of a set
  of refined integers that the checker reads as `true` at its rest, those
  are the facts of the typing of such a set (`setJustCovered`,
  `no_input_solution_sets`, `inputTrusted_of_setsCx`). A parameter
  of a datatype of the input is the value that the value of the query is
  lowered from (`upV`), which Inox gives the type of the parameter where Logos
  gives the value its type, as the fields of the datatype of Logos are of the
  types of those of the input, refinements included (`up_typed`). The datatype
  of the input may have type parameters, of type arguments of integers,
  Booleans, their refinements and such datatypes (`argTys`): the fields are
  then checked in an environment of the type arguments, in which they resolve
  to the fields where the type parameters are the type arguments
  (`resolve_inst`). The program that the input is lowered to refines the fields
  of Logos as the input refines the fields that they are lowered from
  (`Link.refinements`, `linkProgram`), and compares functions as the input
  does (`InputRead.funEq`), so the theorem on the terms that it
  takes is `no_solution_of_reachedT`, for values of the variables of the query
  of their types in that program, which the values that the input's are
  lowered to are (`lower_typed`, where a refinement of a field may come from the
  type arguments, `refPos`, `typedCheck`). A value of such a datatype holds its type
  arguments without their refinements, as Inox's evaluator builds it, so the
  values of `List[{y > 0}]` and of `List[Int]` are of the same type arguments
  (`OfTy.adt`), and the kinds of the constructors are those of their fields at
  the type arguments of the instance that is matched (`Link.instTargs`,
  `Link.instFields`), so that the parameters of function values may be of such
  instances (`plainSort`, `plainField`), and a variable of a refined instance
  is of the kind of the values of its sort (`PlainFieldE`, `erase_erase`).
  `no_input_solution_of_false` says that the input has no solution, without the
  certificate, where a constraint is, after the steps of its simplification
  that hold, one that never evaluates to `true` (`never`), as the negation of a
  disjunction of `true`, or as a universal quantifier, over types that have
  values (`inhabited`), of such a body: every type of function values has
  one, that of a lambda whose body is a literal of the integers, the Booleans
  or a type parameter, or an error for another result type, as a function
  value is typed only where it has a value, and so has a tuple of such types.
  It also holds where a constraint is that a variable of a set of a refinement
  whose predicate is `false` isn't the empty set (`neEmpty`): such a set is
  empty, as Inox types it.
  The input reads the sorts that no definition declares, its uninterpreted
  sorts, as type parameters, whose values are the integers.
  `no_input_solution_tr` is `no_input_solution` where the facts that the check
  doesn't cover are trusted, in the graph of the function values of the input
  (`InputTrusted`), and `inox-solution --input` says how many facts it trusts,
  by the kinds of their rules.
  `no_input_solution_lowered` ([`Trusted.lean`](Inox/Trusted.lean)) also
  trusts the lowering, where the input is read and the certificate is in the
  fragment but the check doesn't match them (`LowerTrusted`): a solution of the
  input gives one of the query, in a graph of the functions that no equation
  defines, in which the facts that the check doesn't cover hold. On the corpus
  these two cover 3 more certificates, 68 of 72 in all; of the others, 2 have
  functions of `Unit`, which are outside the fragment, and the 2 of
  `domain-map-with-refined-values`, whose constant arrays Logos reads as
  declared symbols, are outside the fragment, as their base clauses are not
  the translations of the input.
  `no_input_solution_lamNe`
  ([`LamInput.lean`](Inox/LamInput.lean)) says that an input whose only
  constraint is that two lambdas of an integer differ has no solution where
  their bodies have outcomes (`outOf`): a comparison of linear functions of the
  parameter where the body has a value, and a piecewise linear function that
  is that value, through `let`s, conditionals and calls of functions whose
  bodies are assumptions. Its query is lowered to the inequality of integer
  constants of the lambdas and to whether the applications of their dispatch
  function differ at a point, and the equations of the dispatch function have
  the same outcomes (`lamNeCheck`): a solution of the input gives a point where
  one lambda has a value and the other doesn't, or both have different ones,
  so a solution of the query in the graph that answers the dispatch function
  with the values of the bodies, and the functions of failures with whether
  they fail, which `no_solution_of_reachedA` excludes.
  `no_input_solution_lamApp` says that an input whose only constraint is that
  its variable is a lambda whose application to an integer has a value has no
  solution where the outcome of the body at that integer is a failure or
  another value (`lamAppCheck`): the variable equals the lambda on the
  integers, as its parameters are integers. On the corpus, these theorems hold
  of the 3 certificates of `error-is-infeasible`, the 5 of
  `lets-and-assumptions-around-partial-terms`, the 5 of
  `ground-terms-that-evaluate`, the 4 of `arithmetic-over-partial-operands`,
  the 4 of `selections-of-constructions-with-partial-fields`, the first of
  `real-division-by-zero-is-infeasible` and the 3 of
  `constructions-under-invariants`, that of
  `bitvector-division-by-zero-is-total`, the 7 of
  `empty-function-codomains`, that of `empty-type-parameter`, that of
  `unification`, the 5 of
  `quantifiers-in-connectives-over-partial-bodies`, that of `size-negative`,
  the first of `none-comparisons-with-constructors-without-functions`, the 6 of
  `lambdas-with-partial-bodies-extensional`, the 4 of
  `functions-in-sets-and-fields-extensional`, that of `dependent-not-lucky`,
  that of `refined-result-of-a-curried-function` and the regression
  certificates of `LambdaPointers-Issue115`, `FunctionMatchers`,
  `SchedulerMulti`, the second of `Lambdas3` and the third of `STLCTerms`, and
  the 3 of `propositional-bound-quantifier`, that of
  `in-recursive-function-3`, that of `element-in-mask` and that of
  `sets-with-empty-base-type-are-empty`, 65 in all, as
  `inox-solution --input` says. The 5 of
  `cache-tree-inside-and-outside-of-a-quantifier-domain` and
  `cache-inductive-adt-inside-and-outside-of-a-quantifier-domain` trust their
  lowering: their variable of function values takes a datatype with a refined
  field, of which `OfTy` types more values than Inox does, so that the type
  that Inox gives the variable says nothing of its applications to them.
  The encoders aren't in this theorem yet.
- **The link between the proof and the script.** The checker checks that each
  assumption of the proof is the text of an assert of the script, up to how
  cvc5 prints testers (`(is C e)` for `((_ is C) e)`) and the insertion of
  several elements into a set, once the terms that the
  proof defines are in place. The theorem is about the assumptions as Logos
  reads them.

As for Logos itself: its parser is not verified, it doesn't read the constant
arrays of Inox's maps and bags, which are in cvc5's expert signature (the
checker then checks the rules, and Ethos the proof), and it reports a proof
outside of what its theorem covers as `incomplete`, which `inox-check` refuses.
