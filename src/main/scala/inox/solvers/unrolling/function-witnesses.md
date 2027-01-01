# Distinguishing inputs for first-class functions

This note states what the distinguishing inputs ("witnesses") in `WitnessTemplates.scala`,
`Templates.instantiateWitness` and the check loop of `UnrollingSolver.scala` guarantee, and sketches
why. It builds on the formalization in Nicolas Voirol's thesis, *Verified Functional Programming*
(EPFL, no. 9479, 2019), called "the thesis" below. Theorem and lemma numbers refer to its Chapter 2
unless stated otherwise.

## 1. The problem

Function equality is structural (thesis §2.1.1). Two lambdas are equal iff their normalized
structures coincide and their closures are equal (Lemma 7). This makes equality decidable, which the
completeness of model finding relies on, but it is not extensional: two distinct function values can
agree on every input.

Model extraction must map distinct model terms to distinct values. The thesis states this right after
its extraction rules (§2.2): for function terms `t1`, `t2` with extractions `v1`, `v2`,
`M ⊨ t1 ≃ t2` iff `v1 = v2`. The thesis gets it by extracting unknown functions as `λx. f_t(x)`, where
`f_t` is a fresh synthetic definition. Inox instead rebuilds a free function as an `if`-chain over the
applications in the model. It keeps distinct terms distinct with `uniquateClosure`, or with fresh
uninterpreted constants for cyclic values.

Either way, a counterexample can claim `f != g` while no input tells `f` and `g` apart. Under Scala
semantics such a counterexample is spurious. The thesis lists this under Future Work (Chapter 7),
where it suggests "generating clauses from which distinguishing inputs can be extracted". This is
that construction.

### Why it matters: counterexamples without function equality

The unrolling procedure of the thesis needs the target language to compare functions structurally.
Its completeness argument (Theorem 2) extracts models whose distinct functions may agree on every
input, and such a counterexample only means something in a language that can observe the
structure of functions. That is the most stringent requirement the technique places on a language.
Many languages don't meet it. Their function equality is reference equality, extensional
equality, undecidable, or doesn't exist at all.

With witnesses, the counterexamples no longer depend on function equality. By Theorem C and its
corollaries (§5), every pair of distinct functions in a model found with witnesses comes with an
input on which the two functions give different results. Each distinction the model makes between
functions is therefore observable through applications alone. The counterexample stays valid under
any function equality that separates functions with different results, structural, by reference or
extensional, and in a language with no function equality at all. Theorem D (§6) makes this
complete: whenever such a counterexample exists, the procedure finds one.

So the unrolling technique applies to arbitrary languages, whatever the operational semantics of
their function equality, or without one. Witnesses are used under the `none` (default) and
`extensional` semantics of function equality, where they hold by definition (§9). Under
`intensional` equality, distinct functions may agree on every input, so there are none, and the
procedure is the one of the thesis. The procedure can still compare functions structurally
inside the solver, to dispatch applications and to keep closures apart. The witnesses ensure that
the counterexamples it reports never rely on that comparison, or on evaluating equality between
functions at all.

The extracted model must not compare functions either. A free function `f: (Int => Int) => Int`
applied to `g` and `h` is extracted as an if-chain over its applications, and a chain that tests
`x == g` asks the language to compare functions. When `f(g)` and `f(h)` differ, `g ≄ h` holds and
the pair has a distinguishing input `w` with `g(w) ≠ h(w)`. The branch for `g` therefore tests
`x(w) == g(w)`, which separates `g` from `h` with one application and a comparison of results.
A branch tests its argument on the distinguishing input of each other argument at that position,
and results of function type are tested on their own distinguishing inputs, so curried arguments
are separated by a sequence of applications. Datatypes and tuples that contain functions are tested
on their constructor, and then on a field where they differ, preferring fields without functions,
so a function inside a datatype is also separated by applications. Such a model of `f` is still a valid model of `f(g)`
and `f(h)`: it maps `g` and `h` to their extracted results, since each passes its own tests and
fails the tests of the others.

This extraction falls back to comparing functions when no distinguishing input applies:

- two arguments are lambdas of the program under `intensional` equality, which are told apart by
  structure (under `none`, their witness is instantiated when extraction needs it, §9);
- the argument is a set, bag or map containing functions;
- the arguments get no instantiated distinguishing input, as under `intensional` equality, which has
  no witnesses, or for the functions in datatypes that a free function returns (§7).

Under `none`, the evaluator rejects these comparisons (§9), so such a model fails validation and
the answer is Unknown rather than a counterexample that compares functions. When models aren't
checked, a model whose `if`-chains fall back to comparing the arguments of a function gives Unknown
as well: `k(comp(λx. g(x), cst(q(g)))) ≠ k(λx. g(q(g) + q(g)))` was SAT that way. A requested witness
that is deeper than the current level doesn't lead to a fallback: the solver goes through the proof
check and unrolls until the witness is in reach.

The extraction of cyclic values as uninterpreted constants also still selects its branches by comparing values.

## 2. The construction

**Notation.** At step `i` of the procedure:

- `Φi` is the clause set of the thesis.
- `Bi` is the set of satisfaction assumptions (`templates.satisfactionAssumptions`). This is the
  thesis's `block(Fi) ∪ block(Ai, Λi, Di)`, together with the blockers for types and quantifiers.
- `U` is the set of user assumptions.

Inox registers a function term as *free* when nothing defines it. Each free term `f` has a guard
`g_f`, its blocker conjoined with "`f` is no known lambda". The free terms are:

- function-typed free variables,
- function-typed parts of free values (from type unfolding with `FreeGenerator`),
- function-typed results of applications of free functions, and
- function-typed witness arguments.

The blocker under which an application result is registered only bounds when its typing holds, so
a model could leave it false. A result therefore also gets an *activity literal*, implied by the
application's blocker (`resultGuards`), and its guard includes that literal.

Each lambda template `λ` has a start blocker `s_λ`.

**Pairs.** A pair `p = (f, h)` of terms of the same type is one of:

- `f` free and `h` another free term, with condition `c_p = g_f ∧ g_h`;
- `f` free and `h` a lambda template `λ`, with `c_p = g_f ∧ s_λ`;
- two lambda templates `λ1`, `λ2` that
  differ in structure, or share a structure but have closures that differ syntactically, with
  `c_p = s_λ1 ∧ s_λ2`. Under `none`, these pairs are only instantiated on demand.

Under `none`, the pairs that involve a free function are *on demand*
as well: they get no `eq_p` clause and stay out of `E_i` until a model shows both of their members.
A free function shows up when extraction reaches it, and a lambda when its start blocker holds in the
model. Validation then *promotes* these pairs (`promoteWitnesses`): they get their `eq_p` clause, join
`E_i`, and the model check runs again. From then on they follow the rules below.

Pairs are registered when their second member is (`LambdaTemplates.registerFunction`,
`instantiateLambda`, `equalityClauses`).

**Lambdas.** Under `intensional` function equality, Inox compares lambdas structurally: lambdas
with the same structure are equal iff their closures are, and the others are distinct. Under
`none` and `extensional`, only the direction that holds extensionally is kept. For lambdas with
the same structure and closure equalities `κ`, `c_p ∧ κ ⇒ λ1 ≃ λ2`, and the pair gets a
distinguishing input otherwise (§9).

**Equality literals.** Every pair gets a fresh literal `e_p` and the clause

    (eq_p)   e_p ∧ c_p ⇒ f ≃ h

**Instantiation.** Instantiating `p` (`Templates.instantiateWitness`) adds the following:

- fresh witness arguments `w̄` of the parameter types,
- a blocker `s_p` with `s_p ⇔ (c_p ∧ f ≄ h)`,
- the embedding of `f(w̄) != h(w̄)` under `s_p`, where functions are partial: either exactly one of
  `f(w̄)` and `h(w̄)` fails, or neither fails and their results differ (see
  `partial-execution.md` §4), under `none` as well as under `extensional`,
- the free typing of `w̄` under `s_p`, and
- where functions are partial (under both `none` and `extensional`), a fresh literal `d_p` and the
  clause

      (def_p)  d_p ∧ s_p ⇒ ¬fails(f(w̄)) ∧ ¬fails(h(w̄))

  Extracted models can't tell apart two functions that only differ in where they fail without
  comparing functions: their tests apply the functions, and applying a function where it fails fails
  the test (under `none`, function comparisons are forbidden; under `extensional` with propositional
  typing, they can't appear in non-proposition branches either). So when extraction needs to separate
  a pair whose witness fails on one side, the model checks assume that pair's `d_p` on demand
  (`UnfoldingModes.definedWitnesses`).

When `w̄` has function type, it is registered as free, so it gets pairs of its own.

`Ψi` denotes all the `eq_p` clauses together with everything instantiations have produced by step
`i`, including the later unfolding of what they introduced.

**Depth.** A pair has depth `d(p) = max(d(f), d(h)) + 1`, where terms of the query have depth 0.
Everything created while instantiating `p`, or later unfolded from it, inherits `d(p)`:

- the witness arguments,
- their type unfoldings (`typeDepths`),
- the results of applications on them (`appDepths`), and
- lambdas and lambda bodies instantiated for them.

**Level.** `L` is 0 until the first model is found, then grows by one with each unrolling. `E_i` is
the set of `e_p` for pairs not instantiated yet. It is assumed only while `L > 0`.

**Rules.** `Di` is the set of `d_p` requested by model extraction for pairs that must be told apart
without comparing functions (and not already refuted). The model check runs on `Φi ∪ Ψi` under
`U ∪ Bi ∪ Ei ∪ Di`.

If the check is UNSAT and `Ei` is not empty:

- **R1.** Let `N` be the set of literals `e_p` in the unsat core, or all of `Ei` when the solver gives
  no core. If some pairs of `N` have depth at most `L`, instantiate them and check again.
- **R2.** Otherwise, check again under `U ∪ Bi ∪ Di` (without `Ei` or direct ties). If that check is
  SAT, the equalities are to blame even though the core doesn't show it. Solvers don't reliably report
  every assumption they use: Z3 often leaves the equality literals out. In that case, instantiate every
  pending pair of depth at most `L`, or go to the proof check if there is none. If the check without
  `Ei` is UNSAT, continue with its result.

- **RD.** When a check without `Ei` (or direct ties) is UNSAT and `Di` is not empty, drop the `d_p`
  in the unsat core (or all remaining `Di` when the solver gives no core or none appear in it) and
  check again, so that unrelated pairs keep their `d_p` preference and no UNSAT answer assumes any
  `d_p`.

All further decisions are therefore based on a check that assumed neither `Ei` nor `Di`.

- **R0.** SAT, `L = 0`, and some pair is pending. Set `L := 1` and check again.
- **Otherwise**, the loop proceeds as without witnesses. SAT goes to validation, or to the finite
  range check for quantifiers. UNSAT goes to the proof check, which runs under `U ∪ R`, where `R` is
  the set of refutation assumptions, or answers UNSAT when there is nothing left to unroll.

The **finite range check** (thesis Chapter 4) also assumes `Ei` and `Di`, and applies RD, R1 and R2
to its own UNSAT answers.

**Extraction order.** Extraction rebuilds a free function as an `if`-chain over its applications in
the model. Its default branch, for inputs outside these points, is taken from the first application.
Applications to witness arguments are placed last (`isWitnessArgument`), so they give the default
only when the function has no other application, and the default is the same as without witnesses. Otherwise a witness point
could set the default to a value that breaks a quantified property of the function.

With a refined codomain, the default branch is instead a call to a fresh uninterpreted function of
the arguments, whose result lies in the codomain. Under `none`, the
conditions of the `if`-chain tell arguments apart by their distinguishing inputs, so when all
applications agree in the model, there is no condition to test. Such an argument then takes the
branch under the negated domain if it lies outside the domain, where the result needn't lie in the
codomain, and gives the whole model of the function otherwise.

**Arguments that fail.** Under `none`, the conditions of the `if`-chain test function arguments on
their distinguishing inputs, which can't tell apart two functions that only differ in where they
fail (`RD` makes them rare, but they may be the only ones, as for `g` and `λy. error` with
`g(0) = 1`). Such an argument needn't be told apart when every application at it has the same
result as the application whose condition is built, and the condition then leaves it out. When the
condition of an application leaves out every other argument, every application has its result, and
the extracted function is that result, so that no test is applied to the function that fails.

**Witness types.** The pairs are keyed by function types without refinements (`getType`), so the
witness arguments range over the parameter types without their refinements, as extensional
equality compares functions there: two functions that agree where the refinements of their
parameters hold may differ elsewhere. Outside of the domain, the result of an application only has
the result type without its refinements. So the codomain of an application on witness arguments is
only assumed where the arguments lie in the domain, also under `optAssumeChecked`, which otherwise
assumes it for every application, as the front-end has checked the applications of the program
but not the solver's own: a refined codomain that is empty outside of the domain would otherwise
keep the witnesses in the domain.

Unsat cores are only hints here. Every decision that matters is backed by a check, so no result
below depends on cores being correct or minimal.

## 3. Assumptions

- **(A1)** The guarantees of the procedure without witnesses, as in thesis Chapters 1 to 4. This
  includes their hypotheses: terminating definitions, and the essentially uninterpreted fragment
  for quantifiers. It also includes Inox's documented departures from the thesis.
- **(A2)** The underlying solver is sound and complete for the quantifier-free clause sets it
  receives. Nothing is assumed about its unsat cores.
- **(A3)** Extraction is consistent on active applications. If `M` satisfies the blockers, an
  extracted function applied to the extracted arguments of an application whose blocker holds
  evaluates to the extracted result. This is the property behind thesis Theorem 1 and item 5 of
  Theorem 2, which Inox's `if`-chains provide.

## 4. Witnesses are conservative

**Lemma W1 (inert equalities).** Every model `M` of `Φi ∪ Ψi ∪ X` extends to a model with
`e_p` and `d_p` false for every `p`, where `X` is any set of clauses that mentions no `e_p` or `d_p`.

*Proof sketch.* The `e_p` and `d_p` only occur in the antecedents of the `eq_p` and `def_p`
clauses. ∎

**Lemma W2' (witnesses are valid).** Under `none` and `extensional` function equality, every
counterexample `γ` that agrees with a model `M` of `Φi ∪ X` as in the proof of thesis Theorem 2
gives a model of `Φi ∪ Ψi ∪ X` with all `e_p` and `d_p` false.

*Proof sketch.* Under these semantics, two functions are distinct only if some input tells them
apart: under `extensional` by definition, and under `none` because a query can't compare functions,
so identifying the functions of `γ` that agree on every input leaves a counterexample (§9). Where
functions are partial, agreeing on an input means that both fail there or neither does and their
results are equal, under both semantics: under `none` too, a function of `γ` may give different
results to two functions that only differ in where they fail. Each instantiated pair `p` with
`c_p ∧ f ≄ h` gets such an input for `w̄`, on which exactly one of the applications may fail, and
`s_p` is false for the others. Requiring that neither fails, as the witnesses did under `none`
before, isn't valid: `g(0) = 1 ∧ k(g) = k(λy. error)` was UNSAT, although `g = λy. 1`, `k = λf. 0`
is a counterexample, as `g ≄ λy. error` had no witness and `g(0)` then failed. That requirement is
only the `def_p`, under `d_p`. The rest of `Ψi` is unfolded from the witnesses as calls and applications are in the
thesis, and its blockers follow the evaluation of `γ` on the witness applications, as in the proof of
Theorem 2. ∎

**Theorem A (proofs are sound).** If the procedure answers UNSAT, the query has no counterexample.

*Proof sketch.* An UNSAT answer comes from the proof check, where `Φi ∪ Ψi ∪ U ∪ R` is
unsatisfiable, or from a model check with nothing left to unroll, where `Φi ∪ Ψi ∪ U ∪ Bi` is
unsatisfiable. No `e_p` or `d_p` was assumed in either case: RD, R1 and R2 make every decision after
an UNSAT check under `Ei` or `Di` on a check without them. A counterexample would give a model of these clauses by
Lemma W2', as the counterexamples of thesis Theorem 3 (and its Chapter 3 and 4 counterparts) give
models of `Φi`. ∎

**Theorem B (models stay sound).** A model returned with SAT gives a counterexample, exactly as in
thesis Theorem 1.

*Proof sketch.* The returned `M` satisfies `Φi ∪ Bi`, and Theorem 1 applies. Under `extensional`, `M`
also satisfies the `eq_p` of the pending pairs, which make functions equal. That is sound for a pair
with a free function, which extraction takes to be the other one, and, under `none` and `extensional`,
validation only accepts the models that make two lambdas equal otherwise than by their structure and closures once their bodies are
shown to agree on every input (§9). The applications that
witnesses introduce, like `f(w̄)`, are embedded applications like any other. Their blockers are in
`Bi`, and extraction treats them as additional points of the `if`-chain. Each point agrees with the
dispatch interpretation in `M`, by congruence of the encoded application. So (A3) still holds.
Since witness points come last in the extraction order, the default branch is chosen among the
other points as before, so the finite range check of thesis Chapter 4 justifies quantified properties
of the extracted function as before. With
`optCheckModels`, every model is re-checked by the evaluator anyway. ∎

## 5. Distinguishing inputs

**Theorem C.** Let `M` be the model of a SAT answer under `none` or `extensional` function equality. Let `p = (f, h)` be a registered pair with `M ⊨ c_p`.
Then either `M ⊨ f ≃ h`, or `p` has been instantiated, `M ⊨ s_p`, and `M ⊨ f(w̄) ≄ h(w̄)`. In the
second case the blockers of both applications hold, since they lie in `Bi`.

*Proof sketch.* Models are only accepted from checks that assume `Ei`, by R0. If `p` is pending,
`e_p` was assumed, and `eq_p` gives `f ≃ h`. If `p` is instantiated and `M ⊨ f ≄ h`, then
`M ⊨ c_p ∧ f ≄ h`, so `M ⊨ s_p`, and the embedding of
`f(w̄) != h(w̄)` under `s_p` holds. ∎

**Corollary C1 (extracted functions differ on an input).** Assume moreover that extraction is
well founded on `M`: no cyclic function value is reached, so no uninterpreted constant is produced. Let `t1`, `t2`
be active terms of the same type, at least one of them free. If `M(t1) ≠ M(t2)`, then their
extractions differ, and the difference is observable through applications to extracted values.
For function types this means there are values `ā` such that `ext(t1)(ā)` and `ext(t2)(ā)`
evaluate to different values.

*Proof sketch.* By well-founded induction on the extraction recursion.

- **First-order sorts.** SMT model values are in normal form, so extraction is injective (thesis
  §2.2).
- **Datatypes.** Distinct values differ in their constructor, or in some field, and the induction
  applies to that field. Function-typed fields of free values are free terms.
- **Functions.** Theorem C gives `w̄` with `M(f(w̄)) ≠ M(h(w̄))`. Take `ā = ext(M(w̄))`. By (A3),
  `ext(f)(ā)` evaluates to `ext(M(f(w̄)))`, and likewise for `h`. The two results differ by the
  induction hypothesis. This works because function-typed results of free applications are
  registered as free terms, and the results of lambdas are embedded expressions. ∎

**Corollary C2 (comparisons agree with extensional equality).** Consider the evaluation of the
query on the reported counterexample. Each comparison between two function values, at least one
of which is the extraction of a free term, has the same outcome under structural and extensional
equality. Equal values are structurally equal, hence extensionally equal. Values that are not
equal differ on an input by C1.

Comparisons between two lambdas of the program are covered as well, since such lambdas form a pair
(§9).

## 6. Completeness

Under `none` and `extensional` equality, a witness constraint `f ≄ h ⇒ f(w̄) ≄ h(w̄)` holds by
definition (Lemma W2'). Completeness holds for the counterexamples that need finitely many
distinguishing inputs.

**Lemma W2 (finite rounds).** Between two unrollings, the procedure instantiates finitely many pairs.

*Proof sketch.* At level `L`, only pairs of depth at most `L` are instantiated. Instantiation creates
no terms of depth 0, and all unfolding of what it creates is deferred to the next unrolling (types
via `typeDepths`, lambda bodies via `appDepths`). By induction on `k`, there are finitely many pairs
of depth `k`:

- Pairs of depth 1 are pairs of depth-0 terms, and there are finitely many of those until the next
  unrolling.
- Pairs of depth `k + 1` involve terms of depth at most `k`. These terms come from finitely many
  instantiations of depth at most `k`.

R0 fires once per check. ∎

So an infinite run performs infinitely many unrollings, `L` grows without bound, and fairness of the
unrolling (thesis Definition 4) holds as without witnesses.

**Definition.** Fix a run, and let `Φ∞` and `Ψ∞` be the unions of its clause sets. A counterexample
`γ` is *finitely distinguishable* when some model `M*` of `Φ∞ ∪ Ψ∞ ∪ U` satisfies two
conditions:

1. **Agreement.** `M*` agrees with `γ` as in the proof of thesis Theorem 2: a blocker holds iff the
   evaluation of `γ` reaches its label.
2. **Finiteness.** The following set `T` is finite. It holds the calls and application/lambda pairs
   whose blocker holds in `M*`, and the pairs `p` with `M* ⊨ c_p ∧ f ≄ h`.

Intuitively, `γ` can be extended with distinguishing inputs for every pair of distinct functions it
involves, as Lemma W2' does, and only finitely many such inputs are needed. This fails when every
distinguishing input creates further distinct functions without end.

**Theorem D (completeness for finitely distinguishable counterexamples).** Assume (A2) and unbounded
unrolling. If the query has a finitely distinguishable counterexample, the procedure answers SAT.
Theorems B and C then apply to that model.

*Proof sketch.*

1. **The check without equalities is eventually SAT.** `M*` satisfies `Φi ∪ Ψi ∪ U`. It also
   satisfies every blocker assumption of `Bi`, except the ones guarding pending items of `T`. By W2
   and fairness, there is a step after which every call and application of `T` is unfolded, and
   `L` is at least the depth of every pair of `T`. From then on, `M*` satisfies every check that
   doesn't assume `Ei`.
2. **Termination.** Suppose the run is infinite, and consider the steps after the one given by step
   1. An UNSAT model check under `Ei` instantiates pairs in its core (R1), finitely often per level
   by W2. Once R1 has none left to instantiate, R2 runs the check without `Ei`, which is SAT by step
   1, and instantiates every pending pair of depth at most `L`. This includes every pending pair of
   `T`. After finitely many steps, every pair of `T` is instantiated. `M*` then falsifies no
   assumption of the model check under `Ei`, so that check is SAT.

   For quantified queries, the finite range check assumes `Ei`, and applies R1 and R2 the
   same way. The completeness argument of thesis Chapter 4 then applies to it. The model is
   extractable and valid by Theorem B, except for the implementation limits under §7. ∎

R1 may instantiate pairs outside `T`. This is harmless, because W2 bounds the number of
instantiations per level.

On-demand pairs (§2) leave the argument unchanged for the pairs a model shows: such a model goes to
validation, which promotes them, so every pair of `T` that models keep showing ends up in `E_i`.
Pairs that no model shows never need a distinguishing input, since extraction never compares their
members. Each validation promotes finitely many pairs (W2 bounds the terms of each round), and a
promoted pair is never on demand again.

**Theorem E (refutable queries still terminate).** If `Φk ∪ U` is unsatisfiable under the
refutation assumptions for some `k`, which is the thesis's condition for proofs, the procedure
answers UNSAT after finitely many steps.

*Proof sketch.* Each unrolling is reached after finitely many steps (W2), and unrolling stays fair
despite the witnesses' extra calls, because each generation is finite. After the unrolling that
covers `Φk`, every model check is UNSAT. Each UNSAT check reaches the proof check after finitely many
steps: R1 and R2 instantiate finitely often (W2) and then move to the proof check rather than
unrolling directly. The proof check is then UNSAT, because `Φi ∪ Ψi ∪ U ∪ R ⊇ Φk ∪ U ∪ R`. ∎

The remaining gap is a counterexample that needs infinitely many distinguishing inputs. There the
procedure keeps unrolling and gives no answer, in the same way the procedure without witnesses gives
no answer on an unsatisfiable query it can't refute.

Under `intensional` equality, a counterexample may need two distinct functions that agree on every
input, as in `f == (x => g(x))`. There are no witnesses there, so thesis Theorems 1 to 3 apply
unchanged, and models may compare functions.

## 7. Limitations

- Theorem D needs unbounded unrolling. With `optUnrollBound`, the answer can be Unknown.
- Corollary C1 needs well-founded extraction. Cyclic values are extracted as uninterpreted constants, and nothing
  is claimed for them. Under `extensional`, the evaluator may then fail to compare two functions by
  their results, so the model is rejected and the answer may be Unknown (test: distinct functions
  over a recursive type with function fields).
- Nullary functions are no exception. Their distinguishing input is the empty argument list, so
  instantiating a pair of nullary functions adds `f ≄ h ⇒ f() ≄ h()`, that is
  `f() ≃ h() ⇒ f ≃ h`, which holds under `none` and `extensional` equality.
- Decoding backends can fail to extract models with function-typed witnesses (cvc5 at the time of
  writing). The answer is then Unknown.
- Activity literals are only added for function-typed application results. A function stored in a
  datatype that a free function returns is registered under its typing blocker. That blocker bounds
  but doesn't force the typing, so Theorem C relies on that blocker being true for such functions.
  When it isn't, two such functions can be distinct in a model without a distinguishing input, and
  under `none` the model is then rejected (test: functions applied to functions returning datatypes
  without function equality).
- Cost: no witness is instantiated before the first model (R0). Queries that never have a model, such
  as most verification conditions, only pay for the `eq_p` clauses, whose literals they never assume.
- Cost of models: every function term the unrolling creates is paired with all earlier terms of its
  type. On Stainless's `Berardi1`, where application results of function type keep appearing, the
  pending pairs grew from 238 to 5,400 over 14 unrollings, all at depth 1, and every model check
  assumed their equalities. The query went from 1 s to 40 s on Z3 and 6 min on cvc5, ending Unknown
  as before. Promoting pairs only once a model shows them (§2) brings it back to 1 to 4 s. Under
  `extensional`, pairs can't wait for a model, since `f ≄ h` must imply a distinguishing input in
  refutations as well, so this cost remains there.

## 8. Tests

`src/it/scala/inox/solvers/unrolling/FunctionWitnessSuite.scala` runs every test under `extensional`
equality unless stated otherwise, on the unrolling solver (SMT-LIB Z3 by default), with and without
model finding, and with `optCheckModels`.
Theorem B is therefore checked on every model.

| Property | Tests |
|---|---|
| C, C1 on free/free and free/lambda pairs | distinct first-order functions; distinct function and lambda; distinct function and closure; distinct functions agreeing on an input; distinct nullary functions; distinct nullary function and lambda |
| C1 through argument and result types | distinct functions of several arguments; distinct curried functions; distinct higher-order functions |
| C1 through datatypes and type parameters | distinct functions in datatypes; distinct functions on a type parameter; distinct functions over a recursive type with function fields |
| D with many pairs, a finite domain, unfolding and quantifiers | many pairwise distinct functions; all Boolean functions; distinguishing input that needs unfolding; distinct functions next to a recursive function |
| Intensional counterexamples, without witnesses | structurally distinct, extensionally equal lambdas; distinct functions equal on every input; more distinct Boolean functions than extensional ones; unsatisfiable query about distinguishing inputs (UNSAT under `extensional`); eta-expanded closure remains distinct; nullary functions with equal results; intensional counterexample that needs unfolding; intensional counterexample over a recursive type with function fields; no distinguishing inputs under intensional equality |
| A, E on refutable queries | equal functions agree; unsatisfiable query with distinct functions |
| Extraction without comparing functions (§1) | functions applied to distinct functions; functions applied to a function and a lambda; functions applied to distinct curried functions (skipped on unrollz3, whose models give `f` the same result on both arguments); distinct higher-order functions |
| Rejecting comparisons under `none` (§9) | function comparisons are rejected without function equality; function comparisons at type parameters are rejected without function equality; function comparisons in callees are found at their type arguments (an intermediate callee, polymorphic recursion); comparisons with constructors without functions are accepted |
| Models under `none` and `extensional` (§9) | functions applied to functions without function equality (lambda pairs on demand); free functions passed to a function without function equality (free pairs promoted from on demand, §2); functions applied to datatypes with functions without function equality; functions applied to curried lambdas without function equality (requested witnesses deeper than the level); functions applied to functions returning datatypes without function equality (§7); models with extensional function equality; `function-semantics/none-functions-that-only-differ-in-where-they-fail.smt3` |
| Refutations under `none` and `extensional` (§9) | intensional counterexamples don't exist without function equality; extensionally equal functions are equal; extensionally distinct lambdas are distinct; structurally distinct lambdas remain distinct |
| Evaluation (§9) | quantified function comparisons are evaluated extensionally; `EvaluatorSuite`'s "Function equality" (rejected under `none`, by results under `extensional`, undecidable comparisons, tuples, intensional) |
| Incremental state | incremental solving |

## 9. Function equality semantics

`optFunctionEquality` (`--function-equality`) selects the semantics of equality between functions.
§2 to §6 describe `none` and `extensional`.

| Setting | Comparisons in queries | Witnesses | Lambdas | Evaluator |
|---|---|---|---|---|
| `none` (default) | rejected | unconditional, on demand | no structural inequality, witnesses on demand, equal bodies checked | rejected |
| `intensional` | structural | none | structural | structural |
| `extensional` | extensional | unconditional | no structural inequality, lazy witnesses, equal bodies checked | by results |

**`none`.** `assertCnstr` rejects a query that compares values whose type contains functions,
directly or in a function it transitively calls. Callees are checked at the type arguments of their
calls, so `jixx[A, B]`, which compares values of type `A`, is rejected when called with
`A = U => Boolean` (Stainless's `Berardi1`). The type parameters of the query itself are assumed to
admit equality, and past eight instantiations of the same function (polymorphic recursion), its
generic body is checked instead. #34 replaces this check with equality types.

Without comparisons, a query can't observe function equality: functions only occur in applications,
and a model stays a model when functions that agree on every input are identified. Where functions
are partial, functions agree on an input when both fail there or neither does and their results are
equal: `λy. 1` and `λy. error` don't, and a free function may give them different results. So the solver
may interpret function equality as extensional equality, and witnesses hold unconditionally, in
refutations as well as in models. A query that needs two functions to be distinct while they agree on every input, like
`f(g) ≠ f(eta(g))`, is UNSAT, which is the correct answer in a language without function equality.

Lambdas aren't compared structurally, but their equality is observed through their applications:
two lambdas with the same value in a model share its applications, whose results may then be those
of one body only, and a free function applied to them can only give them the same result. So a
model that gives two lambdas that differ in structure (or in closures) the same value is only
accepted once their bodies are shown to agree on every input, as under `extensional` (see below).
Without that check, `k(λx. ite(kb(λy. x + y), 1, 0)) ≠ k(λx. ite(kb(λy. y + x), 1, 0))` was SAT:
the model gave the inner lambdas the values of the outer ones, and extraction told the inner lambdas
apart on the outer pair's distinguishing input, on which the results are those of the outer bodies.
Giving every pair of lambdas a distinguishing input when it is created makes some queries much
harder (TIP's `Lang` hangs Z3). So lambda/lambda pairs are registered without an equality literal
(`WitnessTemplates.onDemandWitnesses`), and are only instantiated when extraction needs to tell two
lambda arguments of a free function apart. The solver then instantiates them and checks again.

**`extensional`.** Comparisons are allowed and mean extensional equality. Witnesses hold
unconditionally, so `f ≄ h ⇒ f(w̄) ≄ h(w̄)` is an extensionality axiom. Refutations rely on it:
`(f ≠ g) ∧ ∀x. f(x) = g(x)` and `g ≠ eta(g)` are UNSAT. Pairs of lambdas that differ in structure or
closures get the same lazy witnesses as free functions (§2): the lambdas are assumed equal when
looking for a model, and the witness is instantiated once that equality is in an unsat core, up to
the depth that the unrolling has reached. `id ≠ alsoId` is UNSAT this way.

Assuming that two lambdas are equal doesn't give a model, though. A free function can be taken to be
any other function, but two lambdas that differ in structure or in closures are only equal if they
agree on every input, which neither the unfolding nor the witness establishes: the witness only
tells distinct functions apart. Without the model check, `(λz. z = 0) ∈ {λz. z = 1, λz. z > 0}` was
SAT this way. So when a model makes such lambdas equal (and the structural rule doesn't), validation
compares their bodies (`Templates.instantiateComparison`). It instantiates the bodies on fresh
arguments `w̄`, as the bodies of fresh functions rather than of the lambdas themselves, since the
query may make the lambdas equal and their applications on `w̄` would then be equal too. Under
fresh literals `k_p` and `c_p`, `w̄` lies in the parameter types, and the bodies differ on `w̄`
(exactly one fails, or neither does and their results differ). `k_p` stands for two literals, one
that unfolds the bodies and one that states they differ, so that certificates define each symbol
before the symbols whose definitions mention it. The checks below assume `c_p` with
`k_p`, which holds in `M`. Then:

- If the check under the refutation assumptions, `k_p` and `c_p` is UNSAT, no solution has the bodies differ
  on any input where `c_p` holds, by Theorem A. The lambdas are extensionally equal, and the models
  may keep them equal.
- Otherwise, if the check also assumes a literal `x_M` under which, with `c_p`, the captured values have their
  values in `M` (those without functions, whose encodings in `M` aren't values) and is UNSAT, the
  bodies agree on every input with these captures, and `M` may keep the lambdas equal. As `M`
  satisfies the unfolding, so does `x_M` unless the encoding of a value of `M` differs from it, and
  the check would then be UNSAT whatever the bodies: so the check without `k_p` must be SAT.
- Otherwise, the check under the satisfaction assumptions, `k_p` and `x_M` gives an input `ā` on
  which the bodies differ with the captures of `M`, and the lambdas are applied to it under `c_p`
  (`Templates.instantiateProbe`): equal functions have the same applications, which the bodies
  define, so the next models can't keep them equal with the same captures, and refutations can use
  that they differ on `ā`. This refutes `(λz. z = 0) = (λz. z = 1)`, and finds `c = 1` in
  `(λz. z + c = 1) ∈ {λz. z = 0}`.
  `ā` is built from `M'` (the model of the comparison) along its type. A function, wherever it
  occurs (in a field, in the results of another function, ...), is given by a fresh lambda that
  captures nothing, with the values (or failures) that `M'` gives it on the inputs that the
  unfolding applies it to: the bodies only observe it through these applications, so it tells them
  apart as well, while `M'`'s own extraction may call fresh functions. Functions nested in the
  results of others are built up to a fixed depth, past which they are the simplest value of their
  type (as in streams of functions). The inputs of these applications that aren't values (functions, again) are given by
  the applied terms themselves, which the fresh lambda then compares extensionally. A value of an
  abstract type (type parameter, uninterpreted sort) has no encoding as a value, so it is given by
  a capture of the lambdas that has it in `M'`. This refutes `(λf. f(0)) = (λf. f(1))`,
  `(λg. g(λx. x)) = (λg. g(λx. 0))` and `(λz. z = s) = (λz. z = t)` with `s ≠ t`. The probe only
  instantiates definitions, so it is sound whatever `ā` is: `ā` only matters for refuting `M`.
- A pair is only applied to one such input per unrolling, and not at all when one of its lambdas
  was created by the comparisons and probes of the unrolling (which create lambdas, whose
  comparisons and probes create more), so that each model search terminates. When
  a later model of the same search makes it equal again (or no such input is found), the
  model checks assume a literal `n_p` with `n_p ∧ c_p ⇒ λ1 ≄ λ2` (or the closures are equal) until
  the next unrolling, which keeps them apart (`WitnessTemplates.lambdaDistinctions`). The unrolling
  then tries the first check again, and the models may make them equal again.

The `k_p`, `x_M` and `n_p` only occur in antecedents and are never assumed by refutations of the
query, so they are inert there as the `e_p` are (Lemma W1). The `n_p` are handled like `Ei`: R1 and
R2 apply to the checks under them. A query that is only satisfiable with lambdas equal whose
comparison stays undecided isn't answered.

Under `none`, that can go on forever. When a lambda captures a function, its body may only differ
from the other one's with the captured function left free, so the probes never refute the models
that make them equal, and the distinguishing inputs that could refute the query are only
instantiated when extraction needs them, which these models never reach:
`k(λx. k(wr2(λy. x + y))) ≠ k(λx. k(λy. y + x))`, with `wr2(q) = λx. q(x)`, unrolled forever. The
models may also make two lambdas equal without needing it, with probes that don't converge either:
`e => e < a` and `e => e < b`, with new values of `a` and `b` in each model (Stainless's
`InductTacticTest`). So once a pair has been probed three times and a model makes it equal again,
the model checks keep it apart for a round, and when a model of a later round makes it equal again,
the answer is UNKNOWN (`UnrollingSolver.maxLambdaProbes`). Under `extensional`, the lazy witnesses of the pair refute it.

Instantiating lambda witnesses eagerly, with each new lambda, doesn't terminate. A witness can
create lambdas on the spot (eg. in the typing constraints of application results, as in Stainless's
encoded programs), and each new lambda is compared to all earlier lambdas of its type. In
`LawTypeArgsElim`, a single forall-checking solver reached witness depth 3056, with about 3000
lambdas and 6000 witnesses, without unrolling once. Bounding that depth by the unrolling made each
round finite, but the lambdas still grew from round to round (124, 623 then 1122 over rounds 4 to 6).
With lazy witnesses, the same check passes, in 6 s to 2.5 min depending on the run.

**Evaluator.** `RecursiveEvaluator` follows the semantics. Under `intensional`, it compares
functions structurally. Under `none`, comparing two functions is an evaluation error: queries can't
compare functions, and extracted models don't either (§1), so a comparison can only come from a
fallback of the extraction, and the model is then rejected. Values that hold functions can still
be told apart elsewhere, eg. by their constructors. Under `extensional`, it compares functions by
their results. Structurally equal values are equal. Otherwise, the values are applied to the closed
subexpressions of the parameter types that they contain, and to the simplest values of those types.
For extracted models these include the distinguishing inputs. The values are distinct if some
input tells them apart. When quantifiers are evaluated (`optEvalQuantifiers`, as for model
validation), a solver then decides the comparison as it decides a quantifier, under the same
semantics and with the model's interpretations (`SolvingEvaluator.onLambdaComparison`). The values are
equal if it refutes `λ1 ≠ λ2`, which is sound. They are distinct if it gives an input on which their
applications differ and evaluating them on that input confirms it, since the solver's model isn't
checked. The comparison is an evaluation error otherwise. Ground simplification
and model validation follow, so a model is never accepted on a comparison that the semantics
doesn't make. `SolvingEvaluator` checks quantifiers under the same semantics.

The evaluators that read the solvers' own models (`modelEvaluator` in `UnrollingSolver`, and the
one that completes SMT-LIB Z3 models) always compare functions structurally. A function in such a
model is a function value of the encoding, eg. the argument that the model of `k` tests in
`(ite (= x f) 6 4)`, so structural equality is exactly the solver's equality. Extraction depends on
this to evaluate the applications of free functions to functions.

