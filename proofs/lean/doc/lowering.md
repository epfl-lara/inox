# The lowering of the input to the query, as one theorem (design)

Status: design agreed on 13 December 2026 (function checked by equality, proved through `Lowers`).
Implemented so far: `lower` on the first-order theories supported by `Lowers` (booleans, integers, unit, chars, strings, reals, bit-vectors with signed/unsigned `.sbv` coercions, ADTs with `selData`, tuples, direct `.set` and map-encoded `.mset` sets including arbitrary-depth nested sets via `EK.set`, maps, floating point including `fpToBvEnc`, non-primitive equalities, and `unintsT`) and on function values (applications through dispatchers or `mkClo` closures, lambdas, uninterpreted calls), in `Lowered/Lower.lean`, and `lower_lowers` (`Lowered/LowerSound.lean`), with `mergeOf`/`constOf`/`fpOf` lookups populated by `Link.sig` (`Joined/Names.lean`). Function values still follow the `Lowers` encoding of today (`.code` and `.fn` kinds); replacing `mkClo` with codes is the intended-model stage. The conjunct of a constraint, under the typings and the other constraints as assumptions,
is `lowerC` (`Lowered/Conjuncts.lean`), and it is true where the typings and the constraints of the
input are (`lowerC_true`, `Lowered/ConjunctsSound.lean`, from `lowers_eval` through `LowSound`).
The link check accepts a query expression that is that conjunct (`lowerOk` in `linkCheckAt`),
and `no_input_solution` covers it through `lowerC_eval`, so the lowering is already sound end to
end where it applies. The input half of `no_input_solution` is its own theorem, `input_link_model`: a solution of
the input gives a model of the query (`LinkModel`: a graph and values that make the query true,
with what the script half asks of them), and `no_input_solution_atTr` composes it with
`no_solutionQ_of_reachedTrAt`. `lower_solution` is that theorem with `lowerCheck` for
`linkCheck`. Quantified constraints, the check of its own and `lower_solution` are next.

## What has to be proved

The end-to-end theorem composes two halves. The script half says that the query that cvc5
refuted has no solution (`no_typed_solution_tr`, `¬ Solution G O Pq D Γq Qq vs'`). The input half
has to say:

> every solution of the input, after its encoders and its recorded steps, gives a solution of
> the query.

That is one statement about one map from solutions to solutions. Written in Lean, it is the theorem
this design is for:

```lean
theorem lower_solution (hO : O.Sound) (hL : lowerCheck R r L = true) :
    ∀ vs, InputSolution O R vs →
      Typed (intended R r L vs) O R r L (lowerSol R r L vs) ∧
      Solution (intended R r L vs) O (progT R r L) (dataOf r) (varsR r)
        (queryOf r.tuples (appIds r) r.query) (lowerSol R r L vs)
```

where `lowerSol` lowers the values of the input's variables (and adds the witnesses of the query's
own variables, below), and `intended` is the graph of the query's free functions in the intended
model of that solution: dispatchers, uninterpreted functions, invariants, constant maps,
floating-point operations. The check `lowerCheck` is an equality: the query is the lowering of the
simplified input. Nothing in it searches.

## What there is today

- `Lowered/Relation.lean`: `Lowers S Γ e e' k`, 160 constructors, each with an evaluation case in
  `lowers_eval`. Many are encodings (kinds of bit-vectors, chars, unit, codes, sets, maps,
  floating point). Some are not encodings but rewrites that Inox's simplifier or the way Logos
  reads terms made: `inline`, `beta`, `betaInl`, `iteOr`, `implOr`, `notGt` and its siblings,
  `plusZero`, `timesOne`, `letDrop`.
- `Lowered/Check.lean`: `lowersCheck`, which decides `Lowers` for a pair `(e, e')`. It is already a
  function, but of two arguments: it checks a guess, it doesn't produce the query.
- `Joined/Foralls.lean`: `linkCheck`, which for each conjunct `q'` of the query looks for any
  input constraint `q` that relates to it, through `holdsCheck` (conjuncts that hold through
  `And`, `Or`, `IfExpr`, `Assume`, skolemized quantifiers), `letsCheck`, `plowP` (propositions),
  `litOk` (Booleans of the query) or `witDefOk` (definitions of witnesses). Each of these is a
  different way a query conjunct may come from the input.
- `Joined/Names.lean`: `Link`, with 20 fields besides the names (`ψ`, `ψr`, `fnT`, `lm`, `gt`,
  `wa`, `ur`, `rf`, `υ`, `θs`, `mg`, `cs`, `fps`, ...). Most fields are a special case of
  "how a type, a value or a function value is lowered", added one shape at a time.
- `Lowering.lean`: the port of the Scala lowering of printed sources to the session's syntax. It
  is syntax (`Sexp` to `Sexp`) and Accept uses it. It is not the lowering this note is about,
  although the query is, in the end, what it makes of the printed simplified input.

So the relation is not where it goes wrong. What goes wrong is that nothing determines the query
from the input: the link guesses which constraint each conjunct comes from, how each variable is
lowered (`ctxD`, `fnSort`, `dataKind`), and which special theorem applies. Each new shape becomes a
new field, a new alternative in `linkCheckAt` or a new theorem variant.

## Function or relation

**Decision proposed: the lowering is a function, and its soundness is proved through the
relation.**

```lean
/-- what Inox and Logos make of an expression of the input, under the types of its variables -/
def lower (E : LEnv) (Δ : TyCtx) : Expr → Option (Expr × LK)
/-- the sort that values of a type are lowered to, without its refinements -/
def lowerTy (E : LEnv) : Ty → Option (Ty × LK)
/-- the value that a value is lowered to, given the codes of the function values -/
def lowerV (E : LEnv) (κ : Codes) : Ty → Value → Option Value

theorem lower_lowers (h : lower E Δ e = some (e', k)) : Lowers (E.sig) (E.ctx Δ) e e' k
theorem lower_eval  (h : lower E Δ e = some (e', k)) (hv : eval ... e = .Ok v) :
    ∃ v', feval (intended ...) ... e' = .Ok v' ∧ VK ... k v v'   -- lower_lowers + lowers_eval
```

Why a function:

- It is what the theorem needs: one query per input. The check becomes `q' == lower q`, which is
  decidable without search, cannot accept a query for the wrong reason, and fails with a precise
  position (the first subterm where the query differs from the lowering).
- Inox's lowering is deterministic: the template generator, the printer, `Lowering.scala` and
  Logos's reader are all functions. A relation is only needed where the checker doesn't know what
  Inox did. Principle 1 of the design guide says that information belongs in the certificate,
  not in a search.
- The kinds (`LK`) the relation threads by hand become the output of `lowerTy`: they are
  determined by the types of the input, not chosen per occurrence.

Why prove it through the relation rather than directly:

- `Lowers` and `lowers_eval` are already one lemma per constructor (principle 6), and about
  7,000 lines. `lower_lowers` is a structural induction whose cases each name one constructor;
  it adds no evaluation reasoning.
- The relation then becomes the specification of the encodings, and stops being a check. Its
  constructors for rewrites (`inline`, `beta`, `iteOr`, ...) are not reachable from `lower`, which
  makes visible which ones are waiting for recorded steps (principle 3) and lets them be retired.

The alternative, a function with a direct evaluation proof and no relation, gives the same theorem
for more work, and loses the per-constructor lemmas that other threads extend. It is worth it
only if `Lowers` turns out to be the wrong shape for function values; nothing so far says it is.

## What the lowering is a function of

`LEnv` holds only what the certificate states:

- the names of the witness (`names`: variables, functions and their instances, constructors,
  selectors, testers, sorts), read once in `readLowering`;
- the dispatcher of each function type without refinements (`dispatchers`);
- the interpretations of the uninterpreted functions (`interpretations`);
- the invariant function of each sort (`invariants`);
- the function-equality mode and the function-types mode of the input.

`TyCtx` is the types of the variables in scope, which the input reader already has (`R.vars`,
the parameters of definitions, the binders of lets, lambdas and quantifiers). The lowering is
type-directed: the case of `Plus a b` is `bvadd` or `+` according to the type of `a`, a
variable of a signed bit-vector type is the signed view of an unsigned one, a char is a 16-bit
bit-vector, and so on, all read off `lowerTy`.

The function covers the semantics' expressions, types and values. Where a construct isn't covered
yet, `lower` returns `none` and the check fails: that is a gap in one place, by construct, not a
certificate shape.

## Refinements and typing guards

Refinements never appear in the query as refinements. They appear in three ways, which become one.

1. `lowerTy` erases them: `RefinementType x T p` is lowered as `T` is. Values are not changed by
   erasing a refinement, so `lowerV` doesn't look at it either.
2. What a refinement states enters the query as a typing marker,
   `((as typing!0 <sort>) "<mode>" x ...)`, whose meaning the `where` of the template gives and
   the typed script theorem gives a semantics (design guide, principle 4). The lowering lowers
   a marker like any other call: to the marker of the lowered sort.
3. The one lemma that makes markers hold:

   ```lean
   theorem typed_lower (hT : O.has_type P env v T = true) (hv : lowerV E κ T v = some v') :
       TypingHolds (intended ...) (lowerTy E T) mode v'
   ```

   by induction on `T`: a refinement holds of `v` because `has_type` checks it, and its lowering
   is the lowering of its predicate (`lower_eval`); an ADT with an invariant holds through the
   invariant function of the witness; a function type holds of a code because every value
   that the intended model's dispatcher gives is a lowered value of the codomain, which is again
   `typed_lower` at a smaller type; a pi type does the same with the parameters bound.

Every special case of the link today is this lemma at one type:

| Today | Is `typed_lower` at |
| --- | --- |
| `typings`, `var_typing_holds` (invariants of variables and fields) | an ADT with an invariant |
| `L.refinements`, `appRefs`, `resultRefsOf` | a refined variable, a refined codomain |
| `L.ur`, `unintRef` | the refined result of an uninterpreted function: the type of its interpretation |
| `fnRefM`, `piRefM` (PRs 559, 560) | a function type whose codomain is refined, or a pi type |
| `SetRefs` (stated as a condition) | a set of a refined element type |

So refinements enter uniformly by the type of the value they are about, and the guards of a query
are proved from the input's typing of its solution, which `InputSolution` already gives.

## Function values and dispatchers

One encoding, whatever the mode:

- `lowerTy (FunctionType ts u)` is the code sort, with kind `.code g` where `g` is the dispatcher
  of the type without refinements, from the witness.
- `lowerV` sends a function value to its code `κ f`. `Codes` is the assignment of codes: one code
  per closure under intensional equality, one per behaviour class under extensional equality
  (`FunCodes.classes`), any injective one under none. The mode changes `κ`, not `lower`.
- `lower (Application f es)` is the call of the dispatcher on `lower f` and `lower es`.
- `lower (Lambda ps b)` is the symbol of the lambda that the witness names (its closure variable
  or code constant), whose value in the lowered solution is `κ` of the closure.
- The intended model interprets each dispatcher by the semantics' application:
  `intended g (code c :: as) = lowerV (apply (κ⁻¹ c) (lowerV⁻¹ as))`, defined where the
  application has a value. `lowers_eval`'s `hApp`, `hUn` and `hLam` are then facts about that
  one graph, proved once, instead of hypotheses discharged per link field.

This removes the per-shape fields: `ψ`, `ψr` (curried results are the dispatcher of the result
type), `fnT`, `gt`, `wa` and `lm` (all "which dispatcher applies this value", which `lowerTy`
answers), and `υ` (the code of an interpretation is `κ` of that interpretation).

On the question from the lambda-mode thread: the lambda equations of the script (`r.lambdas`,
`LamClos`, `LamVal`) are clauses of rules, of kinds `LambdaEquality`, `SameLambda` and
`Dispatched`, and say that the intended model's dispatcher agrees with the lambda's body. They are
for the rule-kinds thread to prove in the intended model, not something the lowering reads. The
lowering needs only that a lambda lowers to the code of its closure. So `mkClo` closures, and the
question whether `trV` of a `mkClo` equals `trV` of the body closure, go away rather than being
generalized.

## What the query is, read from the certificates

The input constraints and the query conjuncts of the v9 certificates (dumped with the input
reader, `Link.choose` and `queryOf`) show what the function has to produce, beyond the names:

- **Sums and products**, as Logos reads them back: `a + b` is `a + (b + 0)`, except that Inox
  prints a sum whose second operand is a sum as one sum, so `a + (b + c)` is `a + (b + (c + 0))`.
  Products end in `* 1` the same way. Bit-vector operations end in their neutral element, and
  string concatenations in the empty string.
- **Negations** of comparisons, conjunctions and implications are pushed in: `¬(a > b)` is
  `a ≤ b`, `¬(a ∧ b)` is `¬a ∨ ¬b`, `¬(a ⇒ b)` is `a ∧ ¬b`.
- **Lets** are inlined. A Boolean let whose variable is unused is kept as the self-equality of
  its value, `(v = v) ∧ b`; one in an arithmetic position is dropped.
- **Typing guards.** A constraint over a variable whose type has an invariant, or holds fields
  that have one, is the assumption of their typing: `assume (inv x) q'` for a sort with an
  invariant, and `assume (if (is x C) (inv x.f) true) q'` for an `Option[Pos]`, with `true` as
  the test of a sort of one constructor. These are the typing markers of the free variables,
  one level unrolled, which `typed_lower` makes hold.
- **Several constraints** become one conjunct: the first, under the assumption of the others,
  `assume (and c2 ... cn) c1`.
- **Extra Boolean conjuncts** (`@u.4`, `(not @u.9)`) are blockers and quantifier literals of
  the templates, whose meanings the certificate gives.
- **Function equality** under extensional equality becomes code equalities plus the
  definitions of witnesses of disequality, `w = ¬(app f x = app g x)`.

## Lets, quantifiers and the query's own variables

- `Let x a b` is lowered by substitution, `lower b` under `x ↦ lower a`: that is what the printed
  source becomes once cvc5 has read it. There is no `letDrop`: an unused let lowers to its body,
  and the value of `a` exists because the input evaluated it.
- `Forall ps b` in a positive position lowers to `Forall (lowerParams ps) (lower b)`.
- A quantifier in a negative position is skolemized by Inox: the query has a variable of its own
  for each parameter, with the counterexample meaning that the certificate gives (`cx`). The
  lowering lowers `¬ ∀ x. p` to `¬ p[x ↦ c]` with `c` named by the certificate, and `lowerSol`
  extends the lowered solution with a counterexample, which exists because the input's `¬ ∀`
  holds. This is the one place where `lowerSol` is not `map lowerV`; it replaces `ω`, `skolemVars`,
  `fwits` and `witDefOk`.
- Booleans of the query that the template introduces (`litOk`) are blockers and literals of
  quantifiers; with the meanings of the `where`, they are lowered from the input like any other
  subterm: a blocker is the condition of its path.

## Conjuncts

The certificates show one conjunct for the constraints of an input: the first constraint, under
the assumption of the typings of the variables and of the other constraints, `assume g1 (… (assume
cn c1'))`, where an assumption `And [a]` is printed `a` and `true` is left out. `lowerC` gives that
conjunct, and `lowerC_true` says that it holds, with enough fuel, where the typings and the
constraints are Booleans that are true; what it takes of the lowering is `LowSound`, that an
expression lowered at the kind `any` evaluates to the Boolean of the input, which `lowers_eval`
gives (`lowSound_of_eval`). Constraints whose value is a proposition (quantified ones) are the
quantifier stage. The other constraints that aren't Booleans, such as the quantifier
`∀ y. y ∈ s ⟹ p y` that a variable `s` of a set of refined elements gives (`refinedVars`), are
left out (`lowerInputs`): the query has the typing of the variable instead, and a conjunct with
fewer assumptions still holds.

Quantifiers, as the certificates show them: a call of a function whose body is a quantifier,
which holds, is lowered to `(passume (forall ps' b') true)`, whose value is `true` where the
quantifier holds; a quantifier that fails is lowered to its body at skolems. `lowerProp` does the
first, for the operands of the constraint (`lowerHolds`): a quantifier, or a call of a function
whose body is one, inlined at its arguments and at the instance of its type arguments (`inlT`).
What it takes of the lowering is `TruthSound`: `lowers_truth` for the quantifier, and
`inline_truth` for the call, whose value is its body as a proposition, which holds as the body
does in the environment of the arguments. The names of the
bound variables of the query are fresh for each copy of the body (`x!6` for `x!9` of the
function), and the certificate gives them in its `names` records, so `lower` takes them as data
from the certificate, as it takes the codes of lambdas (`lc`): any choice is sound, since
`Lowers` relates a binder to any name (`forallCtx`). Only the direction that a solution needs is
proved: the quantifier of the query holds where the one of the input does.

Inox splits a quantifier that holds, `∀ ps. c1 ∧ … ∧ cn`, at the conjuncts of its body (the
`Forall` case of `TemplateGenerator`): the query has `(and (passume (forall ps' g1') true) …)`,
where `gi` is the conjunct `ci` guarded by the conjuncts before it that may fail,
`(=> (and cj …) ci)`, since `ci` is only evaluated where they hold. Which conjuncts may fail is the
simplifier's decision, so `splitRf` (`Lowered/Split`) reads the guards off the query: the
operand of the query at the quantifier is a conjunction (`Link.operand`), and for each conjunct it
tries whether the one before it guards those after it, keeping the guards whose lowering is the
query's. Each guarded conjunct is lowered as a quantifier like any other (`lowerQuant`), and
`assumeQ` leaves the conjunction of their assumptions as it is. Any guards are sound: where the
quantifier holds, each conjunct is `true` at each instance, and so is each guarded conjunct
(`forall_guarded_true`, `splitRf_sound` in `Lowered/SplitSound`).

Inox keeps, in the quantifier of a conjunct, only the parameters that the guarded conjunct reads
and those whose types may be empty. Where the query's quantifier has fewer parameters than the
input's, `lowerConj` leaves out those that the conjunct doesn't read and whose types have values
(`unread`), as the simplifier's step `drop-variables` does (`DropPart.dropNames`, whose
`dropNames_sound` gives the quantifier without them where the one with them holds). Where it keeps
none, Inox states the guarded conjunct without a quantifier, and the query has its lowering as a
Boolean: `lowerConj` lowers a conjunct of Boolean shape (`Simplified.boolShaped`), or one that the
link's `bl` accepts as a call of a Boolean function, with `lower`, and `LowSound` gives its value, `true`, from the instance of the quantifier without parameters
(`forall_nil_true`).

A call of a function whose body is such a quantifier is split the same way (`splitCall`, which
the link gives the lowering as `rc`): each guarded conjunct, without the parameters it leaves out,
is lowered over integers and Booleans at the instance and in the environment of the call
(`callConj`). What it takes is `TruthSound`'s clause for calls, which holds of any proposition that
the body implies in every environment (`inline_truth_imp`), as the guarded conjuncts are
(`splitCall_sound`).

Where the function has no type parameters, the link lowers the call as it lowers a quantifier
(`callRc`): over datatypes (`lowerForallD`), over refinements, or split with `splitRf`, parameterless
conjuncts included, all at the inline context `inlineCtx Γ ps es`. `inline_env` gives, where the
call holds, the environment of the call, where its body holds and whose lowering context is
`EnvOk`; the link derives there the soundness that these lowerings take (`TruthSound`,
`DataTruthSound`, `RefTruthSound`, `LowSound`), as it does at the top (`callRc_sound`'s `hIn`).
Functions with type parameters stay with `splitCall`, since `DataTruthSound` and the soundness of
the refinements are proved where no type parameter is in scope.

A quantifier that fails, `PropNot (Forall qs b)` or `PropNot` of a call of a function whose body
is one, is lowered to `(not (=> true b'))` with `b'` the body lowered at the witnesses of its
parameters (`lowerFails`, with `wctx` naming the query's variables). What it takes is
`FalseSound`: where the quantifier fails, `b'` evaluates to `false`, which `witness_spec` gives
at the certificate's counterexample (`fails_lowered`, `fails_call_lowered` in Joined/Fails). The
parameters of a generic function's body are instantiated first (`instParams`, `instQ`), and
those whose names the certificate doesn't give are matched to its skolems by base name, in
order (`negWits`), since the simplifier renames them (`x!11` of the function for `x!8`).

The reader makes a call of a function whose body is a quantifier a proposition wherever it
occurs (`propify` for every input, with `isProp` knowing the functions that are propositions), so
`(and (isCommutative f) …)` is a `PropAnd` and the input's quantified constraints have a truth.

`lowerCheck` is the link check (`linkCheckWith`) where every expression of the query is the
conjunct `lowerC` gives (`lowerOk`) and nothing else of `qArms`, and `lower_solution` is the input
half under it (`linkCheckWith_mono`, `input_link_model`). What remains of `linkCheckWith` names
the functions and the variables of the query, and goes away with the types and the intended
model of function values. Eventually `lowerCheck` checks
`r.query = R.final.flatMap lowerC` in the order of the templates. The function bodies are checked
the same way: each equation of the query is the lowering of the function of the input that the
witness names, at its instance.

## What goes away

- In `linkCheckAt`: the `any` over input constraints, `holdsCheck`, `letsCheck`, `plowP`, `litOk`,
  `witDefOk` and the retries with `withRefs`. They are replaced by one equality.
- In `Link`: every field but the names read from the witness, once the cases above are covered.
- The final theorems that exist for one input shape (`lamNe`, `lamApp`, `SetRefs`, the `LamInput`
  family) become instances of the one theorem, or stay as theorems about inputs that need no
  certificate.
- The `Lowers` constructors that are simplifier rewrites, once the steps are recorded.

Nothing here adds trust. `LowerTrusted` stays as it is until the new check covers what it is used
for, and is then removed.

## Order of work

Each stage is one fork PR, and each states the theorem it proves; none is measured by corpus
counts.

1. **First-order core.** `Lowered/Lower.lean` (the function) and `Lowered/LowerSound.lean`
   (`lower_lowers`, `lower_eval`) for variables, lets, literals, arithmetic and comparisons on
   integers, Booleans, connectives, `IfExpr`, `Assume`, `Error`, calls, constructors, testers and
   selectors, under a `TyCtx`. Plus `lowerC` and `lowerCheck` for queries in that fragment, and
   `lower_solution` for inputs without function values or quantifiers.
2. **Types and values.** `lowerTy`, `lowerV`, `typed_lower` for refinements and invariants; the
   typing markers.
3. **Function values.** Codes, the dispatcher graph of the intended model, lambdas, applications,
   uninterpreted functions and their interpretations.
4. **Quantifiers and skolems.** Positive quantifiers, counterexamples, and `lowerSol` with
   witnesses.
5. **The other theories.** Bit-vectors, chars and unit, reals, strings, sets, bags, maps, floating
   point: each a case of `lower` and of `lower_lowers`, reusing its `Lowers` constructor.
6. **Retire** the old link check, the `Link` fields and the rewrite constructors, with the
   end-to-end statement thread, which composes `lower_solution` with the typed script theorem.

## Wave 2 additions

- **Intended dispatchers & lambda codes bridge (`Lowered/IntendedBridge.lean`).** Adds computable
  decidable checks (`dataKindsCheck`, `kindsInCheck`, `kbCheck`/`kbsCheck`, `funTysCheck`,
  `ctorsInjCheck`, `appsCheck`, `dispCheck`, and domain-typing `dataArgsCheck`/`dispPlainCheck`,
  plus `lamsCCheck`) with soundness proofs discharging `AppTyped`, `AppCongr`, and `hApp_classes`
  (`dispCheck_hApp_classes`, `dispPlainCheck_hApp`) and lambda-class congruence (`lamCongr_lamCE`,
  `lamClass_lamCE`, `lamG_lamCE`), combined into `intendedGraph` to prove `lower_eval_intended_dom`
  and `lower_eval_intended`.
- **Non-empty `FiniteMap` & `Lowers` audit (`Lowered/Relation.lean`, `CheckSound.lean`, `Lower.lean`, `LowersEval.lean`, `LowerSound.lean`).**
  Adds `Lowers.finiteMapCons` (and its `lowersCheck`/`lowers_sound` case), left-to-right
  `lowerMapPairs` wrapping `.MapUpdated` around the empty-map constant call (preserving later-pair
  precedence in `eval_map_entries`), and evaluation soundness in `lowers_both` via
  `feval_map_entriesA_append`. All other non-rewrite, non-proposition `Lowers` constructors were
  audited and confirmed handled by `lower`/`lower_lowers`.
- **Nested `PropAnd` & `Assume`/`PropAssume` in `Conjuncts.lean` / `ConjunctsSound.lean`.**
  Extends `lowerHolds`/`lowerProp` to flatten nested `.PropAnd` into `.And` (`flatPropAnd`,
  `lowerPropPos`/`lowerPropPosList`, `lowerPropHoldsList`) and lower `.Assume g p` / `.PropAssume g p`
  into `.Assume g' p'` while keeping existing `lowerC`/`lowerC_eval` signatures compatible with
  `Joined/Foralls.lean` and `Joined/Applications.lean`, and adds `PropIn`/`lowerHoldsEx`/`lowerPropEx`/`lowerCEx`
  for negated quantifiers under nested `PropAnd`/`Assume`/`PropAssume`. `primKs`/`PrimPs` remain
  restricted to `IntegerType`/`BooleanType` because `Joined/Fails.lean` depends on that restriction.

## Stage 6: Intended-model link bridge (`Joined/IntendedLink.lean`)

Connects `Lowered/IntendedBridge.lean`, `Lowered/Conjuncts.lean`, `Rules/FRespectsGraph.lean`, and
`Rules/AppInj.lean` without modifying legacy `Joined/Applications.lean`:

- **Computable bridge checkers.** Defines purely computable `Bool` checkers `intendedDispCheck` /
  `intendedDispPlainCheck` (via `dispCheck` / `dispPlainCheck`), `intendedLamsCCheck` (via
  `lamsCCheck`), `negInCheck` / `propInCheck` / `propInHeadCheck` / `lowerExOk` / `lowerExLit` (for
  `lowerC` and `lowerCEx` over query arms, plus `litOk`), `noDataApp` / `dispFreeRetOk`, and the
  combined `intendedLinkCheckWith` / `intendedLinkCheck` / `intendedLinkCheckDom` checkers (with
  interpretation-independence lemmas `intendedLinkCheck*_interps`).
- **Intended graph, `FRespects`, and `AppInj`.** Builds `linkIntendedGraph O R L` by extending
  `intendedBaseG R L` with `Inox.Lowered.intendedGraph` over `R.program`, `.Env [] []`,
  `intendedTg R L`, and `L.sig R`, and discharges `GraphRespects` (`graphRespects_intendedGraph` via
  `graphRespects_disp_lam`), `ExtRespects` (automatically via `.NoFunctionEquality` on
  `linkProgram R r L0`), `FRespects` (`fRespects_intendedGraph`, `fRespects_intendedGraph_link`,
  `fRespects_intendedGraph_sq`), and `AppInj` (`appInj_intendedGraph*` via `appInj_classes`).
- **Link models & top-level closure.** Proves `intended_link_model_base` (plus
  `intended_link_model_base_dom`, `_sq`, `_empty`) producing `IntendedLinkModelBase` / query
  `SolutionQ` under `G := linkIntendedGraph O R L` with `FRespects` and `AppInj` discharged,
  `intended_link_model` / `intended_link_model_dom`, and the top-level
  `no_input_solution_intended_link` (plus `_dom`, `_empty`, and closed `Oracle.intended.extVariant`
  specialization `no_input_solution_intended_link_intended`).

## Open questions

1. Function checked by equality and proved through `Lowers` (proposed), or a function with its own
   evaluation proof and `Lowers` retired.
2. The source of truth for what Inox makes of a constraint: modelling the template generator,
   printer, `Lowering.lean` and Logos's reader as one function on expressions (proposed), or
   reading the printed expression source with the input reader and proving `Lowering.lean` sound
   on it, so that the input half is a renaming and the source lowering is its own theorem.
   The second is closer to the certificate, but needs a semantics of `Sexp` sources on both sides.
