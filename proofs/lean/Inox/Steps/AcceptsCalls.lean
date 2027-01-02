/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Accepts
public import Inox.Closures
public import Inox.Joined.UnfoldStep
import all Inox.Semantics

@[expose] public section

/-!
# The checks of the steps of calls accept what Inox's simplifier makes

The rows A2–A6 and F1–F4 of `/mnt/project-files/simplification-steps/inventory.md`, as
`Steps/Accepts.lean` does the others: for each step that Inox's simplifier records on an
application or a call, the check of its rule accepts it, for terms of every type, or the
statement names what the check needs that the simplifier doesn't give.

The checks of these steps are of three places:

- those of `rootCheck` (`Simplified.ruleCheck` and the table of `Steps/Table.lean`), which both
  ways of following steps take (`Closures.stepV` and `Joined.StepCtx.stepRoot`);
- those that `Closures.ruleV0` takes besides (`rootCheckV`): the calls to literals (`callCheck`,
  `vfCheck`, `memberCheck`), the applications of lambdas of several parameters (`betaLetsCheck`),
  the lambdas of the path (`gExpand`) and the lets that rename variables (`letSimCheck`),
  the last where the equalities of the sorts give Booleans (`eqvsBool`).
  `Closures.stepV` takes them through `rewriteX`, outside of bodies of quantifiers that are not propositions (`sp = false`) or
  where the step keeps what gets stuck;
- the unfolding of calls of functions without type parameters (`Joined.unfoldCheck`), which
  `Joined.StepCtx.stepRoot` takes.

## Gaps

- A3 with several parameters needs distinct parameters and no earlier parameter free in a later
  argument (`betaLetsCheck`, via `betaApart`); an argument may name itself or a later parameter
  (`beta_lets_apart`). One parameter has no condition (`beta_one`).
- A4 with one parameter is accepted where the body has no binder (`subst`, `unlet`): a variable
  argument (`logic_app_var`), or another argument that the step binds to a fresh variable
  (`logic_app_fresh`) or drops (`logic_app_drop`). Several parameters with arguments that
  aren't variables are accepted by `LetsSame.letsSame` (`logic_app_lets`) where the body has no
  binder; bodies with lets, lambdas, equalities, Boolean connectives, testers, datatype/tuple
  constructions or selections are accepted by `letSimCheck` (`simC`), outside of bodies of
  quantifiers that are not propositions and where functions aren't compared (`fe = false`).
  Quantifiers inside `simC` and type-parameterized ADT constructions across differing type
  environments remain outside `simC`.
- A2 and A6: the lambdas of the path are expanded through the facts of `rootCheck`
  (`Accepts.expand_accepts`), or through `gExpand`, whose lambdas are closed and of one parameter
  of a primitive type (`Closures.closedLam`).
- F1: only calls without type arguments, by `Joined.unfoldCheck` (`unfold_call`, and its
  converse in `Joined.StepCtx.stepRootV`), where no parameter is free in the arguments after its
  own; `Joined.CallSteps` and `Joined.LetSteps` unfold the same calls. A call of a generic function
  has the body at the instance of its type parameters, which needs that the evaluation of a body
  where its type parameters are bound is that of its instance (`TypeSubst.esubst`); `InstSubst` has
  it only for closures (`ev_inst_clo`). `Closures.ruleV0` takes no `unfold` but of calls to literals.
- F2: a constant without type parameters unfolds by `Joined.unfoldCheck` (`unfold_const`), or
  by `callCheck` where its body is ground (`unfold_const_ground`).
- F3: the values that are literals of integers, Booleans, strings, bit-vectors, characters and
  the unit (`evaluate_lit`), of floating-point numbers (`evaluate_fp`) and of reals in lowest terms
  (`evaluate_real`), of terms that `geval` evaluates; constructions of sorts without invariants and
  lambdas of one primitive parameter through `vfCheck`. The typed steps also evaluate terms
  without free variables that call the functions of the program, to literals of integers,
  Booleans, strings, bit-vectors, reals in lowest terms and canonical floating-point numbers, and
  equalities of datatypes and tuples to Booleans (`LamBodies.closedCheck`, `ClosedEval.ceval`, 300
  deep), and calls whose results are lambdas through the steps of `Joined.CallSteps`. Left: sets,
  bags and maps of several elements, characters and datatypes as results of `closedCheck`, and
  lambdas of several parameters or that return lambdas as values.
- F4: `rename` of lambdas of one parameter of the integers or the Booleans (`rename_lambda`).
-/

namespace Inox.Steps.AcceptsCalls

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Accepts Inox.Closures

/-! ## The checks of `Closures.ruleV0` -/

/-- The checks that `Closures.ruleV0` takes for a step of the rule `rule` that rewrites `t` into
`t'`, where the facts `Fs` hold and the variables of `G` are their lambdas, outside of a body of a
quantifier that is not a proposition. -/
def rootCheckV (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (rule : String) (Fs : List Fact) (G : List (Id × Expr)) (t t' : Expr) : Bool :=
  ruleCheck cs ss rule Fs t t' || Inox.Steps.stepCheck rule Fs t t' ||
      ((rule == "evaluate" || rule == "unfold" || rule == "rename") &&
        (callCheck cs ss fns t t' ||
        vfCheck cs ss [] 100 t t' || memberCheck cs ss Fs t t')) ||
      (rule == "beta" && (betaCheck t t' || betaVarCheck t t' ||
        betaLetsCheck t t')) ||
      (rule == "logic" && (letLitCheck t t' || testerCheck t t' ||
        Inox.Steps.Exact.tester cs Fs t t')) ||
      (rule == "expand" && gExpand G t t') ||
      (!false && !fe && Inox.BoolEqvs.eqvsBool fns ss && (rule == "evaluate" && callSimCheck fns t t' ||
        rule == "logic" && letSimCheck t t'))

/-- `Closures.ruleV0` takes the steps that `rootCheckV` accepts, outside of bodies of quantifiers
that are not propositions. -/
theorem ruleV0_of {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef} {fe : Bool}
    {s : Step} {Fs : List Fact} {B : List Id} {G : List (Id × Expr)} {t : Expr}
    (h : rootCheckV cs ss fns fe s.rule Fs G t s.result = true) :
    ruleV0 cs ss fns fe s false Fs B G t = some s.result := by
  unfold rootCheckV at h
  unfold ruleV0
  split
  · simp
  · next hn => exact absurd h hn

theorem rootCheckV_of_rootCheck {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {rule : String} {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : rootCheck cs ss rule Fs t t' = true) : rootCheckV cs ss fns fe rule Fs G t t' = true := by
  unfold rootCheck at h
  simp only [rootCheckV, h, Bool.true_or]

theorem rootCheckV_beta {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : betaLetsCheck t t' = true) : rootCheckV cs ss fns fe "beta" Fs G t t' = true := by
  simp [rootCheckV, h]

theorem rootCheckV_call {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {rule : String} (hr : rule = "evaluate" ∨ rule = "unfold" ∨ rule = "rename")
    {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : callCheck cs ss fns t t' = true ∨ vfCheck cs ss [] 100 t t' = true) :
    rootCheckV cs ss fns fe rule Fs G t t' = true := by
  have hr' : (rule == "evaluate" || rule == "unfold" || rule == "rename") = true := by
    rcases hr with rfl | rfl | rfl <;> rfl
  rcases h with h | h <;> simp [rootCheckV, hr', h]

theorem rootCheckV_expand {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {fe : Bool} {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (h : gExpand G t t' = true) : rootCheckV cs ss fns fe "expand" Fs G t t' = true := by
  simp [rootCheckV, h]

theorem rootCheckV_letSim {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true) (h : letSimCheck t t' = true) : rootCheckV cs ss fns false "logic" Fs G t t' = true := by
  simp [rootCheckV, h, hss]

/-! ## A2, A6: `expand` of the lambda of a variable

`SimplifierWithPC.simplifyBindings` and `SymbolOps.inlineLambdas` expand the caller, a variable,
into the lambda that the path binds it to: `Accepts.expand_accepts` takes it through the facts of
the bindings, of any lambda. Through `G`, which keeps the closed lambdas of one parameter of a
primitive type that lets bind (`Closures.letG`), `gExpand` takes it. -/

/-- A2, A6: a variable that `G` binds to its lambda becomes it. -/
theorem expand_lambda (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) {G : List (Id × Expr)} {x : Id} {l : Expr} (hG : G.lookup x = some l) :
    rootCheckV cs ss fns fe "expand" Fs G (.Variable x) l = true := by
  apply rootCheckV_expand
  simp [gExpand, hG, exprEq_self]

/-! ## A3, A6: `beta`

`SymbolOps.applied` makes of the application of `λ ps. b` to `es` the lets of the parameters to
the arguments, in order, around the body. -/

/-- `SymbolOps.applied`: the lets of the parameters `ps` to the arguments `es` around `b`. -/
def applied : List Param → List Expr → Expr → Expr
  | .Param x _ :: ps, a :: as, b => .Let x a (applied ps as b)
  | _, _, b => b

theorem betaLets_applied : ∀ (ps : List Param) (as : List Expr) (b : Expr),
    ps.length = as.length → betaLets ps as b = some (applied ps as b)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | .Param x T :: ps, a :: as, b, h => by
    simp only [betaLets, applied, betaLets_applied ps as b (by simpa using h), Option.map_some]

/-- A3: the application of a lambda of one parameter is the let of the parameter, whatever the
argument, the body and their types. -/
theorem beta_one (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (x : Id) (T : Ty)
    (a b : Expr) :
    rootCheck cs ss "beta" Fs (.Application (.Lambda [.Param x T] b) [a]) (.Let x a b) = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Beta.betaLet, fun hO hA h => Beta.betaLet_refines hO hA h⟩)
    (by simp [table, List.lookup])
    (by simp [Beta.betaLet, exprEq_self]))

theorem betaApart_of_all (seen : List Id) : ∀ (ps : List Param) (as : List Expr),
    ps.length = as.length →
    (∀ a ∈ as, ∀ x ∈ seen ++ param_ids ps, occurs_free x a = false) →
    betaApart seen ps as = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | .Param x _ :: ps, a :: as, hl, hf => by
    simp only [betaApart, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨fun z hz => hf a List.mem_cons_self z (List.mem_append_left _ hz),
      betaApart_of_all (x :: seen) ps as (by simpa using hl) fun a' ha' z hz => ?_⟩
    refine hf a' (List.mem_cons_of_mem _ ha') z ?_
    simp only [param_ids, List.mem_append, List.mem_cons] at hz ⊢
    tauto

/-- A3: the application of a lambda of distinct parameters, where no earlier parameter is free in
a later argument (so an argument may name itself or a later parameter), is the lets of its
parameters, of any types and any number. -/
theorem betaLetsCheck_applied_apart {ps : List Param} {as : List Expr} (b : Expr)
    (hl : ps.length = as.length) (hd : (param_ids ps).Nodup)
    (hf : betaApart [] ps as = true) :
    betaLetsCheck (.Application (.Lambda ps b) as) (applied ps as b) = true := by
  simp only [betaLetsCheck, Bool.and_eq_true, decide_eq_true_eq,
    betaLets_applied ps as b hl, Option.any_some]
  exact ⟨⟨hd, hf⟩, exprEq_self _⟩

/-- A3, A6: the same, as `Closures.ruleV0` takes it. -/
theorem beta_lets_apart (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (G : List (Id × Expr)) {ps : List Param} {as : List Expr} (b : Expr)
    (hl : ps.length = as.length) (hd : (param_ids ps).Nodup)
    (hf : betaApart [] ps as = true) :
    rootCheckV cs ss fns fe "beta" Fs G (.Application (.Lambda ps b) as) (applied ps as b) = true :=
  rootCheckV_beta (betaLetsCheck_applied_apart b hl hd hf)

/-- A3: the application of a lambda of distinct parameters, none free in the arguments, is the
lets of its parameters, of any types and any number. -/
theorem betaLetsCheck_applied {ps : List Param} {as : List Expr} (b : Expr)
    (hl : ps.length = as.length) (hd : (param_ids ps).Nodup)
    (hf : ∀ a ∈ as, ∀ x ∈ param_ids ps, occurs_free x a = false) :
    betaLetsCheck (.Application (.Lambda ps b) as) (applied ps as b) = true :=
  betaLetsCheck_applied_apart b hl hd (betaApart_of_all [] ps as hl (by simpa using hf))

/-- A3, A6: the same, as `Closures.ruleV0` takes it. -/
theorem beta_lets (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (G : List (Id × Expr)) {ps : List Param} {as : List Expr} (b : Expr)
    (hl : ps.length = as.length) (hd : (param_ids ps).Nodup)
    (hf : ∀ a ∈ as, ∀ x ∈ param_ids ps, occurs_free x a = false) :
    rootCheckV cs ss fns fe "beta" Fs G (.Application (.Lambda ps b) as) (applied ps as b) = true :=
  rootCheckV_beta (betaLetsCheck_applied b hl hd hf)

/-! ## A5: `logic` of other applications

When the caller is not a lambda, the step rebuilds the application of the simplified caller to
the simplified arguments (`SymbolOps.application`), under the assumption of the caller if there
is one (`Constructors.assume`): the term that the recorder has, or, under an assumption of
`true`, its body. -/

/-- A step that rebuilds its term, other than a let, is a step of `logic`. -/
theorem logic_same (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {t : Expr}
    (ht : ∀ x a b, t ≠ .Let x a b) : rootCheck cs ss "logic" Fs t t = true := by
  apply rootCheck_of_ruleCheck
  have hu : unlet 100 t = t := by
    unfold unlet
    split
    · next x a b => exact absurd rfl (ht x a b)
    · rfl
  simp [ruleCheck, hu, exprEq_self]

/-- A5: the application of a caller that is not a lambda, of any type. -/
theorem logic_app (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (f : Expr)
    (es : List Expr) :
    rootCheck cs ss "logic" Fs (.Application f es) (.Application f es) = true :=
  logic_same cs ss Fs (by intro _ _ _ h; cases h)

/-- A5: the same under the assumption of the caller. -/
theorem logic_app_assume (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    (p f : Expr) (es : List Expr) :
    rootCheck cs ss "logic" Fs (.Assume p (.Application f es)) (.Assume p (.Application f es)) =
      true :=
  logic_same cs ss Fs (by intro _ _ _ h; cases h)

/-- A5: under an assumption of `true`, the application. -/
theorem logic_app_true (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) (f : Expr)
    (es : List Expr) :
    rootCheck cs ss "logic" Fs (.Assume (.BooleanLiteral true) (.Application f es))
      (.Application f es) = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Logic.trueAssume, fun _ _ h => Logic.trueAssume_refines h⟩)
    (by simp [table])
    (by simp [Logic.trueAssume, exprEq_self]))

/-! ## A4: `logic` of the lets of a beta step

`SymbolOps.application` substitutes the arguments that are variables for their parameters, and
binds the others to fresh variables, with the `let` constructor, which drops the let of a pure
argument whose variable the body doesn't use. With one parameter, and a body without binders,
which `subst` takes, the check of `logic` takes each. -/

/-- `subst` makes no let. -/
theorem substW_not_let {x : Id} {w : Expr} (hw : ∀ z a c, w ≠ .Let z a c) :
    ∀ (n : Nat) (e e' : Expr), substW false x w n e = some e' → ∀ z a c, e' ≠ .Let z a c := by
  intro n e e' h z a c he
  subst he
  cases n with
  | zero => simp [substW] at h
  | succ n =>
    unfold substW at h
    split at h
    all_goals first
      | (simp only [Option.some.injEq] at h; split at h
         · exact hw z a c h
         · cases h)
      | (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h)
      | (split at h <;> cases h)
      | cases h

/-- `unlet` of a let whose body `subst` takes. -/
theorem unlet_subst {x : Id} {w b b' : Expr} (hw : ∀ z a c, w ≠ .Let z a c)
    (hb : subst x w 1000 b = some b') : unlet 100 (.Let x w b) = b' := by
  have hn := substW_not_let hw 1000 b b' hb
  rw [unlet, hb]
  dsimp only
  unfold unlet
  split
  · next z a c => exact absurd rfl (hn z a c)
  · rfl

/-- A4: the let of the parameter to a variable is the body where the parameter is the variable,
for a body without binders. -/
theorem logic_app_var (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x y : Id}
    {b b' : Expr} (hb : subst x (.Variable y) 1000 b = some b') :
    rootCheck cs ss "logic" Fs (.Let x (.Variable y) b) b' = true := by
  apply rootCheck_of_ruleCheck
  simp only [ruleCheck, unlet_subst (by intro _ _ _ h; cases h) hb, exprEq_self, Bool.true_or]

/-- A4: the lets of several parameters to variables are the body where the parameters are the
variables, for a body without binders, where `unletIn` substitutes them from the inside out: where
no argument is a parameter, as `SymbolOps.application` substitutes them all at once. -/
theorem logic_app_vars (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact)
    {x : Id} {T : Ty} {ps : List Param} {a : Expr} {as : List Expr} {b b' : Expr}
    (hb : Lets.unletIn 100 (applied (.Param x T :: ps) (a :: as) b) = some b') :
    rootCheck cs ss "logic" Fs (applied (.Param x T :: ps) (a :: as) b) b' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Lets.unletAll, fun _ _ h => Lets.unletAll_refines h⟩)
    (by simp [table])
    (by simp [Lets.unletAll, applied, hb, exprEq_self] at hb ⊢))

/-- A4: the let of the parameter to a pure argument that the body doesn't use is the body, for a
body without binders. -/
theorem logic_app_drop (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x : Id}
    {a b : Expr} (ha : ∀ z u c, a ≠ .Let z u c) (hb : subst x a 1000 b = some b) :
    rootCheck cs ss "logic" Fs (.Let x a b) b = true := by
  apply rootCheck_of_ruleCheck
  simp only [ruleCheck, unlet_subst ha hb, exprEq_self, Bool.true_or]

/-- A4: the let of the parameter to an argument becomes the let of a fresh variable to it, where
the body is the same once both variables are the argument. -/
theorem logic_app_fresh (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {x f : Id}
    {a b b' c : Expr} (hb : subst x a 1000 b = some c) (hb' : subst f a 1000 b' = some c) :
    rootCheck cs ss "logic" Fs (.Let x a b) (.Let f a b') = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨Logic.letSubst, fun _ _ h => Logic.letSubst_refines h⟩)
    (by simp [table])
    (by simp [Logic.letSubst, hb, hb', exprEq_self]))

/-- A4: the lets of several parameters, to any arguments, become the body where the parameters of
variables are those variables and the others are fresh variables bound to their arguments, some of
which `let` drops: both stacks of lets have the same substituted bodies (`Lets.unletIn`, bodies
without binders), no argument mentions a parameter and no argument a fresh variable
(`LetsSame.letsSame`). -/
theorem logic_app_lets (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {t t' : Expr}
    (h : LetsSame.letsSame Fs t t' = true) : rootCheck cs ss "logic" Fs t t' = true :=
  rootCheck_of_stepCheck (stepCheck_of
    (c := ⟨LetsSame.letsSame, fun _ hA h => LetsSame.letsSame_refines hA h⟩)
    (by simp [table]) h)

/-! ## F1, F2: `unfold`

`FormulaSimplifier` unfolds the calls of the functions that `inlines` (with quantifiers, not
recursive), and `recordEvaluation` the constants that the evaluation of a ground term reaches,
into the lets of the parameters to the arguments around the body of the instance
(`SymbolOps.unfolded`). -/

/-- F1: a call of a function without type parameters is its body under the lets of its
parameters, where the body has no other free variables and no parameter is free in the arguments
after its own: `Joined.StepCtx.stepRoot` takes it. -/
theorem unfold_call {fns : List FunDef} {f f' : Id} {ids : List Id} {Ts : List Ty} {U : Ty}
    {body : Expr} {args : List Expr}
    (hf : lookup_fun fns f = .Ok (.FunDef f' [] ids Ts U body))
    (ha : Inox.Joined.argsApart ids args = true)
    (hb : ∀ x ∈ Inox.Joined.fvE body, x ∈ ids) :
    Inox.Joined.unfoldCheck fns (.FunctionInvocation f [] args)
      (Inox.Joined.letArgs ids args body) = true := by
  simp only [Inox.Joined.unfoldCheck, hf, ha, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem]
  exact ⟨fun x hx => by simpa using hb x hx, exprEq_self _⟩

/-- F2: a constant without type parameters, whose body is closed, is its body. -/
theorem unfold_const {fns : List FunDef} {f f' : Id} {Ts : List Ty} {U : Ty} {body : Expr}
    (hf : lookup_fun fns f = .Ok (.FunDef f' [] [] Ts U body))
    (hb : Inox.Joined.fvE body = []) :
    Inox.Joined.unfoldCheck fns (.FunctionInvocation f [] []) body = true :=
  unfold_call (ids := []) (args := []) hf rfl (by simp [hb])

/-! ## F3: `evaluate` -/

/-- The literal of a value of an integer, a Boolean, a string, a bit-vector, a character or the
unit. -/
def litOf : Value → Option Expr
  | .IntV i => some (.IntegerLiteral i)
  | .BoolV b => some (.BooleanLiteral b)
  | .StringV s => some (.StringLiteral s)
  | .BVV s w x => some (.BVLiteral s w x)
  | .CharV c => some (.CharLiteral c)
  | .UnitV => some .UnitLiteral
  | _ => none

theorem geval_litOf {v : Value} {e : Expr} (h : litOf v = some e) : geval 100 e = some v := by
  unfold litOf at h
  split at h <;> cases h <;> rfl

theorem litEq_litOf {v : Value} {e : Expr} (h : litOf v = some e) : litEq v v = true := by
  unfold litOf at h
  split at h <;> cases h <;> simp [litEq]

/-- F3: a term that `geval` evaluates is its value, a literal of an integer, a Boolean, a string,
a bit-vector, a character or the unit. -/
theorem evaluate_lit (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {t e : Expr}
    {v : Value} (ht : geval 100 t = some v) (he : litOf v = some e) :
    rootCheck cs ss "evaluate" Fs t e = true := by
  apply rootCheck_of_ruleCheck
  simp [ruleCheck, evaluateCheck, ht, geval_litOf he, litEq_litOf he]

/-- F3: a term that `geval` evaluates to a floating-point number is its literal, which Inox's
evaluator gives canonical. -/
theorem evaluate_fp (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {t : Expr}
    {e s x : Int} (ht : geval 100 t = some (.FPV e s x)) (hc : fp_canonical e s x = x) :
    rootCheck cs ss "evaluate" Fs t (.FPLiteral e s x) = true := by
  apply rootCheck_of_ruleCheck
  have hg : geval 100 (.FPLiteral e s x) = some (.FPV e s x) := by
    simp only [geval, hc]
  simp [ruleCheck, evaluateCheck, ht, hg, litEq]

/-- F3: a term that `geval` evaluates to a real number is a fraction of that value, which Inox's
evaluator gives in lowest terms with a positive denominator, as `real` does. -/
theorem evaluate_real (cs : List Constructor) (ss : List ADTSort) (Fs : List Fact) {t : Expr}
    {p d : Int} {v : Value} (ht : geval 100 t = some v) (hr : real p d = .Ok v) :
    rootCheck cs ss "evaluate" Fs t (.FractionLiteral p d) = true := by
  apply rootCheck_of_ruleCheck
  have hg : geval 100 (.FractionLiteral p d) = some v := by
    simp only [geval, hr, okOf]
  have hv : ∃ a b, v = .RealV a b := by
    unfold real at hr
    split at hr
    · cases hr
    · cases hr; exact ⟨_, _, rfl⟩
  obtain ⟨a, b, rfl⟩ := hv
  simp [ruleCheck, evaluateCheck, ht, hg, litEq]

/-- F2: a constant without type parameters whose body `vfCheck` evaluates to the value. -/
theorem unfold_const_ground (cs : List Constructor) (ss : List ADTSort) {fns : List FunDef}
    {f f' : Id} {Ts : List Ty} {U : Ty} {body t' : Expr}
    (hf : lookup_fun fns f = .Ok (.FunDef f' [] [] Ts U body))
    (hv : vfCheck cs ss [] 100 body t' = true) :
    callCheck cs ss fns (.FunctionInvocation f [] []) t' = true := by
  simp [callCheck, hf, hv]

/-! ## F4: `rename` -/

/-- F4: a lambda of one parameter of the integers or the Booleans whose value names its parameter
otherwise: the body where the parameter is the other one. -/
theorem rename_lambda (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe : Bool)
    (Fs : List Fact) (G : List (Id × Expr)) {x y : Id} {T : Ty} {b b' : Expr}
    (hT : primParam T = true) (hb : msubst [(x, .Variable y)] 100 b = some b') :
    rootCheckV cs ss fns fe "rename" Fs G (.Lambda [.Param x T] b) (.Lambda [.Param y T] b') =
      true := by
  apply rootCheckV_call (Or.inr (Or.inr rfl))
  right
  simp [vfCheck, hT, hb, exprEq_self, Lowered.tyEq, Inox.tyBeq_refl]

/-! ## A4: `logic` via `letSimCheck` and widened `simC`

The widened `simC` handles equalities, Boolean connectives (`Not`, `And`, `Or`, `Implies`),
constructor tests, ADT constructions and selections, and tuple constructions and selections. -/

theorem letSimCheck_of_simC {t t' : Expr} {m : Nat}
    (h : simC true 100 ((Inox.Joined.fvE t).map fun y => (y, .Variable y, 0)) t t' = some m) :
    letSimCheck t t' = true := by
  simp [letSimCheck, letSim, h]

theorem rootCheckV_letSim_of_simC {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {t t' : Expr} {m : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (h : simC true 100 ((Inox.Joined.fvE t).map fun y => (y, .Variable y, 0)) t t' = some m) :
    rootCheckV cs ss fns false "logic" Fs G t t' = true :=
  rootCheckV_letSim hss (letSimCheck_of_simC h)

theorem simC_equals {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {a b a' b' : Expr}
    {ma mb : Nat} (ha : simC st n σ a a' = some ma) (hb : simC st n σ b b' = some mb) :
    ∃ m, simC st (n + 1) σ (.Equals a b) (.Equals a' b') = some m := by
  unfold simC
  cases leafEq σ (.Equals a b) (.Equals a' b') || litLeaf σ (.Equals a b) (.Equals a' b')
  · exact ⟨0, by simp [ha, hb, numMode]⟩
  · exact ⟨0, rfl⟩

theorem simC_not {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {a a' : Expr} {ma : Nat}
    (ha : simC st n σ a a' = some ma) :
    ∃ m, simC st (n + 1) σ (.Not a) (.Not a') = some m := by
  unfold simC
  cases leafEq σ (.Not a) (.Not a') || litLeaf σ (.Not a) (.Not a')
  · exact ⟨0, by simp [ha]⟩
  · exact ⟨0, rfl⟩

theorem simC_implies {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {a b a' b' : Expr}
    {ma mb : Nat} (ha : simC st n σ a a' = some ma) (hb : simC st n σ b b' = some mb) :
    ∃ m, simC st (n + 1) σ (.Implies a b) (.Implies a' b') = some m := by
  unfold simC
  cases leafEq σ (.Implies a b) (.Implies a' b') || litLeaf σ (.Implies a b) (.Implies a' b')
  · exact ⟨0, by simp [ha, hb, numMode]⟩
  · exact ⟨0, rfl⟩

theorem simC_and {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {es es' : List Expr}
    {ms : List Nat} (hl : es.length = es'.length)
    (h : (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms) :
    ∃ m, simC st (n + 1) σ (.And es) (.And es') = some m := by
  unfold simC
  cases leafEq σ (.And es) (.And es') || litLeaf σ (.And es) (.And es')
  · exact ⟨0, by simp [optWhen, hl, h]⟩
  · exact ⟨0, rfl⟩

theorem simC_or {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {es es' : List Expr}
    {ms : List Nat} (hl : es.length = es'.length)
    (h : (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms) :
    ∃ m, simC st (n + 1) σ (.Or es) (.Or es') = some m := by
  unfold simC
  cases leafEq σ (.Or es) (.Or es') || litLeaf σ (.Or es) (.Or es')
  · exact ⟨0, by simp [optWhen, hl, h]⟩
  · exact ⟨0, rfl⟩

theorem simC_isConstructor {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {a a' : Expr}
    {c : Id} {ma : Nat} (ha : simC st n σ a a' = some ma) :
    ∃ m, simC st (n + 1) σ (.IsConstructor a c) (.IsConstructor a' c) = some m := by
  unfold simC
  cases leafEq σ (.IsConstructor a c) (.IsConstructor a' c) ||
      litLeaf σ (.IsConstructor a c) (.IsConstructor a' c)
  · exact ⟨0, by simp [optWhen, ha]⟩
  · exact ⟨0, rfl⟩

theorem simC_adtSelector {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {a a' : Expr}
    {f : Id} {ma : Nat} (ha : simC st n σ a a' = some ma) :
    ∃ m, simC st (n + 1) σ (.ADTSelector a f) (.ADTSelector a' f) = some m := by
  unfold simC
  cases leafEq σ (.ADTSelector a f) (.ADTSelector a' f) ||
      litLeaf σ (.ADTSelector a f) (.ADTSelector a' f)
  · exact ⟨ma, by simp [optWhen, ha]⟩
  · exact ⟨0, rfl⟩

theorem simC_tuple {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {es es' : List Expr}
    {ms : List Nat} (hl : es.length = es'.length) (hm : ms.foldr max 0 ≤ 1)
    (h : (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms) :
    ∃ m, simC st (n + 1) σ (.Tuple es) (.Tuple es') = some m := by
  unfold simC
  cases leafEq σ (.Tuple es) (.Tuple es') || litLeaf σ (.Tuple es) (.Tuple es')
  · by_cases h0 : ms.foldr max 0 = 0
    · exact ⟨0, by simp [optWhen, hl, h, colMode, h0]⟩
    · exact ⟨1, by simp [optWhen, hl, h, colMode, h0, hm]⟩
  · exact ⟨0, rfl⟩

theorem simC_tupleSelect {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {a a' : Expr}
    {i : Int} {ma : Nat} (ha : simC st n σ a a' = some ma) :
    ∃ m, simC st (n + 1) σ (.TupleSelect a i) (.TupleSelect a' i) = some m := by
  unfold simC
  cases leafEq σ (.TupleSelect a i) (.TupleSelect a' i) ||
      litLeaf σ (.TupleSelect a i) (.TupleSelect a' i)
  · exact ⟨ma, by simp [optWhen, ha]⟩
  · exact ⟨0, rfl⟩

theorem simC_adt {st : Bool} {n : Nat} {σ : List (Id × Expr × Nat)} {c : Id}
    {tps tps' : List Ty} {es es' : List Expr} {ms : List Nat} (hl : es.length = es'.length)
    (htps : (tps = [] ∧ tps' = []) ∨ (st = true ∧ tps = tps'))
    (hm : ms.foldr max 0 ≤ 1)
    (h : (es.zip es').mapM (fun p => simC st n σ p.1 p.2) = some ms) :
    ∃ m, simC st (n + 1) σ (.ADT c tps es) (.ADT c tps' es') = some m := by
  have ht : ((tps.isEmpty && tps'.isEmpty) || (st && tysBeq tps tps')) = true := by
    rcases htps with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp [tysBeq_refl]
  unfold simC
  cases leafEq σ (.ADT c tps es) (.ADT c tps' es') ||
      litLeaf σ (.ADT c tps es) (.ADT c tps' es')
  · by_cases h0 : (st && tysBeq tps tps') && decide (ms.foldr max 0 = 0)
    · exact ⟨0, by simp [optWhen, hl, ht, h, adtMode, h0]⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      exact ⟨1, by simp [optWhen, hl, ht, h, adtMode, h0, hm]⟩
  · exact ⟨0, rfl⟩

theorem letSim_equals {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {a b a' b' : Expr} {ma mb : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (ha : simC true 99 ((Inox.Joined.fvE (.Equals a b)).map fun y => (y, .Variable y, 0))
      a a' = some ma)
    (hb : simC true 99 ((Inox.Joined.fvE (.Equals a b)).map fun y => (y, .Variable y, 0))
      b b' = some mb) :
    rootCheckV cs ss fns false "logic" Fs G (.Equals a b) (.Equals a' b') = true := by
  obtain ⟨m, hm⟩ := simC_equals ha hb
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_not {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {ma : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (ha : simC true 99 ((Inox.Joined.fvE (.Not a)).map fun y => (y, .Variable y, 0))
      a a' = some ma) :
    rootCheckV cs ss fns false "logic" Fs G (.Not a) (.Not a') = true := by
  obtain ⟨m, hm⟩ := simC_not ha
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_implies {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {a b a' b' : Expr} {ma mb : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (ha : simC true 99 ((Inox.Joined.fvE (.Implies a b)).map fun y => (y, .Variable y, 0))
      a a' = some ma)
    (hb : simC true 99 ((Inox.Joined.fvE (.Implies a b)).map fun y => (y, .Variable y, 0))
      b b' = some mb) :
    rootCheckV cs ss fns false "logic" Fs G (.Implies a b) (.Implies a' b') = true := by
  obtain ⟨m, hm⟩ := simC_implies ha hb
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_and {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {es es' : List Expr} {ms : List Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true) (hl : es.length = es'.length)
    (h : (es.zip es').mapM (fun p =>
      simC true 99 ((Inox.Joined.fvE (.And es)).map fun y => (y, .Variable y, 0)) p.1 p.2) =
      some ms) :
    rootCheckV cs ss fns false "logic" Fs G (.And es) (.And es') = true := by
  obtain ⟨m, hm⟩ := simC_and hl h
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_or {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {es es' : List Expr} {ms : List Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true) (hl : es.length = es'.length)
    (h : (es.zip es').mapM (fun p =>
      simC true 99 ((Inox.Joined.fvE (.Or es)).map fun y => (y, .Variable y, 0)) p.1 p.2) =
      some ms) :
    rootCheckV cs ss fns false "logic" Fs G (.Or es) (.Or es') = true := by
  obtain ⟨m, hm⟩ := simC_or hl h
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_isConstructor {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {c : Id} {ma : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (ha : simC true 99 ((Inox.Joined.fvE (.IsConstructor a c)).map fun y => (y, .Variable y, 0))
      a a' = some ma) :
    rootCheckV cs ss fns false "logic" Fs G (.IsConstructor a c) (.IsConstructor a' c) = true := by
  obtain ⟨m, hm⟩ := simC_isConstructor ha
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_adtSelector {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {f : Id} {ma : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (ha : simC true 99 ((Inox.Joined.fvE (.ADTSelector a f)).map fun y => (y, .Variable y, 0))
      a a' = some ma) :
    rootCheckV cs ss fns false "logic" Fs G (.ADTSelector a f) (.ADTSelector a' f) = true := by
  obtain ⟨m, hm⟩ := simC_adtSelector ha
  exact rootCheckV_letSim_of_simC hss hm

theorem letSim_adt {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {c : Id} {tps : List Ty} {es es' : List Expr}
    {ms : List Nat} (hss : Inox.BoolEqvs.eqvsBool fns ss = true) (hl : es.length = es'.length)
    (hm : ms.foldr max 0 ≤ 1)
    (h : (es.zip es').mapM (fun p =>
      simC true 99 ((Inox.Joined.fvE (.ADT c tps es)).map fun y => (y, .Variable y, 0)) p.1 p.2) =
      some ms) :
    rootCheckV cs ss fns false "logic" Fs G (.ADT c tps es) (.ADT c tps es') = true := by
  obtain ⟨m, hm'⟩ := simC_adt hl (.inr ⟨rfl, rfl⟩) hm h
  exact rootCheckV_letSim_of_simC hss hm'

theorem letSim_tuple {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {es es' : List Expr} {ms : List Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true) (hl : es.length = es'.length)
    (hm : ms.foldr max 0 ≤ 1)
    (h : (es.zip es').mapM (fun p =>
      simC true 99 ((Inox.Joined.fvE (.Tuple es)).map fun y => (y, .Variable y, 0)) p.1 p.2) =
      some ms) :
    rootCheckV cs ss fns false "logic" Fs G (.Tuple es) (.Tuple es') = true := by
  obtain ⟨m, hm'⟩ := simC_tuple hl hm h
  exact rootCheckV_letSim_of_simC hss hm'

theorem letSim_tupleSelect {cs : List Constructor} {ss : List ADTSort} {fns : List FunDef}
    {Fs : List Fact} {G : List (Id × Expr)} {a a' : Expr} {i : Int} {ma : Nat}
    (hss : Inox.BoolEqvs.eqvsBool fns ss = true)
    (ha : simC true 99 ((Inox.Joined.fvE (.TupleSelect a i)).map fun y => (y, .Variable y, 0))
      a a' = some ma) :
    rootCheckV cs ss fns false "logic" Fs G (.TupleSelect a i) (.TupleSelect a' i) = true := by
  obtain ⟨m, hm⟩ := simC_tupleSelect ha
  exact rootCheckV_letSim_of_simC hss hm

end Inox.Steps.AcceptsCalls
