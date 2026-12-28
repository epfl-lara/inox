/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Checker
import all Logos.Sexp

@[expose] public section

/-!
# The checker reads every rule that Inox can print

`unrolling.RuleKernel` of Inox builds the clauses of each rule (`Rule.clauses`) and prints its
arguments (`Rule.arguments`), which the certificate gives. `KRule` is that enumeration, for the
kinds whose clauses are built from the arguments alone, with the arguments as terms: `KRule.args`
is what `Rule.arguments` prints, and `KRule.clauses` what `Rule.build` builds, with the builders
of `Inox/Sexp.lean` in the place of those of the solver.

`ruleClauses_kernel`: for every such rule, on any terms, `ruleClauses` reads the printed
arguments and gives the clauses of the rule. It takes two conditions, each a gap of the checker:

- `Outside` rules with bags (`GapOutsideBags`): `Rule.arguments` prints `(bags …)`, which
  `ruleClauses` doesn't read (`Inox/Checker.lean:138-144` only accepts `["start", "element",
  "sets"]` and requires nonempty `sets`), and `Step.outside` (`Inox/Terms.lean`,
  `Inox/Extend.lean`) only models sets, not bags. See `outside_bags_refused` and
  `outside_empty_sets_refused`.
- `Outside` rules whose sets mention the element (`GapOutsideMentions`): Inox builds none
  (its sets don't depend on the fresh element), and the checker refuses them
  (`outside_mentions_refused`).

The rules that instantiate a template (`Unfold`, `Instance`) are read by `checkRule` from the
template and the values of its symbols instead.
-/

namespace Inox.Rules.Coverage

open Logos (Sexp)

/-- The rules of `unrolling.RuleKernel` whose clauses `Rule.build` makes from its arguments, with
their arguments as the certificate gives them. -/
inductive KRule where
  | define (guard : Option Sexp) (literal value : Sexp)
  | enables (blocker target : Sexp)
  | hypothesis (literal condition fact : Sexp)
  | root (start : Sexp)
  | typed (blocker typing : Sexp)
  | holds (blocker quantification : Sexp)
  | unreachable (literal : Sexp) (under : Option Sexp)
  | decreases (blocker decrease : Sexp) (otherwise : Option Sexp)
  | congruence (premises : List Sexp) (result : Sexp)
  | outside (start element : Sexp) (sets bags : List Sexp)
  | witness (start differ : Sexp) (failures : Option (Sexp × Sexp))
  | dispatched (blocker rest : Sexp)
  | dispatchFailure (enabler application body : Sexp)
  | sameLambda (start lambda representative : Sexp)
  | lambdaEquality (blocker lambda1 lambda2 : Sexp) (closures : Option Sexp) (intensional : Bool)

namespace KRule

/-- The name of the kind, as `Rule.productPrefix` gives it. -/
def kind : KRule → String
  | .define .. => "Define" | .enables .. => "Enables" | .hypothesis .. => "Hypothesis"
  | .root .. => "Root" | .typed .. => "Typed" | .holds .. => "Holds"
  | .unreachable .. => "Unreachable" | .decreases .. => "Decreases" | .congruence .. => "Congruence"
  | .outside .. => "Outside" | .witness .. => "Witness" | .dispatched .. => "Dispatched"
  | .dispatchFailure .. => "DispatchFailure" | .sameLambda .. => "SameLambda"
  | .lambdaEquality .. => "LambdaEquality"

/-- An argument as the certificate prints it: `(name t1 … tn)`. -/
def arg (name : String) (ts : List Sexp) : Sexp := .expr (.atom name :: ts)

def one (name : String) (t : Sexp) : List Sexp := [arg name [t]]
def opt (name : String) : Option Sexp → List Sexp
  | some t => [arg name [t]]
  | none => []
def flag (name : String) (set : Bool) : List Sexp := if set then [arg name []] else []

/-- The arguments of the rule, as `Rule.arguments` gives them. -/
def args : KRule → List Sexp
  | .define g l v => opt "guard" g ++ one "literal" l ++ one "value" v
  | .enables b t => one "blocker" b ++ one "target" t
  | .hypothesis l c f => one "literal" l ++ one "condition" c ++ one "fact" f
  | .root s => one "start" s
  | .typed b t => one "blocker" b ++ one "typing" t
  | .holds b q => one "blocker" b ++ one "quantification" q
  | .unreachable l u => one "literal" l ++ opt "under" u
  | .decreases b d u => one "blocker" b ++ one "decrease" d ++ opt "unless" u
  | .congruence ps r => [arg "premises" ps] ++ one "result" r
  | .outside s e sets bags => one "start" s ++ one "element" e ++
      (if sets.isEmpty then [] else [arg "sets" sets]) ++
      (if bags.isEmpty then [] else [arg "bags" bags])
  | .witness s d fs => one "start" s ++ one "differ" d ++
      (match fs with | some (e1, e2) => [arg "failures" [e1, e2]] | none => [])
  | .dispatched b r => one "blocker" b ++ one "rest" r
  | .dispatchFailure e a b => one "enabler" e ++ one "application" a ++ one "body" b
  | .sameLambda s l r => one "start" s ++ one "lambda" l ++ one "representative" r
  | .lambdaEquality b l1 l2 c i => one "blocker" b ++ [arg "lambdas" [l1, l2]] ++ opt "closures" c ++
      flag "intensional" i

/-- The clauses of the rule, as `Rule.build` builds them. -/
def clauses : KRule → List Sexp
  | .define g l v => [guarded g (mkEq l v)]
  | .enables b t => [mkImplies b t]
  | .hypothesis l c f => [mkImplies (mkAnd [l, c]) f]
  | .root s => [s]
  | .typed b t => [mkImplies b (mkEq t tt)]
  | .holds b q => [holdsClause b q]
  | .unreachable l u => [guarded u (mkNot l)]
  | .decreases b d u => [mkImplies b (match u with | some v => mkOr [d, v] | none => d)]
  | .congruence ps r => [mkImplies (mkAnd ps) r]
  | .outside s e sets bags =>
      sets.map (fun c => mkImplies s (mkNot (app "set.member" [e, c]))) ++
      bags.map (fun c => mkImplies s (mkEq (app "bag.count" [e, c]) (.atom "0")))
  | .witness s d fs => [mkImplies s (match fs with
      | some (e1, e2) => mkOr [mkNot (mkEq e1 e2), mkAnd [mkNot e1, mkNot e2, d]]
      | none => d)]
  | .dispatched b r => [mkImplies (mkNot r) (mkNot b)]
  | .dispatchFailure e a b => [mkImplies e (mkEq a b)]
  | .sameLambda s l r => [mkImplies s (mkEq l r)]
  | .lambdaEquality b l1 l2 c i => match c, i with
      | some q, true => [mkImplies b (mkEq q (mkEq l1 l2))]
      | none, true => [mkImplies b (mkNot (mkEq l1 l2))]
      | some q, false => [mkImplies (mkAnd [b, q]) (mkEq l1 l2)]
      | none, false => []

/-- Gap: the checker reads `Outside` rules of sets only, and of at least one set. -/
def GapOutsideBags : KRule → Prop
  | .outside _ _ sets bags => sets ≠ [] ∧ bags = []
  | _ => True

/-- Gap: the checker refuses an `Outside` rule one of whose sets mentions its element, which
Inox doesn't build. -/
def GapOutsideMentions : KRule → Prop
  | .outside _ e sets _ => ∀ c ∈ sets, mentionsSexp e c = false
  | _ => True

end KRule

theorem only_ok (kind : String) (byName : List (String × List Sexp)) (names : List String)
    (h : ∀ p ∈ byName, p.1 ∈ names) : Arguments.only ⟨kind, byName⟩ names = .ok () := by
  unfold Arguments.only
  have : byName.find? (fun arg => !decide (arg.1 ∈ names)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simpa using h p hp
  simp only [List.contains_eq_mem, this]
  rfl

/-- **The checker reads every rule of these kinds that Inox can print**: on any terms, the
arguments that `Rule.arguments` prints give, by `ruleClauses`, the clauses of `Rule.build`, but
for the two gaps of `Outside`. -/
theorem ruleClauses_kernel (ρ : KRule) (hb : ρ.GapOutsideBags) (hm : ρ.GapOutsideMentions) :
    (do ruleClauses ρ.kind (← Arguments.make ρ.kind ρ.args)) = .ok ρ.clauses := by
  cases ρ with
  | define g l v => cases g <;> rfl
  | unreachable l u => cases u <;> rfl
  | decreases b d u => cases u <;> rfl
  | witness s d fs => rcases fs with _ | ⟨e1, e2⟩ <;> rfl
  | lambdaEquality b l1 l2 c i => cases c <;> cases i <;> rfl
  | outside s e sets bags =>
    simp only [KRule.GapOutsideBags, KRule.GapOutsideMentions] at hb hm
    obtain ⟨hs, rfl⟩ := hb
    have hany : sets.any (mentionsSexp e) = false := by
      rw [List.any_eq_false]
      intro c hc
      simp [hm c hc]
    cases sets with
    | nil => exact absurd rfl hs
    | cons c cs =>
      have hmk : Arguments.make "Outside" (KRule.outside s e (c :: cs) []).args =
          .ok ⟨"Outside", [("start", [s]), ("element", [e]), ("sets", c :: cs)]⟩ := rfl
      have ho : Arguments.only ⟨"Outside", [("start", [s]), ("element", [e]), ("sets", c :: cs)]⟩
          ["start", "element", "sets"] = .ok () := rfl
      let bn : List (String × List Sexp) := [("start", [s]), ("element", [e]), ("sets", c :: cs)]
      have l1 : bn.lookup "element" = some [e] := rfl
      have l2 : bn.lookup "sets" = some (c :: cs) := rfl
      simp only [KRule.kind, hmk, bind, Except.bind]
      simp [bn] at l1 l2
      simp [ruleClauses, ho, hany, l1, l2, Arguments.one, Arguments.opt, Arguments.several, bind,
        Except.bind, pure, Except.pure, KRule.clauses]
  | _ => rfl

/-- The gap `GapOutsideBags` is one: the checker refuses every `Outside` rule with a bag. -/
theorem outside_bags_refused (s e : Sexp) (sets : List Sexp) (b : Sexp) (bs : List Sexp) :
    ((do ruleClauses "Outside" (← Arguments.make "Outside" (KRule.outside s e sets (b :: bs)).args)) :
      Check (List Sexp)).toOption = none := by
  cases sets <;> rfl

/-- The checker refuses every `Outside` rule with no sets (and no bags). -/
theorem outside_empty_sets_refused (s e : Sexp) :
    ((do ruleClauses "Outside" (← Arguments.make "Outside" (KRule.outside s e [] []).args)) :
      Check (List Sexp)).toOption = none := rfl

/-- The gap `GapOutsideMentions` is one: the checker refuses every `Outside` rule where some set
mentions its fresh element. -/
theorem outside_mentions_refused (s e c : Sexp) (cs : List Sexp)
    (hm : (c :: cs).any (mentionsSexp e) = true) :
    ((do ruleClauses "Outside" (← Arguments.make "Outside" (KRule.outside s e (c :: cs) []).args)) :
      Check (List Sexp)).toOption = none := by
  have hmk : Arguments.make "Outside" (KRule.outside s e (c :: cs) []).args =
      .ok ⟨"Outside", [("start", [s]), ("element", [e]), ("sets", c :: cs)]⟩ := rfl
  have ho : Arguments.only ⟨"Outside", [("start", [s]), ("element", [e]), ("sets", c :: cs)]⟩
      ["start", "element", "sets"] = .ok () := rfl
  have he : Arguments.one ⟨"Outside", [("start", [s]), ("element", [e]), ("sets", c :: cs)]⟩
      "element" = .ok e := rfl
  have hs : Arguments.several ⟨"Outside", [("start", [s]), ("element", [e]), ("sets", c :: cs)]⟩
      "sets" none = .ok (c :: cs) := rfl
  simp only [hmk, bind, Except.bind, ruleClauses, ho, he, hs]
  rw [ite_eq_left hm]
  rfl

end Inox.Rules.Coverage
