/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Arith
import Inox.Steps.Beta
import Inox.Steps.Drop
import Inox.Steps.DropPart
import Inox.Steps.Fold
import Inox.Steps.FoldId
import Inox.Steps.Lift
import Inox.Steps.Matchers
import Inox.Steps.LiftAssumptions
import Inox.Steps.Merge
import Inox.Steps.Prenex
import Inox.Steps.Logic

/-!
# The table of the recorded steps

Inox records each rewrite of its simplifier as a step `(<rule> <position> <subterm>)`. The checks
of the steps that `Simplified.ruleCheck` doesn't take are here, by the name of their rule: each
rule has a list of checks, each with the lemma that a step it accepts refines its subterm
(`StepCheck`), one module per rule (`Steps/Logic.lean`, ...). `stepCheck` is the check of the
table, and `stepCheck_refines` its lemma, which `Closures.stepX` takes with `ruleCheck`.

To add a rewrite: write its check and lemma in the module of its rule and add it to the list of
the rule in `table`.
-/

namespace Inox.Steps

open Inox.Semantics Inox.Simplified

/-- A check of the steps of a rule, with its lemma. -/
structure StepCheck where
  check : List Fact → Expr → Expr → Bool
  sound : ∀ {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}, O.Sound →
    check Fs t t' = true → Refines O P Fs t t'

/-- The checks of the steps, by the name of their rule. -/
def table : List (String × List StepCheck) :=
  [("logic", [⟨Logic.litIte, fun _ h => Logic.litIte_refines h⟩,
     ⟨Logic.trueAssume, fun _ h => Logic.trueAssume_refines h⟩,
     ⟨Logic.letSubst, fun _ h => Logic.letSubst_refines h⟩,
     ⟨Logic.boolId, fun _ h => Logic.boolId_refines h⟩,
     ⟨Logic.andOrCheck, fun _ h => Logic.andOrCheck_refines h⟩,
     ⟨Logic.boolLogic, fun hO h => Logic.boolLogic_refines hO h⟩]),
   ("arith", [⟨Arith.primRefl, fun hO h => Arith.primRefl_refines hO h⟩,
     ⟨Arith.intFold, fun hO h => Arith.intFold_refines hO h⟩,
     ⟨Arith.intArith, fun hO h => Arith.intArith_refines hO h⟩]),
   ("beta", [⟨Beta.betaLet, fun hO h => Beta.betaLet_refines hO h⟩]),
   ("lift", [⟨Lift.lift, fun _ h => Lift.lift_refines h⟩]),
   ("fold", [⟨Fold.foldEq, fun hO h => Fold.foldEq_refines hO h⟩,
     ⟨Fold.foldConst, fun hO h => Fold.foldConst_refines hO h⟩,
     ⟨FoldId.foldId, fun _ h => FoldId.foldId_refines h⟩]),
   ("matchers", [⟨Matchers.matchSet, fun _ h => Matchers.matchSet_refines h⟩,
     ⟨Matchers.matchSame, fun _ h => Matchers.matchSame_refines h⟩])]

/-- Whether a check of the rule `rule` accepts the step that rewrites `t` into `t'` under the
facts `Fs`. -/
def stepCheck (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ((table.lookup rule).getD []).any fun c => c.check Fs t t'

theorem stepCheck_refines {O : Oracle} {P : Program} (hO : O.Sound) {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : stepCheck rule Fs t t' = true) :
    Refines O P Fs t t' := by
  unfold stepCheck at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  exact c.sound hO hc

/-! ## Steps that keep the truth of propositions

A step at a position of a proposition only needs to keep whether it holds or fails, as
`Closures.RefinesT` says (`TruthRefines`): `Closures.stepX` takes the checks of `truthTable` there,
as it takes `unused`. -/

/-- `t'` holds or fails wherever `t` does, with some fuel, where the facts `Fs` hold. -/
def TruthRefines (O : Oracle) (P : Program) (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
    ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r

/-- A check of the steps of a rule at the positions of propositions, with its lemma. -/
structure TruthCheck where
  check : List Fact → Expr → Expr → Bool
  sound : ∀ {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}, O.Sound →
    ∀ (PW : Program), O.TypingWF PW → check Fs t t' = true → TruthRefines O P Fs t t'

/-- The checks of the steps at the positions of propositions, by the name of their rule. -/
def truthTable : List (String × List TruthCheck) :=
  [("drop-variables", [⟨Drop.dropCheck, fun hO _ _ h => Drop.dropCheck_sound hO h⟩,
     ⟨DropPart.dropSome, fun hO _ hTW h => DropPart.dropSome_sound hO hTW h⟩,
     ⟨DropPart.trueBody, fun hO _ _ h => DropPart.trueBody_sound hO h⟩]),
   ("unused", [⟨Drop.dropCheck, fun hO _ _ h => Drop.dropCheck_sound hO h⟩,
     ⟨DropPart.dropSome, fun hO _ hTW h => DropPart.dropSome_sound hO hTW h⟩,
     ⟨DropPart.trueBody, fun hO _ _ h => DropPart.trueBody_sound hO h⟩]),
   ("lift-assumptions", [⟨LiftAsm.liftAsm, fun hO _ hTW h => LiftAsm.liftAsm_sound hO hTW h⟩,
     ⟨LiftAsm.liftAsmBare, fun hO _ hTW h => LiftAsm.liftAsmBare_sound hO hTW h⟩,
     ⟨LiftAsm.liftPropAsm, fun hO _ hTW h => LiftAsm.liftPropAsm_sound hO hTW h⟩]),
   ("merge", [⟨Merge.mergeCheck, fun hO _ hTW h => Merge.mergeCheck_sound hO hTW h⟩]),
   ("prenex", [⟨Prenex.prenexCheck, fun hO _ hTW h => Prenex.prenexCheck_sound hO hTW h⟩,
     ⟨Prenex.prenexBare, fun hO _ hTW h => Prenex.prenexBare_sound hO hTW h⟩])]

/-- Whether a check of `truthTable` for the rule `rule` accepts the step that rewrites the
proposition `t` into `t'` under the facts `Fs`. -/
def truthCheck (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ((truthTable.lookup rule).getD []).any fun c => c.check Fs t t'

theorem truthCheck_refines {O : Oracle} {P : Program} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : truthCheck rule Fs t t' = true) :
    TruthRefines O P Fs t t' := by
  unfold truthCheck at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  exact c.sound hO _ hTW hc

end Inox.Steps
