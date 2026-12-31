/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Arith
public import Inox.Steps.Assoc
public import Inox.Steps.Beta
public import Inox.Steps.Data
public import Inox.Steps.Lets
public import Inox.Steps.LetsSame
public import Inox.Steps.IteTree
public import Inox.Steps.LetIte
public import Inox.Steps.NotLet
public import Inox.Steps.Drop
public import Inox.Steps.DropPart
public import Inox.Steps.Exact
public import Inox.Steps.Fold
public import Inox.Steps.FoldId
public import Inox.Steps.Lift
public import Inox.Steps.Matchers
public import Inox.Steps.LiftAssumptions
public import Inox.Steps.Merge
public import Inox.Steps.Poly
public import Inox.Steps.PrenexPart
public import Inox.Steps.Logic
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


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

/-- A check of the steps of a rule, with its lemma, for any truth of the quantifiers that reads
only the variables that they capture. -/
structure StepCheck where
  check : List Fact → Expr → Expr → Bool
  sound : ∀ {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}, O.Sound →
    Inox.FLocal.ALocal As → check Fs t t' = true → Refines (A := As) O P Fs t t'

/-- The checks of the steps, by the name of their rule. -/
def table : List (String × List StepCheck) :=
  [("logic", [⟨Logic.litIte, fun _ _ h => Logic.litIte_refines h⟩,
     ⟨Logic.trueAssume, fun _ _ h => Logic.trueAssume_refines h⟩,
     ⟨Logic.letSubst, fun _ _ h => Logic.letSubst_refines h⟩,
     ⟨Lets.unletAll, fun _ _ h => Lets.unletAll_refines h⟩,
     ⟨IteTree.iteCheckAll, fun _ _ h => IteTree.iteCheckAll_refines h⟩,
     ⟨LetIte.letIte, fun _ hA h => LetIte.letIte_refines hA h⟩,
     ⟨NotLet.notLetCheck, fun _ _ h => NotLet.notLetCheck_refines h⟩,
     ⟨Logic.boolId, fun _ _ h => Logic.boolId_refines h⟩,
     ⟨Logic.andOrCheck, fun _ _ h => Logic.andOrCheck_refines h⟩,
     ⟨Logic.boolLogic, fun hO _ h => Logic.boolLogic_refines hO h⟩,
     ⟨Exact.factLit, fun _ _ h => Exact.factLit_refines h⟩,
     ⟨Assoc.sameSums, fun _ _ h => Assoc.sameSums_refines h⟩,
     ⟨LetsSame.letsSame, fun _ hA h => LetsSame.letsSame_refines hA h⟩]),
   ("arith", [⟨Arith.primRefl, fun hO _ h => Arith.primRefl_refines hO h⟩,
     ⟨Arith.intFold, fun hO _ h => Arith.intFold_refines hO h⟩,
     ⟨Arith.intArith, fun hO _ h => Arith.intArith_refines hO h⟩,
     ⟨Poly.polyCheck, fun _ _ h => Poly.polyCheck_refines h⟩,
     ⟨Fold.foldEq, fun hO _ h => Fold.foldEq_refines hO h⟩]),
   ("beta", [⟨Beta.betaLet, fun hO hA h => Beta.betaLet_refines hO hA h⟩]),
   ("lift", [⟨Lift.lift, fun _ _ h => Lift.lift_refines h⟩]),
   ("fold", [⟨Fold.foldEq, fun hO _ h => Fold.foldEq_refines hO h⟩,
     ⟨Fold.foldConst, fun hO _ h => Fold.foldConst_refines hO h⟩,
     ⟨FoldId.foldId, fun _ _ h => FoldId.foldId_refines h⟩]),
   ("evaluate", [⟨Fold.foldConst, fun hO _ h => Fold.foldConst_refines hO h⟩]),
   ("bind", [⟨Data.bindFree, fun _ hA h => Data.bindFree_refines hA h⟩]),
   ("expand", [⟨Data.expandChain, fun _ _ h => Data.expandChain_refines h⟩]),
   ("matchers", [⟨Matchers.matchSet, fun _ _ h => Matchers.matchSet_refines h⟩,
     ⟨Matchers.matchSame, fun _ _ h => Matchers.matchSame_refines h⟩])]

/-- Whether a check of the rule `rule` accepts the step that rewrites `t` into `t'` under the
facts `Fs`. -/
def stepCheck (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ((table.lookup rule).getD []).any fun c => c.check Fs t t'

theorem stepCheck_refines {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound)
    (hA : Inox.FLocal.ALocal As) {rule : String} {Fs : List Fact} {t t' : Expr}
    (h : stepCheck rule Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  unfold stepCheck at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  exact c.sound hO hA hc

/-! ## Steps that keep the truth of propositions

A step at a position of a proposition only needs to keep whether it holds or fails, as
`Closures.RefinesT` says (`TruthRefines`): `Closures.stepX` takes the checks of `truthTable` there,
as it takes `unused`. -/

/-- `t'` holds or fails wherever `t` does, with some fuel, where the facts `Fs` hold. -/
def TruthRefines (O : Oracle) (P : Program) (Fs : List Fact) (t t' : Expr) : Prop :=
  ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
    ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r

/-- A check of the steps of a rule at the positions of propositions, with its lemma. A check
that is `total` is sound only where the functions are total: Inox makes its steps only where it
assumes that nothing fails (`assumeChecked`), as a quantifier holds where its instances get stuck
under `PartialFunctions` while what the step makes of it may not. -/
structure TruthCheck where
  check : List Fact → Expr → Expr → Bool
  total : Bool := false
  sound : ∀ {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}, O.Sound →
    (total = true → partialFns P = false) → O.Answered →
      check Fs t t' = true → TruthRefines O P Fs t t'

/-- The checks of the steps at the positions of propositions, by the name of their rule. -/
def truthTable : List (String × List TruthCheck) :=
  [("drop-variables", [⟨Drop.dropCheck, true, fun hO hpf _ h => Drop.dropCheck_sound hO (hpf rfl) h⟩,
     ⟨DropPart.dropSome, false, fun hO _ hTW h => DropPart.dropSome_sound hO hTW h⟩,
     ⟨DropPart.trueBody, false, fun hO _ _ h => DropPart.trueBody_sound hO h⟩]),
   ("unused", [⟨Drop.dropCheck, true, fun hO hpf _ h => Drop.dropCheck_sound hO (hpf rfl) h⟩,
     ⟨DropPart.dropSome, false, fun hO _ hTW h => DropPart.dropSome_sound hO hTW h⟩,
     ⟨DropPart.trueBody, false, fun hO _ _ h => DropPart.trueBody_sound hO h⟩]),
   ("lift-assumptions", [⟨LiftAsm.liftAsm, true, fun hO hpf hTW h => LiftAsm.liftAsm_sound hO (hpf rfl) hTW h⟩,
     ⟨LiftAsm.liftAsmBare, true, fun hO hpf hTW h => LiftAsm.liftAsmBare_sound hO (hpf rfl) hTW h⟩,
     ⟨LiftAsm.liftPropAsm, true, fun hO hpf hTW h => LiftAsm.liftPropAsm_sound hO (hpf rfl) hTW h⟩,
     ⟨LiftAsm.liftForallChain, true, fun hO hpf hTW h => LiftAsm.liftForallChain_sound hO (hpf rfl) hTW h⟩,
     ⟨LiftAsm.liftConn, false, fun hO _ _ h => LiftAsm.liftConn_sound hO h⟩]),
   ("merge", [⟨Merge.mergeCheck, false, fun hO _ hTW h => Merge.mergeCheck_sound hO hTW h⟩]),
   ("prenex", [⟨Prenex.prenexCheck, true, fun hO hpf hTW h => Prenex.prenexCheck_sound hO (hpf rfl) hTW h⟩,
     ⟨Prenex.prenexBare, true, fun hO hpf hTW h => Prenex.prenexBare_sound hO (hpf rfl) hTW h⟩,
     ⟨Prenex.prenexPart, false, fun hO _ hTW h => Prenex.prenexPart_sound hO hTW h⟩])]

/-- Whether a check of `truthTable` for the rule `rule` accepts the step that rewrites the
proposition `t` into `t'` under the facts `Fs`, with the checks that are `total` only where `tot`
says that the functions are total. -/
def truthCheck (tot : Bool) (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ((truthTable.lookup rule).getD []).any fun c => (tot || !c.total) && c.check Fs t t'

theorem truthCheck_refines {O : Oracle} {P : Program} (hO : O.Sound) {tot : Bool}
    (htot : tot = true → partialFns P = false) (hTW : O.Answered) {rule : String}
    {Fs : List Fact} {t t' : Expr} (h : truthCheck tot rule Fs t t' = true) :
    TruthRefines O P Fs t t' := by
  unfold truthCheck at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
  refine c.sound hO (fun ht => ?_) hTW hc.2
  rcases hc.1 with h1 | h1
  · exact htot h1
  · rw [h1] at ht; cases ht

end Inox.Steps
