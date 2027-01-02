/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.QuantPremises
public import Inox.BagInput.GuardedTransfer
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The guarded program, for interpretations as `QuantInterpsOk` asks

Interpretations as `QuantInterpsOk` asks are as the guarded program asks (`QuantInterpsOk.guardedOk`): their bodies
come to no assumption, since those that aren't pure are quantifiers and propositions over pure leaves (`qskel`), and
those of the functions that `guardCheck` accepts are pure, since the bodies that aren't pure are those that the input
looks up.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- Quantifiers and propositions over pure leaves come to no assumption: evaluation doesn't enter the quantifiers
and the propositions (`valKids`). -/
theorem asmsOk_of_qskel {ss : List ADTSort} (e : Expr) (h : qskel ss e = true) : AsmsOk (fun _ => False) e := by
  cases e
  case Forall | PropAnd | PropOr | PropImplies | PropNot | PropEquals | PropIf =>
    unfold AsmsOk; intro a ha; simp [valKids] at ha
  all_goals exact asmsOk_of_pure _ _ (Nat.lt_succ_self _) (by simpa [qskel] using h)

variable {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}

/-- **Interpretations as `QuantInterpsOk` asks are as the guarded program asks.** -/
theorem QuantInterpsOk.guardedOk (hq : QuantInterpsOk C R0 Re is) : GuardedInterpsOk C R0 Re is where
  wf := hq.wf
  noAsm f us qs pts r b hm := by
    cases hp : pure_expr R0.sorts b
    · exact asmsOk_of_qskel b (hq.qskel _ _ _ _ _ _ hm hp)
    · exact asmsOk_of_pure _ _ (Nat.lt_succ_self _) hp
  guardedPure f us qs pts r c hm hg := by
    cases hp : pure_expr R0.sorts c
    · obtain ⟨hl, -, -⟩ := hq.covered _ _ _ _ _ _ hm hp
      have h := hq.guarded f (by rw [guardCheck_interps_l, withInterps, guardCheck_interps_r]; exact hg)
      simp only [inBody, hl] at h
      rw [hp] at h; cases h
    · rfl

end Inox.BagInput
