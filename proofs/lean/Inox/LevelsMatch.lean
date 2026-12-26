/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Levels
public import Inox.Rules.FRespectsGraph
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Levels of truth and matching expressions

A level of truth (`Lv`) says the same of quantifiers and of assumptions that match (`pair_expr`), in
environments that give equivalent values to the variables that the match pairs (`Lv.respects`). So
expressions that match have equivalent results at each level (`Lv.matching`): renaming the variables
that they bind keeps them.
-/

namespace Inox.FMono

open Inox.Semantics Inox.Equivalent Inox.FEquivalent

variable {Gr : Graph} {O : Oracle} {P : Program}

/-- A level says the same of quantifiers and of assumptions that match. -/
theorem Lv.respects (hO : O.Sound) (hR : O.Respects) (hG : GraphRespects Gr) (hX : ExtRespects O P)
    (hT : TypesRespect O P) {A : Asm} (h : Lv Gr O P A) : AsmRespects A A := by
  induction h with
  | zero => exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ h => (by cases h)⟩
  | mk L hL _ _ ih =>
    have hle : ∀ B, L B → B.Le (Inox.Semantics.asmC Gr O P) := fun B hB => (hL B hB).le hO
    refine ⟨fun rho v1 v2 ta tb ps qs b c r hm hr => ?_, fun rho v1 v2 ta tb p q r hm hr => ?_⟩
    · have hPv := params_ev hm
      have hEM : Inox.QEquiv.EnvM (fun ta tb rho => pair_params ta tb rho ps qs)
          (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true)))
          (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) := by
        have h := Inox.QEquiv.forall_true_env hPv
        rwa [Inox.FMono.capture_idem, Inox.FMono.capture_idem] at h
      have hSQ : ∀ vs, Inox.QEquiv.SQ
          (.params_have_types P (capture (.Env ta v1) (.Forall ps (.BooleanLiteral true))) vs ps)
          (.params_have_types P (capture (.Env tb v2) (.Forall qs (.BooleanLiteral true))) vs qs) :=
        fun vs => .inr (.step (.params_have_types (values_refl' vs) hEM))
      cases r with
      | false =>
        obtain ⟨vs, ⟨⟨β, hdet⟩, hpt⟩, B, hB, m, hi⟩ := asmL_false_iff.1 hr
        have hl := (hL B hB).local hO
        rw [← Inox.FLocal.ftinstance_capture hl] at hi
        exact asmL_false_iff.2 ⟨vs, ⟨⟨β, hdet.inv (Inox.QEquiv.rhs_sq hO.toSoundRest hR) (hSQ vs)⟩,
          by rw [← hT _ _ ps qs vs hPv]; exact hpt⟩, B, hB, m,
          by rw [← Inox.FLocal.ftinstance_capture hl]; exact ftinstance_respects hR hG hX (ih B hB) hm hi⟩
      | true =>
        refine (asmL_true_iff hO hle).2 fun vs hpt2 => ?_
        obtain ⟨B, hB, hi⟩ := (asmL_true_iff hO hle).1 hr vs (by
          rintro ⟨β, hdet⟩
          rw [hT _ _ ps qs vs hPv]
          exact hpt2 ⟨β, hdet.inv (Inox.QEquiv.rhs_sq hO.toSoundRest hR) (hSQ vs)⟩)
        have hl := (hL B hB).local hO
        refine ⟨B, hB, ?_⟩
        rcases hi with ⟨hp, hb, m, hs⟩ | ⟨m, hi⟩
        · rw [← Inox.FLocal.finstance_capture hl] at hs
          obtain ⟨hb', hs'⟩ := finstance_respects_stuck hR hG hX (ih B hB) hm hb hs
          exact .inl ⟨hp, hb', m, by rw [← Inox.FLocal.finstance_capture hl]; exact hs'⟩
        · rw [← Inox.FLocal.ftinstance_capture hl] at hi
          exact .inr ⟨m, by
            rw [← Inox.FLocal.ftinstance_capture hl]; exact ftinstance_respects hR hG hX (ih B hB) hm hi⟩
    · obtain ⟨B, hB, m, hi⟩ := (asmL_as_iff hO hle).1 hr
      refine (asmL_as_iff hO hle).2 ⟨B, hB, m, ?_⟩
      obtain ⟨r', hs, rfl⟩ := (feval_respects_k hR hG (ih B hB) hX _ m (Nat.le_refl _) p q _ _ _ ta tb hm).2.ok hi
      exact hs

/-- Expressions that match have equivalent results at a level, in environments that give equivalent
values to the variables that the match pairs. -/
theorem Lv.matching (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered) {A : Asm} (h : Lv noGraph O P A)
    {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding} {e f : Expr}
    (hm : G rho v1 v2 (pair_expr ta tb rho e f)) (n : Int) :
    RL EV (fevalA A noGraph O P n (.Env ta v1) e) (fevalA A noGraph O P n (.Env tb v2) f) ∧
      RL Eq (ftruthA A noGraph O P n (.Env ta v1) e) (ftruthA A noGraph O P n (.Env tb v2) f) :=
  have hX := Inox.Rules.extRespects_of_answered hTW
  feval_respects_k hR Inox.Rules.graphRespects_noGraph
    (h.respects hO hR Inox.Rules.graphRespects_noGraph hX (Inox.Rules.typesRespect_of_answered hTW))
    hX _ n (Nat.le_refl _) e f rho v1 v2 ta tb hm

end Inox.FMono

