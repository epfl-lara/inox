module

public import Inox.Joined.LamTREval.Base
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
# Evaluation keeps the typed relation: conversions, literals and strings
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf} (hO : O.SoundRest) (hM : CallMono O P)
  {n : Int} {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
  {Q : Parts} {I : List TypeBinding → List (Id × Ty) → List Binding → List Binding → Prop}
  (hS : StepOk Ws O P l n GT σ Q I) (hC : EqResp O P n) (hGT : GTOk P GT)
include hO hM hS hC hGT

set_option linter.unusedTactic false in
set_option maxHeartbeats 40000000 in
omit hO hM hC hGT in
/-- `StepAt` of the forms of `evalPart` 3: conversions, literals and strings. -/
theorem stepAt_casts {s : Nat} (ih : ∀ e, sizeOf e < s → StepAt Ws O P l n GT σ Q I e) {e : Expr}
    (hp : evalPart e = 3) (hs : sizeOf e < s + 1) : StepAt Ws O P l n GT σ Q I e := by
  intro Γ T tys vs1 vs2 hok hE hG1 hG2 hag htys hB hQ hI v hv
  have IH : ∀ a U, (sizeOf a < s ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRq Ws P l (erase U)) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
    fun a U ha hoka => ih a ha.1 Γ U tys vs1 vs2 hoka hE hG1 hG2 hag htys
      ⟨fun L h => ⟨fun x hx => (hB.out L h).1 x (ha.2.1 x hx),
        fun x hx => (hB.out L h).2 x (ha.2.1 x hx)⟩⟩ ha.2.2 hI
  have IHL : ∀ es : List Expr, (sizeOf es < s ∧ (∀ x, occurs_free_exprs x es = true →
      occurs_free x e = true) ∧ partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true) → ∀ a ∈ es, ∀ U, tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRq Ws P l (erase U)) (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
    fun es hes a ha U hU => IH a U ⟨by have := List.sizeOf_lt_of_mem ha; omega,
      fun x hx => hes.2.1 x (occurs_free_exprs_of_mem hx ha), partsOkL_mem hes.2.2 ha⟩ hU
  -- the values of the operands, with what the leaf relation asks of them
  have IHG : ∀ a U, (sizeOf a < s ∧ (∀ x, occurs_free x a = true → occurs_free x e = true) ∧
      partsOk Q (tcE (pCs P) (pSs P) GT σ) Γ a = true) → tcE (pCs P) (pSs P) GT σ Γ a = some U →
      ER (TRasked Ws P l (erase U))
        (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
    fun a U ha hoka => er_with (IH a U ha hoka)
      (fun _ hv => hS.asks hoka ha.2.2 hI (.inl rfl) hG1
        ⟨fun L h x hx => (hB.out L h).1 x (ha.2.1 x hx)⟩ hag htys hv)
      (fun _ _ hv => hS.asks hoka ha.2.2 hI (.inr rfl) hG2
        ⟨fun L h x hx => (hB.out L h).2 x (ha.2.1 x hx)⟩ hag htys hv)
  have IHLG : ∀ (es : List Expr) (Ts : List Ty), (sizeOf es < s ∧ (∀ x,
      occurs_free_exprs x es = true → occurs_free x e = true) ∧
      partsOkL Q (tcE (pCs P) (pSs P) GT σ) Γ es = true) →
      tcL (pCs P) (pSs P) GT σ Γ es = some Ts →
      ER (TRLasked Ws P l (erase_all Ts))
        (eval_list O P true n (.Env tys vs1) es) (fun m => eval_list O P true m (.Env tys vs2) es) :=
    fun es Ts hes hT => er_with (er_tlist hT (IHL es hes))
      (fun _ hv => forall₂_eval_list hT (fun a ha U hU _ hw =>
        hS.asks hU (partsOkL_mem hes.2.2 ha) hI (.inl rfl) hG1 ⟨fun L h x hx =>
          (hB.out L h).1 x (hes.2.1 x (occurs_free_exprs_of_mem hx ha))⟩ hag htys hw) hv)
      (fun _ _ hv => forall₂_eval_list hT (fun a ha U hU _ hw =>
        hS.asks hU (partsOkL_mem hes.2.2 ha) hI (.inr rfl) hG2 ⟨fun L h x hx =>
          (hB.out L h).2 x (hes.2.1 x (occurs_free_exprs_of_mem hx ha))⟩ hag htys hw) hv)
  cases e <;> (first | (cases hp; done) | skip) <;> (simp at hs) <;> simp only [tcE] at hok <;>
    simp only [partsOk, Bool.and_eq_true] at hQ
  case BVNarrowingCast a w =>
    split at hok
    · rename_i sg w0 hTa
      split at hok
      swap; · cases hok
      rename_i hw
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa rfl N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    cases hok
  case BVWideningCast a w =>
    split at hok
    · rename_i sg w0 hTa
      split at hok
      swap; · cases hok
      rename_i hw
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa rfl N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    cases hok
  case BVUnsignedToSigned a =>
    split at hok
    · rename_i sg w0 hTa
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa rfl N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    cases hok
  case BVSignedToUnsigned a =>
    split at hok
    · rename_i sg w0 hTa
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa rfl N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    cases hok
  case BVToInt a =>
    split at hok
    · rename_i sg w0 hTa
      cases hok
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa rfl N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    cases hok
  case FPFromBinary e m a =>
    split at hok
    · rename_i hsome
      simp only [Bool.and_eq_true] at hsome
      obtain ⟨hfmt, hsome⟩ := hsome
      cases hok
      obtain ⟨T0, h0⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        simp only [fp_format, Bool.and_eq_true, decide_eq_true_eq] at hfmt
        sc_fin
      all_goals cases hv
    · cases hok
  case FPToReal a =>
    split at hok
    · rename_i hsome
      cases hok
      obtain ⟨T0, h0⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hTa, hsc⟩ := sc1_inv h0
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_op hx hTa hsc N1 hx2 hbx
        refine ⟨N1, v, .base ?_, fun m hm => by dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    · cases hok
  case CharLiteral c =>
    split at hok
    · cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp_all [baseV, erase, value_in_range]), fun m _ => by dsimp only; rw [eval]⟩
    · cases hok
  case BVLiteral sg w i =>
    split at hok
    · cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp_all [baseV, erase, value_in_range]), fun m _ => by dsimp only; rw [eval]⟩
    · cases hok
  case FPLiteral e m i =>
    split at hok
    · rename_i hvr
      simp only [fp_bits_ok, fp_format, Bool.and_eq_true, decide_eq_true_eq] at hvr
      cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by
        simp only [erase, baseV, beq_self_eq_true, Bool.true_and]
        exact vr_fp_canonical hvr.1.1 hvr.1.2 hvr.2.1 hvr.2.2), fun m _ => by dsimp only; rw [eval]⟩
    · cases hok
  case StringLiteral cs =>
    split at hok
    · cases hok; rw [eval] at hv; cases hv
      exact ⟨0, _, .base (by simp_all [baseV, erase, value_in_range]), fun m _ => by dsimp only; rw [eval]⟩
    · cases hok
  case RoundNearestTiesToEven  =>
    cases hok; rw [eval] at hv; cases hv
    exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
  case RoundNearestTiesToAway  =>
    cases hok; rw [eval] at hv; cases hv
    exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
  case RoundTowardPositive  =>
    cases hok; rw [eval] at hv; cases hv
    exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
  case RoundTowardNegative  =>
    cases hok; rw [eval] at hv; cases hv
    exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
  case RoundTowardZero  =>
    cases hok; rw [eval] at hv; cases hv
    exact ⟨0, _, .base (by simp [baseV, erase]), fun m _ => by dsimp only; rw [eval]⟩
  case FractionLiteral i j =>
    cases hok; rw [eval] at hv
    refine ⟨0, v, .base ?_, fun m _ => by dsimp only; rw [eval]; exact hv⟩
    have hr := vr_real hv
    simp only [real] at hv; split at hv
    · cases hv
    · cases hv; simpa [baseV, erase] using hr
  case Implies a b =>
    split at hok
    · rename_i hab
      cases hok
      simp only [Bool.and_eq_true] at hab
      have hTa := isTy_inv hab.1
      have hTb := isTy_inv hab.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_opw er_bool hx hTa N1 hx2
        by_cases hxt : x = true
        · simp only [hxt, dite_true] at hv
          split at hv
          · rename_i y hy
            sc_opw er_bool hy hTb N2 hy2
            cases hv
            exact ⟨max N1 N2, _, .base rfl, fun m hm => by
              dsimp only; rw [eval]; simp only [hx2 m (by so), hxt, dite_true, hy2 m (by so)]⟩
          all_goals cases hv
        · simp only [hxt] at hv
          cases hv
          exact ⟨N1, _, .base rfl, fun m hm => by
            dsimp only; rw [eval]; simp [hx2 m (by so), hxt]⟩
      all_goals cases hv
    · cases hok
  case StringConcat a b =>
    split at hok
    · rename_i hab
      cases hok
      simp only [Bool.and_eq_true] at hab
      have hTa := isTy_inv hab.1
      have hTb := isTy_inv hab.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hcx := str_vc (IH _ _ (by so) hTa) hx
        sc_opw er_string hx hTa N1 hx2
        split at hv
        · rename_i y hy
          have hcy := str_vc (IH _ _ (by so) hTb) hy
          sc_opw er_string hy hTb N2 hy2
          refine ⟨max N1 N2, v, .base ?_, fun m hm => by
            dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
          cases hv; simp [erase, baseV, value_in_range, valid_chars_append hcx hcy]
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case SubString a b c =>
    split at hok
    · rename_i hab
      cases hok
      simp only [Bool.and_eq_true] at hab
      have hTa := isTy_inv hab.1.1
      have hTb := isTy_inv hab.1.2
      have hTc := isTy_inv hab.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        have hcx := str_vc (IH _ _ (by so) hTa) hx
        sc_opw er_string hx hTa N1 hx2
        split at hv
        · rename_i y hy
          sc_opw er_int hy hTb N2 hy2
          split at hv
          · rename_i z hz
            sc_opw er_int hz hTc N3 hz2
            refine ⟨max N1 (max N2 N3), v, .base ?_, fun m hm => by
              dsimp only; rw [eval]
              simp only [hx2 m (by so), hy2 m (by so), hz2 m (by so)]; exact hv⟩
            split at hv <;> cases hv
            · simp [erase, baseV, value_in_range, valid_chars]
            · simp [erase, baseV, value_in_range, valid_chars_take _ (valid_chars_drop _ hcx)]
          all_goals cases hv
        all_goals cases hv
      all_goals cases hv
    · cases hok
  case StringLength a =>
    split at hok
    · rename_i ha
      cases hok
      have hTa := isTy_inv ha
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_opw er_string hx hTa N1 hx2
        refine ⟨N1, v, .base ?_, fun m hm => by
          dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        sc_ok
      all_goals cases hv
    · cases hok
  case IntToBV w sg a =>
    split at hok
    · rename_i ha
      cases hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      have hTa := isTy_inv ha.2
      rw [eval] at hv
      split at hv
      · rename_i x hx
        sc_opw er_int hx hTa N1 hx2
        refine ⟨N1, v, .base ?_, fun m hm => by
          dsimp only; rw [eval]; simp only [hx2 m (by so)]; exact hv⟩
        cases hv; simp only [erase]; exact baseV_bv ha.1 _
      all_goals cases hv
    · cases hok
end

end Inox.Joined
