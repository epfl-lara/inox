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
# Evaluation keeps the typed relation: the operators on bit-vectors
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
/-- `StepAt` of the forms of `evalPart` 1: the operators on bit-vectors. -/
theorem stepAt_bits {s : Nat} (ih : ∀ e, sizeOf e < s → StepAt Ws O P l n GT σ Q I e) {e : Expr}
    (hp : evalPart e = 1) (hs : sizeOf e < s + 1) : StepAt Ws O P l n GT σ Q I e := by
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
  case BVAnd a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVOr a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVXor a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVShiftLeft a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVAShiftRight a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
  case BVLShiftRight a b =>
    obtain ⟨hTa, hTb, hsc⟩ := sc2_inv hok
    rw [erase_sc hsc]
    rw [eval] at hv
    split at hv
    · rename_i x hx
      sc_op hx hTa hsc N1 hx2 hbx
      split at hv
      · rename_i y hy
        sc_op hy hTb hsc N2 hy2 hby
        refine ⟨max N1 N2, v, .base ?_, fun m hm =>
          by dsimp only; rw [eval]; simp only [hx2 m (by so), hy2 m (by so)]; exact hv⟩
        sc_fin
      all_goals cases hv
    all_goals cases hv
end

end Inox.Joined
