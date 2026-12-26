/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.EncodesSubst
import all Inox.Semantics

@[expose] public section

/-!
# Encodings at more types of elements

An encoding at the types of elements `Te` is one at any `Te'` that has them, for expressions without
quantifiers and lambdas (`Encodes.mono_te`): the identity substitution keeps every signature.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- The substitution that keeps every kind. -/
def KSub.idS : KSub := ⟨.elem, id, .other⟩

mutual
theorem KSub.idS_kind : ∀ k : Kind, KSub.idS.kind k = k
  | .elem _ | .bag _ | .other _ | .int | .bool | .adt _ | .prim _ | .param _ | .prop => rfl
  | .tuple ks => by rw [KSub.kind, KSub.idS_kinds]
  | .fn ks k => by rw [KSub.kind, KSub.idS_kinds, KSub.idS_kind]
  | .set k => by rw [KSub.kind, KSub.idS_kind]
  | .app s ks => by rw [KSub.kind, KSub.idS_kinds]
  | .map k v => by rw [KSub.kind, KSub.idS_kind, KSub.idS_kind]
theorem KSub.idS_kinds : ∀ ks : List Kind, KSub.idS.kinds ks = ks
  | [] => rfl
  | k :: ks => by rw [KSub.kinds, KSub.idS_kind, KSub.idS_kinds]
end

theorem KSub.idS_kind_fun : KSub.idS.kind = id := funext KSub.idS_kind

theorem KSub.idS_fits {N : Names} {S : Sig} {Te Te' : Nat → Ty → Prop} (h : ∀ i T, Te i T → Te' i T)
    (hky : ∀ k t, S.keyTy Te k t → S.keyTy Te' k t) :
    KSub.idS.Fits N S Te Te' := by
  have hm : ∀ ks : List Kind, ks.map KSub.idS.kind = ks := fun ks => by simp [KSub.idS_kind_fun]
  have hb : ∀ is : List Nat, is.map KSub.idS.bag = is := fun is => by simp [KSub.idS]
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, h, fun i T k _ hk => ?_, fun f is _ ks k _ hf => ?_,
    fun f is _ _ ht => ?_, fun f is _ ks k _ hf => ?_, fun f tps ks k hf => ?_, fun c s fs _ p _ => ?_,
    fun c s fs _ p _ => ?_, ?_, fun T0 tps ht => ?_, fun _ _ k hk => ?_, fun k t hk => ?_⟩
  · rw [KSub.idS_kind]; exact hk
  · rw [hb, hm, KSub.idS_kind]; exact hf
  · rw [hb]; exact ht
  · rw [hb, hm, KSub.idS_kind]; exact hf
  · rw [hm, KSub.idS_kind]; exact hf
  · exact KSub.idS_kind _
  · exact KSub.idS_kind _
  · exact KSub.idS_kind _
  · exact ht
  · rw [KSub.idS_kind]; exact hk
  · rw [KSub.idS_kind]; exact hky _ _ hk

/-- **An encoding at the types of elements `Te` is one at `Te'`** where `Te'` has those of `Te`, for
expressions without quantifiers and lambdas. -/
theorem Encodes.mono_te {N : Names} {S : Sig} {Te Te' : Nat → Ty → Prop} (h : ∀ i T, Te i T → Te' i T)
    (hky : ∀ k t, S.keyTy Te k t → S.keyTy Te' k t)
    {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te cl Γ e e' k u) (hq : anyE isQ (fun _ => false) e = false)
    (hl : anyE isLam (fun _ => false) e = false) : Encodes N S Te' cl Γ e e' k u := by
  have := Encodes.subst (KSub.idS_fits h hky) true (fun _ => ⟨fun k hk => by rw [KSub.idS_kind]; exact hk,
    fun f is hf => by simpa [KSub.idS] using hf⟩) (fun h => by cases h) he ⟨.inr hq, .inr hl⟩
    (Γ' := Γ) fun x => by cases Γ x <;> simp [KSub.idS_kind]
  simpa [KSub.idS_kind] using this

end Inox.Encoded
