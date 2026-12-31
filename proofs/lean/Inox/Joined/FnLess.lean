/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoFnTy
public import Inox.Quotient.Bound
public import Inox.Quotient.Ground
public import Inox.InputRelTypes
public import Inox.Simplified
import all Inox.Semantics

@[expose] public section

/-!
# Types whose values hold no function

The values of a type that names no function type, and only sorts whose fields don't either, hold no
function (`noFn_nf`), at any type arguments of the sorts that hold none. A type parameter of the
program holds only generic values.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Quotient
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The types that `B` binds hold no function, and are bound in no other bindings. -/
def BindsNf (S : List Id) (B : List TypeBinding) : Prop :=
  ∀ x y u uenv, lookup_type B x = some (.TypeBinding y u uenv) → uenv = [] ∧ nfTy S u = true

mutual
theorem nfTy_resolve {S : List Id} {B : List TypeBinding} (hB : BindsNf S B) : ∀ {t : Ty}, nfTy S t = true → nfTy S (resolveT B t) = true
  | .TypeParameter x, h => by
    rw [resolveT]
    split
    · next hl =>
      obtain ⟨rfl, hu⟩ := hB _ _ _ _ hl
      rw [Inox.QEquiv.resolveT_nil]; exact hu
    · exact h
  | .TupleType ts, h => by simp only [nfTy, resolveT] at h ⊢; exact nfTys_resolve hB h
  | .SetType t, h | .BagType t, h => by simp only [nfTy, resolveT] at h ⊢; exact nfTy_resolve hB h
  | .RefinementType _ t _, h => by simp only [nfTy, resolveT] at h ⊢; exact nfTy_resolve hB h
  | .MapType t u, h => by
    simp only [nfTy, resolveT, Bool.and_eq_true] at h ⊢; exact ⟨nfTy_resolve hB h.1, nfTy_resolve hB h.2⟩
  | .ADTType s ts, h => by
    simp only [nfTy, resolveT, Bool.and_eq_true] at h ⊢; exact ⟨h.1, nfTys_resolve hB h.2⟩
  | .SigmaType ps t, h => by
    simp only [nfTy, resolveT, Bool.and_eq_true] at h ⊢; exact ⟨nfTysP_resolve hB h.1, nfTy_resolve hB h.2⟩
  | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by simp [nfTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp only [resolveT, nfTy]
theorem nfTys_resolve {S : List Id} {B : List TypeBinding} (hB : BindsNf S B) : ∀ {ts : List Ty}, nfTys S ts = true → nfTys S (resolveA B ts) = true
  | [], _ => by simp only [resolveA, nfTys]
  | t :: ts, h => by
    simp only [nfTys, resolveA, Bool.and_eq_true] at h ⊢; exact ⟨nfTy_resolve hB h.1, nfTys_resolve hB h.2⟩
theorem nfTysP_resolve {S : List Id} {B : List TypeBinding} (hB : BindsNf S B) : ∀ {ps : List Param}, nfTysP S ps = true → nfTysP S (resolveP B ps) = true
  | [], _ => by simp only [resolveP, nfTysP]
  | .Param _ t :: ps, h => by
    simp only [nfTysP, resolveP, Bool.and_eq_true] at h ⊢; exact ⟨nfTy_resolve hB h.1, nfTysP_resolve hB h.2⟩
end

/-- The sorts of `S` at type arguments that hold no function. -/
def nfAt (S : List Id) (s : Id) (θ : List Ty) : Bool := decide (s ∈ S) && nfTys S θ

mutual
theorem detB_nf {S : List Id} : ∀ {t : Ty}, nfTy S t = true → simpleT t = true → detB (nfAt S) t = true
  | .TupleType ts, h, h' => by simp only [nfTy, simpleT, detB] at h h' ⊢; exact detBs_nf h h'
  | .SetType t, h, h' | .BagType t, h, h' => by simp only [nfTy, simpleT, detB] at h h' ⊢; exact detB_nf h h'
  | .MapType t u, h, h' => by
    simp only [nfTy, simpleT, detB, Bool.and_eq_true] at h h' ⊢
    exact ⟨detB_nf h.1 h'.1, detB_nf h.2 h'.2⟩
  | .ADTType s ts, h, h' => by
    simp only [nfTy, simpleT, detB, nfAt, Bool.and_eq_true] at h h' ⊢; exact ⟨h', h⟩
  | .FunctionType _ _, h, _ | .PiType _ _, h, _ | .PropType, h, _ => by simp [nfTy] at h
  | .SigmaType _ _, _, h | .RefinementType _ _ _, _, h => by simp [simpleT] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => by simp only [detB]
theorem detBs_nf {S : List Id} : ∀ {ts : List Ty}, nfTys S ts = true → simpleA ts = true →
    detBs (nfAt S) ts = true
  | [], _, _ => rfl
  | t :: ts, h, h' => by
    simp only [nfTys, simpleA, detBs, Bool.and_eq_true] at h h' ⊢
    exact ⟨detB_nf h.1 h'.1, detBs_nf h.2 h'.2⟩
end

theorem lookup_bind_nil {S : List Id} : ∀ {xs : List Id} {θ : List Ty}, nfTys S θ = true →
    BindsNf S (bind_types xs θ []) := by
  intro xs θ h x y u uenv hl
  rcases Inox.InputNorm.lookup_bind_types (tys := []) (ids := xs) (args := θ) (x := x) with h1 | ⟨y', a, ha, h1⟩
  · rw [h1] at hl; cases hl
  · rw [h1] at hl; cases hl; exact ⟨rfl, nfTys_all.mp h _ ha⟩

/-- The values of an erased type that names no function (`nfTy`) hold none. -/
theorem noFn_nf {O : Oracle} {P : Program} {S : List Id} {q : Id → Bool} (hS : ∀ s ∈ S, sortNf q (ctors P) S s = true) {T : Ty} {v : Value}
    (h : HasE O P T v) (hT : nfTy S T = true) (hs : simpleT T = true) : NoFn v := by
  refine noFn_hasE (W := nfAt S) (fun s θ c k fs hW hc ts ht => ?_) h (detB_nf hT hs)
  simp only [nfAt, Bool.and_eq_true] at hW
  cases P with
  | Program fns cs ss is eqm ft =>
  simp only [ctors] at hS hc
  simp only [fieldTys, hc] at ht
  have hf : nfTys S (param_types fs) = true := by
    have := hS s (of_decide_eq_true hW.1)
    simp only [sortNf, Bool.and_eq_true, List.all_eq_true] at this
    simpa using this.2 _ (Inox.Simplified.lookup_ctor_mem hc).1
  split at ht
  · cases ht
    exact detBs_nf (nfTys_erase (nfTys_resolve (lookup_bind_nil hW.2) hf))
      (simple_eraseA _)
  · cases ht

end Inox.Joined
