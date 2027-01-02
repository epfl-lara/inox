/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Names
public import Inox.Joined.LamsGeneric
import all Inox.Semantics

@[expose] public section

/-!
# Types with their type parameters replaced

`imgT τ T` is the type `T`, without refinements, with the types of `τ` for its type parameters. It has an equality only
where `T` does and so do the types that `T` has in the places of its type parameters (`eqTy_imgT`), and replacing type
parameters twice is replacing them once (`imgT_comp`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The type `T` with the types of `τ` for its type parameters, without refinements. -/
def imgT (τ : List (Id × Ty)) (T : Ty) : Ty := erase (esubst (fun x => τ.lookup x) T)

section
variable {ss : List ADTSort} {E : List Id} {f : Id → Option Ty}

mutual
/-- Where the image of a type has an equality, the type does, and so do the types for its type parameters. -/
theorem eqTy_of_tsubst : ∀ T : Ty, erase T = T → eqTy ss E false (erase (Inox.Local.tsubst f T)) = true →
    eqTy ss E false T = true ∧ ∀ x ∈ tyParsIn T, eqTy ss E false (erase (Inox.Local.tsubst f (.TypeParameter x))) = true
  | .TypeParameter y, _, h => ⟨by simp [eqTy], fun x hx => by
      simp only [tyParsIn, List.mem_singleton] at hx; subst hx; exact h⟩
  | .TupleType Ts, he, h => by
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [Inox.Local.tsubst, erase, eqTy] at h ⊢
    exact eqTys_of_tsubst Ts he h
  | .BagType T, he, h => by
    simp only [erase, Ty.BagType.injEq] at he
    simp only [Inox.Local.tsubst, erase, eqTy] at h ⊢
    exact eqTy_of_tsubst T he h
  | .ADTType s Ts, he, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    simp only [Inox.Local.tsubst, erase, eqTy, Bool.false_and, Bool.false_or, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := eqTys_of_tsubst Ts he h.2
    refine ⟨⟨⟨h.1.1, ?_⟩, h1⟩, h2⟩
    have := h.1.2
    unfold sortArity at this ⊢
    rwa [erase_all_len, Inox.Local.tsubsts_length] at this
  | .SetType _, _, h | .MapType _ _, _, h | .FunctionType _ _, _, h => by
    simp [Inox.Local.tsubst, erase, eqTy] at h
  | .RefinementType _ _ _, he, _ => absurd he (erase_ne_refinement _)
  | .PiType _ _, he, _ | .SigmaType _ _, he, _ => by simp [erase] at he
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _ | .StringType, _, _
  | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ => ⟨by simp [eqTy], fun x hx => by simp [tyParsIn] at hx⟩
  | .PropType, _, h => by simp [Inox.Local.tsubst, erase, eqTy] at h
theorem eqTys_of_tsubst : ∀ Ts : List Ty, erase_all Ts = Ts → eqTys ss E false (erase_all (Inox.Local.tsubsts f Ts)) = true →
    eqTys ss E false Ts = true ∧ ∀ x ∈ tyParsInL Ts, eqTy ss E false (erase (Inox.Local.tsubst f (.TypeParameter x))) = true
  | [], _, _ => ⟨by simp [eqTys], fun x hx => by simp [tyParsInL] at hx⟩
  | T :: Ts, he, h => by
    simp only [erase_all, List.cons.injEq] at he
    simp only [Inox.Local.tsubsts, erase_all, eqTys, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := eqTy_of_tsubst T he.1 h.1
    obtain ⟨h3, h4⟩ := eqTys_of_tsubst Ts he.2 h.2
    exact ⟨⟨h1, h3⟩, fun x hx => by
      simp only [tyParsInL, List.mem_append] at hx
      exact hx.elim (h2 x) (h4 x)⟩
end
end

/-- `eqTy_of_tsubst` of `imgT`. -/
theorem eqTy_imgT {ss : List ADTSort} {E : List Id} {τ : List (Id × Ty)} {T : Ty} (h : eqTy ss E false (imgT τ T) = true) :
    eqTy ss E false (erase T) = true ∧ ∀ x ∈ tyParsIn (erase T), eqTy ss E false (imgT τ (.TypeParameter x)) = true :=
  eqTy_of_tsubst (erase T) (erase_erase T) h

section
variable {s0 s f : Id → Option Ty}

mutual
theorem tsubst_comp : ∀ T : Ty, erase T = T →
    (∀ x ∈ tyParsIn T, erase (Inox.Local.tsubst s (.TypeParameter x)) =
      erase (Inox.Local.tsubst f (erase (Inox.Local.tsubst s0 (.TypeParameter x))))) →
    erase (Inox.Local.tsubst s T) = erase (Inox.Local.tsubst f (erase (Inox.Local.tsubst s0 T)))
  | .TypeParameter y, _, h => h y (by simp [tyParsIn])
  | .TupleType Ts, he, h => by
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [Inox.Local.tsubst, erase, tsubsts_comp Ts he h]
  | .SetType T, he, h => by
    simp only [erase, Ty.SetType.injEq] at he
    simp only [Inox.Local.tsubst, erase, tsubst_comp T he h]
  | .BagType T, he, h => by
    simp only [erase, Ty.BagType.injEq] at he
    simp only [Inox.Local.tsubst, erase, tsubst_comp T he h]
  | .MapType K V, he, h => by
    simp only [erase, Ty.MapType.injEq] at he
    simp only [Inox.Local.tsubst, erase, tsubst_comp K he.1 fun x hx => h x (by simp [tyParsIn, hx]),
      tsubst_comp V he.2 fun x hx => h x (by simp [tyParsIn, hx])]
  | .FunctionType Ts U, he, h => by
    simp only [erase, Ty.FunctionType.injEq] at he
    simp only [Inox.Local.tsubst, erase, tsubsts_comp Ts he.1 fun x hx => h x (by simp [tyParsIn, hx]),
      tsubst_comp U he.2 fun x hx => h x (by simp [tyParsIn, hx])]
  | .ADTType c Ts, he, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at he
    simp only [Inox.Local.tsubst, erase, tsubsts_comp Ts he h]
  | .RefinementType _ _ _, he, _ => absurd he (erase_ne_refinement _)
  | .PiType _ _, he, _ | .SigmaType _ _, he, _ => by simp [erase] at he
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _ | .StringType, _, _
  | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ | .PropType, _, _ => by
    simp [Inox.Local.tsubst, erase]
theorem tsubsts_comp : ∀ Ts : List Ty, erase_all Ts = Ts →
    (∀ x ∈ tyParsInL Ts, erase (Inox.Local.tsubst s (.TypeParameter x)) =
      erase (Inox.Local.tsubst f (erase (Inox.Local.tsubst s0 (.TypeParameter x))))) →
    erase_all (Inox.Local.tsubsts s Ts) = erase_all (Inox.Local.tsubsts f (erase_all (Inox.Local.tsubsts s0 Ts)))
  | [], _, _ => by simp [Inox.Local.tsubsts]
  | T :: Ts, he, h => by
    simp only [erase_all, List.cons.injEq] at he
    simp only [Inox.Local.tsubsts, erase_all, tsubst_comp T he.1 fun x hx => h x (by simp [tyParsInL, hx]),
      tsubsts_comp Ts he.2 fun x hx => h x (by simp [tyParsInL, hx])]
end
end

/-- `s` gives the type parameters `X` the images under `τ` of the types that `s0` gives them. -/
def RelOn (X : List Id) (τ s0 s : List (Id × Ty)) : Prop :=
  ∀ x ∈ X, erase (esubst (fun y => s.lookup y) (.TypeParameter x)) =
    imgT τ (erase (esubst (fun y => s0.lookup y) (.TypeParameter x)))

/-- Replacing type parameters twice is replacing them once. -/
theorem imgT_comp {X : List Id} {τ s0 s : List (Id × Ty)} (h : RelOn X τ s0 s) {T : Ty}
    (hT : ∀ x ∈ tyParsIn (erase T), x ∈ X) : erase (esubst (fun y => s.lookup y) T) =
      imgT τ (erase (esubst (fun y => s0.lookup y) T)) := by
  have := tsubst_comp (s := fun y => s.lookup y) (s0 := fun y => s0.lookup y) (f := fun y => τ.lookup y) (erase T)
    (erase_erase T) fun x hx => by simpa only [imgT, esubst, erase, erase_erase] using h x (hT x hx)
  simpa only [imgT, esubst, erase_erase] using this

end Inox.Joined
