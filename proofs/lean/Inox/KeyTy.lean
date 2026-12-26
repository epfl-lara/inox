/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded

@[expose] public section

/-! # The types of the keys of maps that the checks accept (`keyTyOk`)

See `Inox.KeyTypes` for what they give.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

/-- The type of the keys of the kind `k`, where the kind decides it: the integers, the Booleans and
the primitive types but the floating-point numbers. -/
def keyTyOf : Kind → Option Ty
  | .int => some .IntegerType
  | .bool => some .BooleanType
  | .prim .unit => some .UnitType
  | .prim .char => some .CharType
  | .prim .real => some .RealType
  | .prim .string => some .StringType
  | .prim (.bv sg w) => some (.BVType sg w)
  | .prim .rm => some .RoundingModeType
  | _ => none

/-- Whether `t` is the base type `u`. -/
def isBaseTy (u t : Ty) : Bool :=
  match u, t with
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .UnitType, .UnitType
  | .CharType, .CharType | .RealType, .RealType | .StringType, .StringType
  | .RoundingModeType, .RoundingModeType => true
  | .BVType sg w, .BVType sg' w' => sg == sg' && w == w'
  | _, _ => false

mutual
/-- Types that every program counts as infinite, without type parameters: those with integers, reals
or strings in a tuple, a set, or a map. -/
def keyInfTy : Ty → Bool
  | .IntegerType | .RealType | .StringType => true
  | .RefinementType _ t _ => keyInfTy t
  | .TupleType ts => keyInfTys ts
  | .SetType t => keyInfTy t
  | .MapType k v => keyInfTy k || keyInfTy v
  | _ => false
def keyInfTys : List Ty → Bool
  | [] => false
  | t :: ts => keyInfTy t || keyInfTys ts
end

/-- The kinds that substitutions of elements keep (`KSub.kind`), up to their elements: all but
those of elements and of other type parameters. -/
def fixedKind : Kind → Bool
  | .elem _ | .other _ => false
  | _ => true

/-- The type that the kind `k` decides (`keyTyOf`), if it decides one, or else a type that every
program counts as infinite (`keyInfTy`). -/
def keyTyIn (k : Kind) (t : Ty) : Bool :=
  match keyTyOf k with
  | some u => isBaseTy u (erase t)
  | none => keyInfTy t

/-- The types of the keys of maps of the kind `k` that the checks accept: those of `keyTyIn`, at the
kinds that substitutions keep (`fixedKind`), so that substitutions keep them. The maps of each kind
then compare with an equivalence (`keyTyOk_maps`, in `Inox.KeyTypes`). -/
def keyTyOk (k : Kind) (t : Ty) : Bool := fixedKind k && keyTyIn k t

/-- The written types of keys that the encoder takes, whatever their kinds: the base types but the
floating-point numbers, and the types that every program counts as infinite (`keyInfTy`). Their kinds then
accept them (`keyTyOkT_kind`, in `Inox.KeySubst`). -/
def keyTyOkT (t : Ty) : Bool :=
  match erase t with
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .RoundingModeType => true
  | _ => keyInfTy t

/-- The types of the keys of the signature are those of `keyTyOk`. -/
def KeysOk (S : Sig) : Prop := ∀ Te k t, S.keyTy Te k t ↔ keyTyOk k t = true

theorem isBaseTy_eq {u t : Ty} (h : isBaseTy u t = true) : t = u := by
  unfold isBaseTy at h
  split at h <;> first | rfl | cases h |
    (simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)

theorem isBaseTy_self {k : Kind} {u : Ty} (h : keyTyOf k = some u) : isBaseTy u u = true := by
  unfold keyTyOf at h
  split at h <;> cases h <;> simp [isBaseTy]

mutual
theorem keyInfTy_erase : ∀ {t : Ty}, keyInfTy t = true → keyInfTy (erase t) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => rfl
  | .RefinementType _ t _, h => by simp only [keyInfTy, erase] at h ⊢; exact keyInfTy_erase h
  | .TupleType ts, h => by simp only [keyInfTy, erase] at h ⊢; exact keyInfTys_erase h
  | .SetType t, h => by simp only [keyInfTy, erase] at h ⊢; exact keyInfTy_erase h
  | .MapType k v, h => by
    simp only [keyInfTy, erase, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_erase keyInfTy_erase
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyInfTy] at h
theorem keyInfTys_erase : ∀ {ts : List Ty}, keyInfTys ts = true → keyInfTys (erase_all ts) = true
  | [], h => by simp [keyInfTys] at h
  | t :: ts, h => by
    simp only [keyInfTys, erase_all, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_erase keyInfTys_erase
end

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

mutual
theorem keyInfTy_resolve : ∀ {t : Ty}, keyInfTy t = true → keyInfTy (O.resolve tys t) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => by rw [hO.resolve]; rfl
  | .RefinementType _ t _, h => by
    rw [hO.resolve]; simp only [keyInfTy] at h ⊢; exact keyInfTy_resolve h
  | .TupleType ts, h => by
    rw [hO.resolve]; simp only [keyInfTy] at h ⊢; exact keyInfTys_resolve h
  | .SetType t, h => by rw [hO.resolve]; simp only [keyInfTy] at h ⊢; exact keyInfTy_resolve h
  | .MapType k v, h => by
    rw [hO.resolve]; simp only [keyInfTy, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_resolve keyInfTy_resolve
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyInfTy] at h
theorem keyInfTys_resolve : ∀ {ts : List Ty}, keyInfTys ts = true →
    keyInfTys (O.resolve_all tys ts) = true
  | [], h => by simp [keyInfTys] at h
  | t :: ts, h => by
    rw [hO.resolve_all]; simp only [keyInfTys, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_resolve keyInfTys_resolve
end

/-- The base type of a type is kept by `resolve`, once erased. -/
theorem base_resolve {u : Ty} (hu : isBaseTy u u = true) :
    ∀ {t : Ty}, erase t = u → erase (O.resolve tys t) = u
  | .RefinementType x t p, h => by
    rw [hO.resolve]; simp only [erase] at h ⊢; exact base_resolve hu h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .RoundingModeType, h | .FPType _ _, h => by
    rw [hO.resolve]; exact h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by
    subst h; simp [erase, isBaseTy] at hu

/-- The types of keys are kept by what environments make of them. -/
theorem keyTyOk_at {k : Kind} {t : Ty} (h : keyTyOk k t = true) :
    keyTyOk k (erase (O.resolve tys t)) = true := by
  unfold keyTyOk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  replace h := h.2
  unfold keyTyIn at h ⊢
  split at h
  · rename_i u hu
    rw [erase_erase, base_resolve hO tys (isBaseTy_self hu) (isBaseTy_eq h)]
    exact isBaseTy_self hu
  · exact keyInfTy_erase (keyInfTy_resolve hO tys h)
end

theorem KeysOk.at {S : Sig} (hS : KeysOk S) {O : Oracle} (hO : O.Sound) (N : Names) (T0 : Nat → Ty) :
    KeyAt O N S T0 := fun _ _ _ _ h tys _ _ =>
  (hS _ _ _).2 (keyTyOk_at hO tys ((hS _ _ _).1 h))

/-- The flat types but the floating-point numbers are the types of keys of their kinds. -/
theorem keyTyOk_pure (κ : Kind) : ∀ {k : Ty}, FlatTy k → flatKey k = true →
    keyTyOk (pureKind κ k) (erase k) = true
  | _, .int, _ | _, .bool, _ => rfl
  | _, .prim h, hk => by
    cases h <;> simp_all [flatKey, erase, pureKind, keyTyOk, keyTyIn, fixedKind, keyTyOf, isBaseTy]
  | _, .refine h, hk => by
    simp only [pureKind, erase]
    exact keyTyOk_pure κ h (by simpa only [flatKey, erase] using hk)

theorem KeysOk.pure {S : Sig} (hS : KeysOk S) (T0 : Nat → Ty) : KeyPure S T0 := fun _ hk hf =>
  (hS _ _ _).2 (keyTyOk_pure _ hk hf)

end Inox.Encoded
