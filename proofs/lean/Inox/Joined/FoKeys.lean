/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
public import Inox.Joined.KeyCheck
import all Inox.Semantics

@[expose] public section

/-!
# Maps whose normal forms the semantics compares

`FoKeys` (`KeyTy`, `Inox/Joined/KeyTy.lean`) holds of the types whose maps have keys of a type that
the program counts as infinite (`countless`), so that the normal forms decide their equality
(`value_eq_canonD`). The checkers check `foKeys` (`Inox/Joined/KeyCheck.lean`), which implies it.
Here: the parts of a type, for proofs by induction on first-order types.
-/

namespace Inox.Joined

open Inox.Semantics

/-! The check at the parts of a type, for proofs by induction on first-order types. -/
section Parts
variable {P : Program}

/-- The fields of a constructor of a datatype of `FoKeys` are of `FoKeys` types. -/
theorem FoKeys.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : FoKeys P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeys P F :=
  KeyTy.ctorTys hF h

theorem FoKeys.tuple {Ts : List Ty} (h : FoKeys P (.TupleType Ts)) : ∀ T ∈ Ts, FoKeys P T :=
  KeyTy.tuple h

theorem FoKeys.tuple_cons {T : Ty} {Ts : List Ty} (h : FoKeys P (.TupleType (T :: Ts))) :
    FoKeys P T ∧ FoKeys P (.TupleType Ts) := KeyTy.tuple_cons h

theorem FoKeys.set {T : Ty} (h : FoKeys P (.SetType T)) : FoKeys P T := KeyTy.set h

theorem FoKeys.refine {x : Id} {T : Ty} {p : Expr} (h : FoKeys P (.RefinementType x T p)) :
    FoKeys P T := KeyTy.refine h

theorem FoKeys.countless {K V : Ty} (h : FoKeys P (.MapType K V)) : countless K = true :=
  KeyTy.countless h

theorem FoKeys.mapK {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P K := KeyTy.mapK h

theorem FoKeys.mapV {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P V := KeyTy.mapV h

/-- The types that the checkers check with `foKeys` are `FoKeys`. -/
theorem FoKeys.of_foKeys {T : Ty} (h : foKeys (pCs P) (pSs P) T = true) : FoKeys P T :=
  keyTy_of_foKeys h

/-- The type of the keys of a map of `FoKeys` counts as infinite in the program, at its stored
type too. -/
theorem FoKeys.keysInf {K V k : Ty} {ks : List Value} (h : FoKeys P (.MapType K V))
    (hs : storedOk K k ks = true) : keysInf P k = true := by
  have hkK : erase k = erase K := by
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1
  rw [keysInf_erase hkK]; exact keysInf_countless h.countless

/-- The keys of a map of `FoKeys` are those of a map of `FoKeys` to values without maps, as the
relations of keys of maps whose values need not have normal forms ask (`TRi.mapS`, `clsK`). -/
theorem FoKeys.key {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P (.MapType K .UnitType) :=
  KeyTy.map h.countless h.mapK KeyTy.unit

/-- A type that holds no map and no datatype is of `FoKeys`. -/
theorem FoKeys.prim {T : Ty} (h : match T with
    | .TupleType _ | .SetType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _
    | .SigmaType _ _ => False
    | _ => True) : FoKeys P T := by
  refine KeyTy.of_step ?_
  cases T <;> first | exact trivial | exact h.elim

end Parts

/-! The check itself, `foKeys`, at the parts of a type: for the checks that are computed, such as
the first-order leaves of `perTy` (`perFo`). -/
section PartsB
variable {P : Program}

/-- `foKeys` of a type of the program `P`. -/
abbrev FoKeysB (P : Program) (T : Ty) : Prop := foKeys (pCs P) (pSs P) T = true

theorem FoKeysB.keys {T : Ty} (h : FoKeysB P T) : FoKeys P T := FoKeys.of_foKeys h

theorem FoKeysB.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : FoKeysB P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeysB P F :=
  keyCTys_all.mp (ctorTys_keyC hF h)

theorem FoKeysB.tuple {Ts : List Ty} (h : FoKeysB P (.TupleType Ts)) : ∀ T ∈ Ts, FoKeysB P T :=
  keyCTys_all.mp (by simpa only [FoKeysB, foKeys, keyCTy] using h)

theorem FoKeysB.mapK {K V : Ty} (h : FoKeysB P (.MapType K V)) : FoKeysB P K := by
  simp only [FoKeysB, foKeys, keyCTy, Bool.and_eq_true] at h; exact h.1.2

theorem FoKeysB.mapV {K V : Ty} (h : FoKeysB P (.MapType K V)) : FoKeysB P V := by
  simp only [FoKeysB, foKeys, keyCTy, Bool.and_eq_true] at h; exact h.2

theorem FoKeysB.set {T : Ty} (h : FoKeysB P (.SetType T)) : FoKeysB P T := by
  simpa only [FoKeysB, foKeys, keyCTy] using h

theorem FoKeysB.key {K V : Ty} (h : FoKeysB P (.MapType K V)) : FoKeysB P (.MapType K .UnitType) := by
  simp only [FoKeysB, foKeys, keyCTy, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, trivial⟩

end PartsB

/-! ## `FoKeysInf`: maps whose keys satisfy `keysInf` (including infinite ADTs like `List`) -/

/-- `KeyTyInf` at the constructors and sorts of the program `P`. -/
abbrev FoKeysInf (P : Program) (T : Ty) : Prop := KeyTyInf (pCs P) (pSs P) T

section PartsInf
variable {P : Program}

theorem FoKeysInf.of_foKeys {T : Ty} (h : FoKeys P T) : FoKeysInf P T := KeyTyInf.of_keyTy h

theorem FoKeysInf.of_foKeysInf {T : Ty} (h : foKeysInf (pCs P) (pSs P) T = true) : FoKeysInf P T :=
  keyTyInf_of_foKeysInf h

theorem FoKeysInf.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : FoKeysInf P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeysInf P F :=
  KeyTyInf.ctorTys hF h

theorem FoKeysInf.tuple {Ts : List Ty} (h : FoKeysInf P (.TupleType Ts)) :
    ∀ T ∈ Ts, FoKeysInf P T := KeyTyInf.tuple h

theorem FoKeysInf.tuple_cons {T : Ty} {Ts : List Ty} (h : FoKeysInf P (.TupleType (T :: Ts))) :
    FoKeysInf P T ∧ FoKeysInf P (.TupleType Ts) := KeyTyInf.tuple_cons h

theorem FoKeysInf.set {T : Ty} (h : FoKeysInf P (.SetType T)) : FoKeysInf P T := KeyTyInf.set h

theorem FoKeysInf.refine {x : Id} {T : Ty} {p : Expr} (h : FoKeysInf P (.RefinementType x T p)) :
    FoKeysInf P T := KeyTyInf.refine h

theorem FoKeysInf.keysInf_self {K V : Ty} (h : FoKeysInf P (.MapType K V)) : keysInf P K = true := by
  have hk := KeyTyInf.keysInf h
  cases P; exact hk

theorem FoKeysInf.keysInf {K V k : Ty} {ks : List Value} (h : FoKeysInf P (.MapType K V))
    (hs : storedOk K k ks = true) : keysInf P k = true := by
  have hkK : erase k = erase K := by
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1
  rw [keysInf_erase hkK]; exact h.keysInf_self

theorem FoKeysInf.mapK {K V : Ty} (h : FoKeysInf P (.MapType K V)) : FoKeysInf P K :=
  KeyTyInf.mapK h

theorem FoKeysInf.mapV {K V : Ty} (h : FoKeysInf P (.MapType K V)) : FoKeysInf P V :=
  KeyTyInf.mapV h

theorem FoKeysInf.key {K V : Ty} (h : FoKeysInf P (.MapType K V)) :
    FoKeysInf P (.MapType K .UnitType) :=
  KeyTyInf.map (KeyTyInf.keysInf h) h.mapK KeyTyInf.unit

theorem FoKeysInf.prim {T : Ty} (h : match T with
    | .TupleType _ | .SetType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _
    | .SigmaType _ _ => False
    | _ => True) : FoKeysInf P T := by
  refine KeyTyInf.of_step ?_
  cases T <;> first | exact trivial | exact h.elim

end PartsInf

section PartsInfB
variable {P : Program}

/-- `foKeysInf` of a type of the program `P`. -/
abbrev FoKeysInfB (P : Program) (T : Ty) : Prop := foKeysInf (pCs P) (pSs P) T = true

theorem FoKeysInfB.keys {T : Ty} (h : FoKeysInfB P T) : FoKeysInf P T := FoKeysInf.of_foKeysInf h

theorem FoKeysInfB.of_foKeysB {T : Ty} (h : FoKeysB P T) : FoKeysInfB P T :=
  foKeysInf_of_foKeys h

theorem FoKeysInfB.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : FoKeysInfB P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeysInfB P F :=
  keyInfCTysTop_all.mp (ctorTys_keyInfC hF h)

theorem FoKeysInfB.tuple {Ts : List Ty} (h : FoKeysInfB P (.TupleType Ts)) :
    ∀ T ∈ Ts, FoKeysInfB P T :=
  keyInfCTysTop_all.mp (by simpa only [FoKeysInfB, foKeysInf, keyInfCTyTop] using h)

theorem FoKeysInfB.mapK {K V : Ty} (h : FoKeysInfB P (.MapType K V)) : FoKeysInfB P K := by
  simp only [FoKeysInfB, foKeysInf, keyInfCTyTop, Bool.and_eq_true] at h; exact h.1.2

theorem FoKeysInfB.mapV {K V : Ty} (h : FoKeysInfB P (.MapType K V)) : FoKeysInfB P V := by
  simp only [FoKeysInfB, foKeysInf, keyInfCTyTop, Bool.and_eq_true] at h; exact h.2

theorem FoKeysInfB.set {T : Ty} (h : FoKeysInfB P (.SetType T)) : FoKeysInfB P T := by
  simpa only [FoKeysInfB, foKeysInf, keyInfCTyTop] using h

theorem FoKeysInfB.key {K V : Ty} (h : FoKeysInfB P (.MapType K V)) :
    FoKeysInfB P (.MapType K .UnitType) := by
  simp only [FoKeysInfB, foKeysInf, keyInfCTyTop, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, trivial⟩

end PartsInfB

end Inox.Joined
