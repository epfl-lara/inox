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

end Inox.Joined
