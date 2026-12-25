/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Input
public import Inox.BagInput.Typed
public import Inox.KeyBase
public import Inox.ValueCount
public import Inox.BagInput.CtorKeys
import all Inox.Semantics

@[expose] public section

/-!
# The checks that give the comparison of maps of each kind its equivalence

`keysCheck C R0` checks what `KeysBase` asks of the coverage and the input: the first-order elements of
the coverage are of first-order kinds and of `KTyF` at their kinds and erased types (`ktyFB`), every sort
of the input has a constructor (`sortsInhabitedB`), and the constructors of the first-order sorts have
fields of the kinds of those of the input (`ctorKeysCheck`). `keysBase_of` then gives
`KeysBase` at the erased types `tfOf C`: those of the elements of the coverage that the check accepts,
and a type parameter, which the input doesn't count, at the others.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Bags Inox.Input Inox.Joined

/-- The sorts without functions in them: those of no constructor of the signature, and those that
`foSorts` keeps. Only these may be in the elements of bags, whose equality is undefined on
functions; the other sorts may have fields of function types. -/
def foOf (S : CSig) (s : Id) : Bool :=
  !S.allCtors.any (fun e => e.2.1 == s) || (foSorts S).contains s

/-- The erased types of the first-order elements of the coverage, the elements that `ktyFB` knows. -/
def keyElemTyAt (C : Coverage) (i : Nat) : Option Ty :=
  if C.sig.sig.foElem i then some (erase (elemTy C.elems i)) else none

/-- Whether the element `i` of the coverage is of a first-order kind (`foOf`), and of `KTyF` at its kind,
at its erased type. -/
def keyElemOk (C : Coverage) (i : Nat) : Bool :=
  decide (i < C.sig.elems.length) && foKind (foOf C.sig) (elemKindAt C.sig i) &&
    ktyFB C.sig.arity C.sig.paramKind (keyElemTyAt C) (elemKindAt C.sig i) (erase (elemTy C.elems i))

/-- The erased types of the elements for the comparison of maps: those of `keyElemOk`, and a type
parameter at the others. -/
def tfOf (C : Coverage) (i : Nat) : Ty :=
  if keyElemOk C i then erase (elemTy C.elems i) else .TypeParameter ""

/-- The checks of `KeysBase`. -/
def keysCheck (C : Coverage) (R0 : InputRead) : Bool :=
  (List.range C.sig.elems.length).all (fun i => !C.sig.sig.foElem i || keyElemOk C i) &&
    ValueCount.sortsInhabitedB R0.sorts R0.ctors && ctorKeysCheck C.sig R0.ctors R0.sorts (foMax C.sig)

section
variable {C : Coverage} {R0 : InputRead} (hk : keysCheck C R0 = true)
include hk

theorem keyElemOk_fo {i : Nat} (hf : C.sig.sig.foElem i = true) : keyElemOk C i = true := by
  simp only [keysCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
  have hi : i < C.sig.elems.length := by
    simp only [CSig.sig, Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1
  simpa [hf] using hk.1.1 i hi

theorem keyElemTyAt_tfOf : ∀ i u, keyElemTyAt C i = some u → tfOf C i = u := by
  intro i u h
  simp only [keyElemTyAt] at h
  split at h
  · next hf => cases h; simp only [tfOf, keyElemOk_fo hk hf, ↓reduceIte]
  · cases h

/-- **`KeysBase` from the checks**, for the signature of the coverage and its kinds of elements. -/
theorem keysBase_of (hA : C.sig.sig.fo (foOf C.sig))
    (hE : ∀ i, C.sig.sig.elemKind i = .elem i ∨ C.sig.sig.elemKind i = elemKindAt C.sig i) :
    KeysBase R0.program (elemTy C.elems) C.sig.sig (elemKindAt C.sig) C.sig.arity C.sig.sig.foElem
      (tfOf C) := by
  have hok : ∀ i, keyElemOk C i = true →
      KTyF C.sig.arity C.sig.paramKind (tfOf C) (elemKindAt C.sig i) (tfOf C i) := fun i h => by
    have h' := h
    simp only [keyElemOk, Bool.and_eq_true] at h'
    simp only [tfOf, h, ↓reduceIte]
    exact ktyFB_sound (keyElemTyAt_tfOf hk) h'.2
  have hk' := hk
  simp only [keysCheck, Bool.and_eq_true] at hk'
  have hTF : ∀ i, erase (tfOf C i) = tfOf C i := fun i => by
    simp only [tfOf]; split
    · exact erase_erase _
    · rfl
  refine ⟨{ keys := C.sig.keysK, tys := fun i hf => ?_, elems := fun i hf _ => ?_,
             ctors := ctorKeysCheck_ctors_fo hk'.2 hTF rfl rfl,
             pctors := ctorKeysCheck_pctors_fo hk'.2 hTF rfl rfl },
    ValueCount.sortsInhabitedB_sound hk'.1.2, hTF, fun i => ?_⟩
  · simp only [tfOf, keyElemOk_fo hk hf, ↓reduceIte]
  · rcases hE i with h | h
    · rw [h]; exact .elem i
    · rw [h]; exact hok i (keyElemOk_fo hk hf)
  · cases h : keyElemOk C i
    · refine .inr fun j => ?_
      simp only [tfOf, h, Bool.false_eq_true, ↓reduceIte]
      rw [count_upto.eq_def]
    · refine .inl ⟨⟨_, hA, ?_⟩, hok i h⟩
      simp only [keyElemOk, Bool.and_eq_true] at h; exact h.1.2

end

end Inox.BagInput
