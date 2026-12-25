/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagStages
public import Inox.KeyTyped
import all Inox.Semantics

@[expose] public section

/-!
# The maps of each kind compare with an equivalence, at every stage of the elements

`KeysBase` gathers what the comparison of maps asks of the signature and the input program: the types
of keys are those of `KTy` (`KindsTyped`), every sort of the input has a constructor, and the type of
each element is of the kind of its values or counted as infinite. The values of the elements of each
stage are then of their types (`KeysBase.stage_typed`), and the maps of each first-order kind compare
with an equivalence at each stage (`KeysBase.maps`) and for the elements of every stage
(`KeysBase.mapsElems`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- What the comparison of the maps of each kind asks of the signature `S` and the input `Ps`, where the
elements `i` are of the kinds `κ i` and of the types `T0 i`. The erased types `TF` are those of the
elements that key types may hold (`kf`), of first-order kinds, and may be types that the input doesn't count (such as type
parameters) for the others. -/
def KeysBase (Ps : Program) (T0 : Nat → Ty) (S : Sig) (κ : Nat → Kind) (ar : Id → Option Nat)
    (kf : Nat → Bool) (TF : Nat → Ty) : Prop :=
  match Ps with
  | .Program _ cs ss _ _ _ => KindsTyped ss cs T0 TF S ar kf ∧ ValueCount.SortsInhabited ss cs ∧
      (∀ i, erase (TF i) = TF i) ∧
      ∀ i, (∃ A, S.fo A ∧ foKind A (κ i) = true) ∧ KTyF ar S.paramKind TF (κ i) (TF i) ∨
        ∀ j, count_upto ss cs j 1 (TF i) = none

/-- The values of the elements that `R` relates are of their types, where the input `Ps` counts these as
finite. -/
def ElemsTyped (Ps : Program) (TF : Nat → Ty) (R : Nat → Value → Value → Prop) : Prop :=
  match Ps with
  | .Program _ cs ss _ _ _ => ∀ i v v', R i v v' → ∀ j m, count_upto ss cs j 1 (TF i) = some m →
      ValueCount.Typed ss cs (TF i) v

section
variable {O : Oracle} {N : Names} {T0 : Nat → Ty} {S : Sig} {κ : Nat → Kind} {ar : Id → Option Nat} {kf : Nat → Bool}
  {TF : Nat → Ty}

/-- The values of the elements of each stage are of their types, where the input counts these as
finite. -/
theorem KeysBase.stage_typed {fs cs ss is fe ft} {P : Program}
    (h : KeysBase (.Program fs cs ss is fe ft) T0 S κ ar kf TF) : ∀ n i v v',
    stage O (.Program fs cs ss is fe ft) P N T0 S κ n i v v' → ∀ j m,
      count_upto ss cs j 1 (TF i) = some m → ValueCount.Typed ss cs (TF i) v
  | 0, _, _, _, hs, _, _, _ => hs.elim
  | n + 1, i, v, v', hs, j, m, hm => by
    rcases h.2.2.2 i with hk | hk
    · obtain ⟨⟨A, hA, hf⟩, hk⟩ := hk
      exact rel_typed h.1 (KeysBase.stage_typed h n) hA hs hf hk (h.2.2.1 i) hm
    · rw [hk j] at hm; cases hm

/-- The maps of each first-order kind compare with an equivalence, where the values of the elements are
of their types. -/
theorem KeysBase.maps (hO : O.Sound) {Ps P : Program} (h : KeysBase Ps T0 S κ ar kf TF)
    {R : Nat → Value → Value → Prop} (hR : ElemsTyped Ps TF R) :
    KeyMaps O Ps P N R (fun _ => veq O Ps) T0 S := by
  cases Ps with
  | Program fs cs ss is fe ft =>
    obtain ⟨hK, hS, -⟩ := h
    exact KeysK.maps hK.keys hK.tys (fun i hf hk => hK.elems i hf hk) (KindsTyped.bound hK hR hO hS)

/-- The maps of each first-order kind compare with an equivalence at each stage. -/
theorem KeysBase.mapsStage (hO : O.Sound) {Ps P : Program} (h : KeysBase Ps T0 S κ ar kf TF) (n : Nat) :
    KeyMaps O Ps P N (stage O Ps P N T0 S κ n) (fun _ => veq O Ps) T0 S := by
  cases Ps with
  | Program fs cs ss is fe ft => exact KeysBase.maps hO h (KeysBase.stage_typed h n)

/-- The maps of each first-order kind compare with an equivalence for the elements of every stage. -/
theorem KeysBase.mapsElems (hO : O.Sound) {Ps P : Program} (h : KeysBase Ps T0 S κ ar kf TF) :
    KeyMaps O Ps P N (elems O Ps P N T0 S κ) (fun _ => veq O Ps) T0 S := by
  cases Ps with
  | Program fs cs ss is fe ft =>
    exact KeysBase.maps hO h fun i v v' ⟨n, hs⟩ => KeysBase.stage_typed h n i v v' hs

theorem KeysBase.at {Ps : Program} (h : KeysBase Ps T0 S κ ar kf TF) (hO : O.Sound) : KeyAt O N S T0 := by
  cases Ps with
  | Program => exact h.1.keys.at hO N T0

theorem KeysBase.pure {Ps : Program} (h : KeysBase Ps T0 S κ ar kf TF) : KeyPure S T0 := by
  cases Ps with
  | Program => exact h.1.keys.pure T0

end

end Inox.Encoded
