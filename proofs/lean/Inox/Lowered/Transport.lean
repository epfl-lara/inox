/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.KeepsEq
import all Inox.Semantics

@[expose] public section


/-!
# The comparisons of values, read at other values in another program

`EqTo O Ps P n R` says that where the program `Ps` compares two values with the fuel `n`, `P` gives
the same answer for what `R` relates them to. The operations of the semantics that compare values,
those on sets and maps, then give the same answers too, on lists that `R` relates position by
position. The operations of a program with quotients are read so at the representatives of the values
of quotients, in a program that compares values by their constructors.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

/-- Where `Ps` compares two values, `P` gives the same answer for what `R` relates them to. -/
def EqTo (O : Oracle) (Ps P : Program) (n : Int) (R : Value → Value → Prop) : Prop :=
  ∀ (a a' b b' : Value) (r : Bool), R a a' → R b b' → O.value_eq Ps n a b = .Ok r →
    O.value_eq P n a' b' = .Ok r

variable {O : Oracle} {Ps P : Program} {n : Int} {R Rk Rw : Value → Value → Prop}

theorem contains_to (hO : O.Sound) (hR : EqTo O Ps P n R) {v v' : Value} (hv : R v v') {b : Bool} :
    ∀ {xs xs' : List Value}, Pw R xs xs' → O.set_contains Ps n xs v = .Ok b →
      O.set_contains P n xs' v' = .Ok b
  | [], [], _, h => by rw [hO.set_contains] at h ⊢; exact h
  | x :: xs, x' :: xs', ⟨hx, hs⟩, h => by
    rw [hO.set_contains] at h ⊢
    dsimp only at h ⊢
    cases e : O.value_eq Ps n x v with
    | Ok s =>
      rw [e] at h
      rw [hR _ _ _ _ _ hx hv e]
      cases s with
      | true => exact h
      | false => exact contains_to hO hR hv hs (by simpa using h)
    | Stuck | OutOfFuel => rw [e] at h; cases h

theorem subset_to (hO : O.Sound) (hR : EqTo O Ps P n R) {ys ys' : List Value} (hy : Pw R ys ys')
    {b : Bool} : ∀ {xs xs' : List Value}, Pw R xs xs' → O.subset Ps n xs ys = .Ok b →
      O.subset P n xs' ys' = .Ok b
  | [], [], _, h => by rw [hO.subset] at h ⊢; exact h
  | x :: xs, x' :: xs', ⟨hx, hs⟩, h => by
    rw [hO.subset] at h ⊢
    dsimp only at h ⊢
    cases e : O.set_contains Ps n ys x with
    | Ok s =>
      rw [e] at h
      rw [contains_to hO hR hx hy e]
      cases s with
      | true => exact subset_to hO hR hy hs (by simpa using h)
      | false => exact h
    | Stuck | OutOfFuel => rw [e] at h; cases h

theorem map_get_to (hO : O.Sound) (hR : EqTo O Ps P n Rk) {a a' d d' r : Value} (ha : Rk a a')
    (hd : Rw d d') : ∀ {xs xs' : List MapEntry}, PwE Rk Rw xs xs' → O.map_get Ps n xs a d = .Ok r →
      ∃ r', O.map_get P n xs' a' d' = .Ok r' ∧ Rw r r'
  | [], [], _, h => by rw [hO.map_get] at h ⊢; cases h; exact ⟨_, rfl, hd⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ⟨hx, hy, hs⟩, h => by
    rw [hO.map_get] at h ⊢
    dsimp only at h ⊢
    cases e : O.value_eq Ps n x a with
    | Ok s =>
      rw [e] at h
      rw [hR _ _ _ _ _ hx ha e]
      cases s with
      | true => cases h; exact ⟨_, rfl, hy⟩
      | false => exact map_get_to hO hR ha hd hs (by simpa using h)
    | Stuck | OutOfFuel => rw [e] at h; cases h

theorem same_entries_to (hO : O.Sound) (hR : EqTo O Ps P n Rk) (hW : EqTo O Ps P n Rw)
    {xs xs' ys ys' : List MapEntry} {d d' e e' : Value} (hx : PwE Rk Rw xs xs') (hd : Rw d d')
    (hy : PwE Rk Rw ys ys') (he : Rw e e') {b : Bool} : ∀ {ks ks' : List MapEntry},
      PwE Rk Rw ks ks' → O.same_entries Ps n ks xs d ys e = .Ok b →
        O.same_entries P n ks' xs' d' ys' e' = .Ok b
  | [], [], _, h => by rw [hO.same_entries] at h ⊢; exact h
  | .MapEntry k _ :: ks, .MapEntry k' _ :: ks', ⟨hk, _, hs⟩, h => by
    rw [hO.same_entries] at h ⊢
    dsimp only at h ⊢
    cases e1 : O.map_get Ps n xs k d with
    | Ok u =>
      rw [e1] at h
      obtain ⟨u', g1, ru⟩ := map_get_to hO hR hk hd hx e1
      rw [g1]
      dsimp only at h ⊢
      cases e2 : O.map_get Ps n ys k e with
      | Ok v =>
        rw [e2] at h
        obtain ⟨v', g2, rv⟩ := map_get_to hO hR hk he hy e2
        rw [g2]
        dsimp only at h ⊢
        cases e3 : O.value_eq Ps n u v with
        | Ok s =>
          rw [e3] at h
          rw [hW _ _ _ _ _ ru rv e3]
          dsimp only at h ⊢
          cases e4 : O.same_entries Ps n ks xs d ys e with
          | Ok t =>
            rw [e4] at h
            rw [same_entries_to hO hR hW hx hd hy he hs e4]
            exact h
          | Stuck | OutOfFuel => rw [e4] at h; cases h
        | Stuck | OutOfFuel => rw [e3] at h; cases h
      | Stuck | OutOfFuel => rw [e2] at h; cases h
    | Stuck | OutOfFuel => rw [e1] at h; cases h

theorem map_remove_to (hR : EqTo O Ps P n Rk) {a a' : Value} (ha : Rk a a') :
    ∀ {xs xs' ys : List MapEntry}, PwE Rk Rw xs xs' → map_remove O Ps n xs a = .Ok ys →
      ∃ ys', map_remove O P n xs' a' = .Ok ys' ∧ PwE Rk Rw ys ys'
  | [], [], _, _, h => by rw [map_remove] at h ⊢; cases h; exact ⟨_, rfl, trivial⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ys, ⟨hx, hy, hs⟩, h => by
    rw [map_remove] at h ⊢
    cases e : O.value_eq Ps n x a with
    | Ok s =>
      rw [e] at h
      rw [hR _ _ _ _ _ hx ha e]
      cases s with
      | true => simp only [dite_true] at h ⊢; exact map_remove_to hR ha hs h
      | false =>
        dsimp only at h ⊢
        cases e2 : map_remove O Ps n xs a with
        | Ok zs =>
          rw [e2] at h
          obtain ⟨zs', g, hz⟩ := map_remove_to hR ha hs e2
          rw [g]
          cases h
          exact ⟨_, rfl, hx, hy, hz⟩
        | Stuck | OutOfFuel => rw [e2] at h; cases h
    | Stuck | OutOfFuel => rw [e] at h; cases h

theorem map_put_to (hR : EqTo O Ps P n Rk) {a a' v v' : Value} (ha : Rk a a') (hv : Rw v v')
    {xs xs' ys : List MapEntry} (hx : PwE Rk Rw xs xs') (h : map_put O Ps n xs a v = .Ok ys) :
    ∃ ys', map_put O P n xs' a' v' = .Ok ys' ∧ PwE Rk Rw ys ys' := by
  unfold map_put at h ⊢
  cases e : map_remove O Ps n xs a with
  | Ok zs =>
    rw [e] at h
    obtain ⟨zs', g, hz⟩ := map_remove_to hR ha hx e
    rw [g]
    cases h
    exact ⟨_, rfl, ha, hv, hz⟩
  | Stuck | OutOfFuel => rw [e] at h; cases h

theorem map_without_to (hO : O.Sound) (hR : EqTo O Ps P n Rk) {ks ks' : List Value}
    (hk : Pw Rk ks ks') : ∀ {xs xs' ys : List MapEntry}, PwE Rk Rw xs xs' →
      map_without O Ps n xs ks = .Ok ys →
        ∃ ys', map_without O P n xs' ks' = .Ok ys' ∧ PwE Rk Rw ys ys'
  | [], [], _, _, h => by rw [map_without] at h ⊢; cases h; exact ⟨_, rfl, trivial⟩
  | .MapEntry x y :: xs, .MapEntry x' y' :: xs', ys, ⟨hx, hy, hs⟩, h => by
    rw [map_without] at h ⊢
    cases e : O.set_contains Ps n ks x with
    | Ok s =>
      rw [e] at h
      rw [contains_to hO hR hx hk e]
      dsimp only at h ⊢
      cases e2 : map_without O Ps n xs ks with
      | Ok zs =>
        rw [e2] at h
        obtain ⟨zs', g, hz⟩ := map_without_to hO hR hk hs e2
        rw [g]
        cases s with
        | true => cases h; exact ⟨_, rfl, hz⟩
        | false => cases h; exact ⟨_, rfl, hx, hy, hz⟩
      | Stuck | OutOfFuel => rw [e2] at h; cases h
    | Stuck | OutOfFuel => rw [e] at h; cases h

theorem map_take_to (hO : O.Sound) (hR : EqTo O Ps P n Rk) {xs xs' : List MapEntry} {d d' : Value}
    (hx : PwE Rk Rw xs xs') (hd : Rw d d') : ∀ {ks ks' : List Value} {acc acc' zs : List MapEntry},
      Pw Rk ks ks' → PwE Rk Rw acc acc' → map_take O Ps n acc ks xs d = .Ok zs →
        ∃ zs', map_take O P n acc' ks' xs' d' = .Ok zs' ∧ PwE Rk Rw zs zs'
  | [], [], _, _, _, _, ha, h => by rw [map_take] at h ⊢; cases h; exact ⟨_, rfl, ha⟩
  | k :: ks, k' :: ks', acc, acc', zs, ⟨hk, hs⟩, ha, h => by
    rw [map_take] at h ⊢
    cases e : O.map_get Ps n xs k d with
    | Ok v =>
      rw [e] at h
      obtain ⟨v', g, rv⟩ := map_get_to hO hR hk hd hx e
      rw [g]
      dsimp only at h ⊢
      cases e2 : map_put O Ps n acc k v with
      | Ok acc2 =>
        rw [e2] at h
        obtain ⟨acc2', g2, ra⟩ := map_put_to hR hk rv ha e2
        rw [g2]
        exact map_take_to hO hR hx hd hs ra h
      | Stuck | OutOfFuel => rw [e2] at h; cases h
    | Stuck | OutOfFuel => rw [e] at h; cases h

end Inox.Lowered
