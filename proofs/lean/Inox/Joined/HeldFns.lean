/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotAbs
import all Inox.Semantics

@[expose] public section

/-!
# Values that hold function values next to scalars

The values of the kinds of `clsLK` hold scalars, function values, and datatypes and tuples of these, at any depth. They are
of their kinds for any sense of the codes of the function values in them (`has_cls_code`), and as they hold no value of a
quotient but inside of function values, each represents itself (`repV_cls`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

section
variable {T : Id → List Ty → Option (Id × List LK)} {Cd0 Cd : Vals} {Dc : Id → Bool}

/-- A value of a kind of `clsLK` is of it where the function values in it, which `Q` holds of as of all parts of the
value, are of the dispatchers `dc` of the kind in the sense of `Cd`. -/
theorem has_cls_code {dc : List Id} {Q : Value → Prop}
    (hks : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → clsLKs Dc ks = true)
    (hCo : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → ∀ g ∈ codesIns dc ks, g ∈ dc)
    (hQ : ∀ vs y, Q (.TupleV vs) → y ∈ vs → Q y) (hQa : ∀ c tps vs y, Q (.ADTV c tps vs) → y ∈ vs → Q y)
    (hl : ∀ g w, Cd0.code g w → isLeaf w = true)
    (hc : ∀ g w, g ∈ dc → Cd0.code g w → Q w → Cd.code g w)
    (hd : ∀ c tps s ks vs, T c tps = some (s, ks) → Dc s = true → Cd.data (.ADTV c tps vs))
    {k : LK} {v : Value} (h : Has T Cd0 k v) :
    clsLK Dc k = true → (∀ g ∈ codesIn dc k, g ∈ dc) → (Q v ∨ ∃ vs, v = .TupleV vs ∧ ∀ y ∈ vs, Q y) → Has T Cd k v := by
  have tup : ∀ {vs : List Value}, (Q (.TupleV vs) ∨ ∃ ws, Value.TupleV vs = .TupleV ws ∧ ∀ y ∈ ws, Q y) → ∀ y ∈ vs, Q y := by
    rintro vs (h | ⟨_, ⟨⟩, h⟩)
    · exact fun y hy => hQ _ _ h hy
    · exact h
  induction h with
  | int n => exact fun _ _ _ => .int n
  | bool b => exact fun _ _ _ => .bool b
  | tupleNil => exact fun _ _ _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk hG hq
    simp only [clsLK, clsLKs, Bool.and_eq_true] at hk
    simp only [codesIn, codesIns, List.mem_append] at hG
    exact .tupleCons (ih hk.1 (fun g hg => hG g (.inl hg)) (.inl (tup hq _ (.head _))))
      (ihr (by simpa only [clsLK] using hk.2) (fun g hg => hG g (.inr (by simpa only [codesIn] using hg)))
        (.inr ⟨_, rfl, fun y hy => tup hq y (.tail _ hy)⟩))
  | data hT _ _ ih =>
    intro hk _ hq
    simp only [clsLK] at hk
    refine .data hT (ih (by simpa only [clsLK] using hks _ _ _ _ hT hk)
      (fun g hg => hCo _ _ _ _ hT hk g (by simpa only [codesIn] using hg))
      (.inr ⟨_, rfl, fun y hy => hQa _ _ _ _ (hq.resolve_right fun ⟨_, h, _⟩ => by cases h) hy⟩)) (hd _ _ _ _ _ hT hk)
  | code h =>
    intro _ hG hq
    refine .code (hc _ _ (hG _ (by simp [codesIn])) h ?_)
    rcases hq with h | ⟨vs, rfl, -⟩
    · exact h
    · exact absurd (hl _ _ h) (by simp [isLeaf])
  | _ => intro hk; simp [clsLK] at hk

/-- A value of a kind of `clsLK` represents itself, where the constructions of its datatypes do. -/
theorem repV_cls {rep : Id → List Ty → List Value → List Value}
    (hks : ∀ c tps s ks, T c tps = some (s, ks) → Dc s = true → clsLKs Dc ks = true)
    (hid : ∀ c tps s ks vs, T c tps = some (s, ks) → Dc s = true → rep c tps vs = vs)
    (hc : ∀ g w, Cd0.code g w → isLeaf w = true) {k : LK} {v : Value} (h : Has T Cd0 k v) :
    clsLK Dc k = true → ∀ {w : Value}, RepV rep v w → w = v := by
  induction h with
  | int n => exact fun _ _ h => repV_leaf h rfl
  | bool b => exact fun _ _ h => repV_leaf h rfl
  | tupleNil =>
    intro _ w h
    cases h with
    | leaf => rfl
    | tuple h => cases h; rfl
  | tupleCons _ _ ih ihr =>
    intro hk w h
    simp only [clsLK, clsLKs, Bool.and_eq_true] at hk
    cases h with
    | leaf => rfl
    | tuple h =>
      cases h with
      | cons h1 h2 =>
        rw [ih hk.1 h1, Value.TupleV.inj (ihr (by simpa only [clsLK] using hk.2) (.tuple h2))]
  | data hT _ _ ih =>
    intro hk w h
    simp only [clsLK] at hk
    cases h with
    | leaf => rfl
    | adt h =>
      rw [hid _ _ _ _ _ hT hk] at h
      rw [Value.TupleV.inj (ih (by simpa only [clsLK] using hks _ _ _ _ hT hk) (.tuple h))]
  | code h => exact fun _ _ hr => repV_leaf hr (hc _ _ h)
  | _ => intro hk; simp [clsLK] at hk

end

end Inox.Joined
