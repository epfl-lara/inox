/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FoEq
import Inox.Simplified

/-!
# Sets with the same elements

Typed sets of distinct elements, which the equality tells apart by their keys, with the same
elements have the same elements of each class (`classEq_of_members`): the arguments of function
variables of set types that are lowered to the same SMT set are related up to order.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified

/-- Lists without duplicates of the same elements, where elements of one key are one element,
are the same list once they keep only the elements of one key. -/
theorem cls_eq_of_members {κ : Int} {xs ys : List Value} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ v, v ∈ xs ↔ v ∈ ys) (hk : ∀ a ∈ xs, ∀ b ∈ xs, eqKey a = eqKey b → a = b) :
    cls κ xs = cls κ ys := by
  have hx' : (cls κ xs).Nodup := hx.filter _
  have hy' : (cls κ ys).Nodup := hy.filter _
  have hm : ∀ v, v ∈ cls κ xs ↔ v ∈ cls κ ys := fun v => by
    rw [mem_cls, mem_cls, h]
  have hone : ∀ {l : List Value}, l.Nodup → (∀ v, v ∈ l → v ∈ xs ∧ eqKey v = κ) →
      l = [] ∨ ∃ a, l = [a] := by
    intro l hl hs
    match l, hl with
    | [], _ => exact .inl rfl
    | [a], _ => exact .inr ⟨a, rfl⟩
    | a :: b :: l, hl =>
      exfalso
      have ha := hs a (by simp)
      have hb := hs b (by simp)
      have := hk a ha.1 b hb.1 (ha.2.trans hb.2.symm)
      subst this
      simp at hl
  have hsx : ∀ v, v ∈ cls κ xs → v ∈ xs ∧ eqKey v = κ := fun v hv => mem_cls.mp hv
  have hsy : ∀ v, v ∈ cls κ ys → v ∈ xs ∧ eqKey v = κ := fun v hv => by
    have := mem_cls.mp hv; exact ⟨(h v).mpr this.1, this.2⟩
  rcases hone hx' hsx with h1 | ⟨a, h1⟩ <;> rcases hone hy' hsy with h2 | ⟨b, h2⟩
  · rw [h1, h2]
  · have := (hm b).mpr (by rw [h2]; simp); rw [h1] at this; simp at this
  · have := (hm a).mp (by rw [h1]; simp); rw [h2] at this; simp at this
  · have := (hm a).mp (by rw [h1]; simp); rw [h2] at this; simp at this; rw [h1, h2, this]

/-- Sets of distinct elements, told apart by their keys, with the same elements have the same
elements of each class. -/
theorem classEq_of_members {xs ys : List Value} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ v, v ∈ xs ↔ v ∈ ys) (hk : ∀ a ∈ xs, ∀ b ∈ xs, eqKey a = eqKey b → a = b) :
    ClassEq xs ys := fun κ => by rw [cls_eq_of_members hx hy h hk]

/-- Primitive values are told apart by their keys. -/
theorem eqKey_inj_prim {a b : Value} (ha : eqPrim a = true) (hb : eqPrim b = true)
    (h : eqKey a = eqKey b) : a = b := by
  have h' := Inox.Countable.valueCode_inj h
  cases a <;> cases b <;> simp_all [eqPrim, canonD]

/-- Sets of distinct primitive elements, each related to itself, with the same elements and stored
types of one erasure are related. -/
theorem tr_set_members {O : Oracle} {P : Program} {E t t0 : Ty} {xs ys : List Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.SetType E) = true)
    (h1 : TR O P (.SetType E) (.SetV t xs) (.SetV t xs))
    (h2 : TR O P (.SetType E) (.SetV t0 ys) (.SetV t0 ys)) (ht : erase t = erase t0)
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ v, v ∈ xs ↔ v ∈ ys) (hp : ∀ v ∈ xs, eqPrim v = true) :
    TR O P (.SetType E) (.SetV t xs) (.SetV t0 ys) :=
  .perm hT (tr_valTy h1) (tr_valTy h2) (canonP_set_iff.mpr ⟨ht, classEq_of_members hx hy hm
    (fun a ha b hb => eqKey_inj_prim (hp a ha) (hp b hb))⟩)

end Inox.Joined
