/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# The count of the values of a type only grows more defined with its depth

`count_upto ss cs k c t` counts the values of `t`, up to `c`, unfolding the sorts of `ss` at most `k`
times along each path. Where it gives a count at the depth `k`, it gives the same count at every
greater depth (`count_upto_mono`): a greater depth only lets more of the types be counted.
-/

namespace Inox.Semantics

mutual
theorem count_upto_mono {ss : List ADTSort} {cs : List Constructor} {k k' : Int} (c : Int)
    (hk : k ≤ k') : ∀ (t : Ty) {n : Int}, count_upto ss cs k c t = some n →
      count_upto ss cs k' c t = some n
  | .TupleType ts, n, h => by
    rw [count_upto] at h ⊢
    exact count_product_mono c hk ts h
  | .SetType u, n, h => by
    rw [count_upto] at h ⊢
    cases hu : count_upto ss cs k c u with
    | none => rw [hu] at h; cases h
    | some m => rw [hu] at h; rw [count_upto_mono c hk u hu]; exact h
  | .MapType u w, n, h => by
    rw [count_upto] at h ⊢
    cases hu : count_upto ss cs k c u with
    | none => rw [hu] at h; cases h
    | some m =>
      rw [hu] at h
      rw [count_upto_mono c hk u hu]
      cases hw : count_upto ss cs k c w with
      | none => rw [hw] at h; cases h
      | some m' => rw [hw] at h; rw [count_upto_mono c hk w hw]; exact h
  | .ADTType s tps, n, h => by
    rw [count_upto] at h ⊢
    split at h
    · next tparams inv hl =>
      exact count_ctors_mono c hk s _ cs h
    · cases h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TypeParameter _, _, h | .BagType _, _, h
  | .FunctionType _ _, _, h | .RefinementType _ _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    first | (simp only [count_upto] at h ⊢; exact h) | simp [count_upto] at h
termination_by t => (k.toNat, 2, sizeOf t)

theorem count_product_mono {ss : List ADTSort} {cs : List Constructor} {k k' : Int} (c : Int)
    (hk : k ≤ k') : ∀ (ts : List Ty) {n : Int}, count_product ss cs k c ts = some n →
      count_product ss cs k' c ts = some n
  | [], n, h => by rw [count_product] at h ⊢; exact h
  | t :: rest, n, h => by
    rw [count_product] at h ⊢
    cases ht : count_upto ss cs k c t with
    | none => rw [ht] at h; cases h
    | some m =>
      rw [ht] at h
      rw [count_upto_mono c hk t ht]
      cases hr : count_product ss cs k c rest with
      | none => rw [hr] at h; cases h
      | some m' => rw [hr] at h; rw [count_product_mono c hk rest hr]; exact h
termination_by ts => (k.toNat, 2, sizeOf ts)

theorem count_ctors_mono {ss : List ADTSort} {cs : List Constructor} {k k' : Int} (c : Int)
    (hk : k ≤ k') (s : Id) (targs : List Param) : ∀ (xs : List Constructor) {n : Int},
      count_ctors ss cs k c s targs xs = some n → count_ctors ss cs k' c s targs xs = some n
  | [], n, h => by
    rw [count_ctors.eq_def] at h ⊢
    by_cases h0 : k ≤ 0
    · simp only [h0, ↓reduceDIte] at h; cases h
    have h0' : ¬k' ≤ 0 := by omega
    simp only [h0, h0', ↓reduceDIte] at h ⊢
    exact h
  | .Constructor _ s2 fs :: rest, n, h => by
    rw [count_ctors.eq_def] at h ⊢
    by_cases h0 : k ≤ 0
    · simp only [h0, ↓reduceDIte] at h; cases h
    have h0' : ¬k' ≤ 0 := by omega
    simp only [h0, h0', ↓reduceDIte] at h ⊢
    cases hr : count_ctors ss cs k c s targs rest with
    | none => rw [hr] at h; cases h
    | some m =>
      rw [hr] at h
      rw [count_ctors_mono c hk s targs rest hr]
      simp only at h ⊢
      by_cases hs : s2 = s
      · simp only [hs, ↓reduceDIte] at h ⊢
        cases hp : count_product ss cs (k - 1) c
            (erase_all (subst_types targs (param_types fs))) with
        | none => rw [hp] at h; cases h
        | some m' =>
          rw [hp] at h
          rw [count_product_mono c (by omega : k - 1 ≤ k' - 1) _ hp]
          exact h
      · simp only [hs, ↓reduceDIte] at h ⊢; exact h
termination_by xs => (k.toNat, 1, sizeOf xs)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)
end

end Inox.Semantics
