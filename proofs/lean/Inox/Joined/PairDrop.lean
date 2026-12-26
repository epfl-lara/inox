/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Equivalent
import all Inox.Semantics

@[expose] public section


/-!
# Matches of expressions without some of their binders

A match of two expressions under the binders `pre ++ rho` (`pair_expr`) gives a match under the
binders `pre` alone: the variables that `rho` binds are then free, and the match pairs them as
`rho` does (`dr_expr`).
-/

namespace Inox.PairDrop

open Inox.Semantics
open Inox.Equivalent

/-- The binders `rho` pair `x` with `y`. -/
def Bnd (rho : List IdPair) : IdPair → Prop
  | .IdPair x y => pair_var rho x y = some []

/-- Where the match `a` gives pairs, `a'` gives some, each of which is one of `a` or of `rho`. -/
def Dr (rho : List IdPair) (a a' : Option (List IdPair)) : Prop :=
  ∀ qs, a = some qs → ∃ qs', a' = some qs' ∧ ∀ q ∈ qs', q ∈ qs ∨ Bnd rho q

theorem Dr.refl {rho : List IdPair} (a : Option (List IdPair)) : Dr rho a a :=
  fun qs h => ⟨qs, h, fun _ hq => .inl hq⟩

theorem Dr.none {rho : List IdPair} {a' : Option (List IdPair)} : Dr rho none a' :=
  fun _ h => by cases h

theorem Dr.join {rho : List IdPair} {a a' b b' : Option (List IdPair)} (ha : Dr rho a a')
    (hb : Dr rho b b') : Dr rho (join_pairs a b) (join_pairs a' b') := by
  intro qs h
  obtain ⟨xs, ys, h1, h2, rfl⟩ := join_some h
  obtain ⟨xs', e1, k1⟩ := ha xs h1
  obtain ⟨ys', e2, k2⟩ := hb ys h2
  refine ⟨xs' ++ ys', by rw [e1, e2, join_some_some], fun q hq => ?_⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact (k1 q hq).imp (fun h => List.mem_append_left _ h) id
  · exact (k2 q hq).imp (fun h => List.mem_append_right _ h) id

/-- A variable match pairs nothing or the two variables. -/
theorem pair_var_cases : ∀ {rho : List IdPair} {x y : Id} {qs : List IdPair},
    pair_var rho x y = some qs → qs = [] ∨ qs = [.IdPair x y]
  | [], x, y, qs, h => by simp only [pair_var, Option.some.injEq] at h; exact .inr h.symm
  | .IdPair a b :: rho, x, y, qs, h => by
    simp only [pair_var] at h
    split at h
    · exact .inl (pairs_if_some h).2
    · split at h
      · cases h
      · exact pair_var_cases h

theorem Dr.var (rho : List IdPair) : ∀ (pre : List IdPair) (x y : Id),
    Dr rho (pair_var (pre ++ rho) x y) (pair_var pre x y)
  | [], x, y, qs, h => by
    refine ⟨[.IdPair x y], by simp [pair_var], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rcases pair_var_cases h with rfl | rfl
    · exact .inr h
    · exact .inl List.mem_cons_self
  | .IdPair a b :: pre, x, y, qs, h => by
    simp only [List.cons_append, pair_var] at h ⊢
    split
    · split at h
      · exact ⟨qs, h, fun _ hq => .inl hq⟩
      · rename_i h1 h2; exact absurd h1 h2
    · split at h
      · rename_i h1 h2; exact absurd h2 h1
      · split
        · split at h
          · cases h
          · rename_i h1 h2; exact absurd h1 h2
        · split at h
          · rename_i h1 h2; exact absurd h2 h1
          · exact Dr.var rho pre x y qs h

theorem dr_exprs {A B : List TypeBinding} {rho : List IdPair} :
    ∀ (es fs : List Expr) (pre : List IdPair),
    (∀ e ∈ es, ∀ pre f, Dr rho (pair_expr A B (pre ++ rho) e f) (pair_expr A B pre e f)) →
    Dr rho (pair_exprs A B (pre ++ rho) es fs) (pair_exprs A B pre es fs)
  | [], [], _, _ => by simp only [pair_exprs]; exact Dr.refl _
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Dr.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Dr.none
  | e :: es, f :: fs, pre, h => by
    simp only [pair_exprs]
    exact Dr.join (h e List.mem_cons_self pre f)
      (dr_exprs es fs pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem dr_entries {A B : List TypeBinding} {rho : List IdPair} :
    ∀ (es fs : List ExprPair) (pre : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ pre f, Dr rho (pair_expr A B (pre ++ rho) a f) (pair_expr A B pre a f)) ∧
      (∀ pre f, Dr rho (pair_expr A B (pre ++ rho) b f) (pair_expr A B pre b f))) →
    Dr rho (pair_entries A B (pre ++ rho) es fs) (pair_entries A B pre es fs)
  | [], [], _, _ => by simp only [pair_entries]; exact Dr.refl _
  | [], _ :: _, _, _ => by simp only [pair_entries]; exact Dr.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Dr.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, pre, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Dr.join (Dr.join (h1.1 pre c) (h1.2 pre d))
      (dr_entries es fs pre fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem dr_types {A B : List TypeBinding} {rho : List IdPair} :
    ∀ (ts us : List Ty) (pre : List IdPair),
    (∀ t ∈ ts, ∀ pre u, Dr rho (pair_type A B (pre ++ rho) t u) (pair_type A B pre t u)) →
    Dr rho (pair_types A B (pre ++ rho) ts us) (pair_types A B pre ts us)
  | [], [], _, _ => by simp only [pair_types]; exact Dr.refl _
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Dr.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Dr.none
  | t :: ts, u :: us, pre, h => by
    simp only [pair_types]
    exact Dr.join (h t List.mem_cons_self pre u)
      (dr_types ts us pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem dr_params {A B : List TypeBinding} {rho : List IdPair} :
    ∀ (ps qs : List Param) (pre : List IdPair),
    (∀ x t, Param.Param x t ∈ ps →
      ∀ pre u, Dr rho (pair_type A B (pre ++ rho) t u) (pair_type A B pre t u)) →
    Dr rho (pair_params A B (pre ++ rho) ps qs) (pair_params A B pre ps qs)
  | [], [], _, _ => by simp only [pair_params]; exact Dr.refl _
  | [], _ :: _, _, _ => by simp only [pair_params]; exact Dr.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Dr.none
  | .Param x t :: ps, .Param y u :: qs, pre, h => by
    simp only [pair_params]
    exact Dr.join (h x t List.mem_cons_self pre u)
      (dr_params ps qs (.IdPair x y :: pre) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

set_option hygiene false in
/-- One step of `dr_all`: the subterms are smaller than `s`. -/
macro "dr_auto" : tactic => `(tactic| repeat' (first
  | exact Dr.none
  | exact Dr.refl _
  | exact Dr.var _ _ _ _
  | exact ih.1 _ (by omega) _ _
  | exact ih.2 _ (by omega) _ _
  | exact ih.1 _ (by omega) (_ :: _) _
  | (rw [bind_pairs_append]; exact ih.1 _ (by omega) _ _)
  | (rw [bind_pairs_append]; exact ih.2 _ (by omega) _ _)
  | (rw [bind_pairs_seq_append]; exact ih.2 _ (by omega) _ _)
  | exact dr_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact dr_types _ _ _ fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact dr_params _ _ _ fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact dr_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩
  | apply Dr.join))

theorem dr_all (A B : List TypeBinding) (rho : List IdPair) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s →
      ∀ pre f, Dr rho (pair_expr A B (pre ++ rho) e f) (pair_expr A B pre e f)) ∧
    (∀ t : Ty, sizeOf t < s →
      ∀ pre u, Dr rho (pair_type A B (pre ++ rho) t u) (pair_type A B pre t u)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs pre f
      cases e <;> (simp at hs) <;> unfold pair_expr <;> split <;> dr_auto
    · intro t hs pre u
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht
        rw [pair_type_tp_left _ _ (pre ++ rho) pre]
        exact Dr.refl _
      have hb1 := not_bound (tys := A) (fun x h => ht ⟨x, h⟩)
      rw [pair_type_unfold, pair_type_unfold, hb1]
      simp only [Bool.false_eq_true, ite_false]
      split
      · exact Dr.refl _
      cases t <;> (simp at hs) <;>
        first | exact absurd ⟨_, rfl⟩ ht | (unfold pair_shape; split <;> dr_auto)

/-- A match of expressions under the binders `rho` gives one under none, which pairs the variables
that it pairs and those that `rho` pairs. -/
theorem dr_expr {A B : List TypeBinding} {rho qs : List IdPair} {e f : Expr}
    (h : pair_expr A B rho e f = some qs) :
    ∃ qs', pair_expr A B [] e f = some qs' ∧ ∀ q ∈ qs', q ∈ qs ∨ Bnd rho q :=
  (dr_all A B rho _).1 e (Nat.lt_succ_self _) [] f qs h

end Inox.PairDrop
