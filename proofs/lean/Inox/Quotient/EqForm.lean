/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics

@[expose] public section

/-!
# Equalities of quotients that are formulas over the fields of their representations

The equality of a quotient whose representation is a constructor with scalar fields may be a formula
of equalities between these fields, under negations, conjunctions and disjunctions (`EqForm`), as in
`(or (and (= (a x) (a y)) (= (b x) (b y))) (and (= (a x) (b y)) (= (b x) (a y))))`. Its value at
the fields `σ` (`EqForm.eval`) depends only on which of them are equal (`EqForm.eval_congr`), so that
whether it is reflexive, symmetric and transitive is decided by its values at the labelings of its
variables by the least variable equal to each (`labelings`): `reflB`, `symmB` and `transB`, of which
`reflB_sound`, `symmB_sound` and `transB_sound` give the laws at any values.

The variables of the first representation are `0, …, k - 1` and those of the second `k, …, 2k - 1`.
-/

namespace Inox.Quotient
open Inox.Semantics

/-- A formula of equalities between variables. -/
inductive EqForm where
  | lit (b : Bool)
  | atom (i j : Nat)
  | not (a : EqForm)
  | and (a b : EqForm)
  | or (a b : EqForm)
  deriving Repr, DecidableEq, Inhabited

namespace EqForm

/-- The value of the formula where the variable `i` has the value `σ i`. -/
def eval {α : Type} [DecidableEq α] (σ : Nat → α) : EqForm → Bool
  | lit b => b
  | atom i j => decide (σ i = σ j)
  | not a => !a.eval σ
  | and a b => a.eval σ && b.eval σ
  | or a b => a.eval σ || b.eval σ

/-- The variables of the formula are below `n`. -/
def inVars (n : Nat) : EqForm → Bool
  | lit _ => true
  | atom i j => decide (i < n) && decide (j < n)
  | not a => a.inVars n
  | and a b => a.inVars n && b.inVars n
  | or a b => a.inVars n && b.inVars n

/-- The formula with the variables renamed by `f`. -/
def map (f : Nat → Nat) : EqForm → EqForm
  | lit b => lit b
  | atom i j => atom (f i) (f j)
  | not a => not (a.map f)
  | and a b => and (a.map f) (b.map f)
  | or a b => or (a.map f) (b.map f)

theorem eval_map {α : Type} [DecidableEq α] (σ : Nat → α) (f : Nat → Nat) :
    ∀ φ : EqForm, (φ.map f).eval σ = φ.eval (σ ∘ f)
  | lit _ => rfl
  | atom _ _ => rfl
  | not a => by simp only [map, eval, eval_map σ f a]
  | and a b => by simp only [map, eval, eval_map σ f a, eval_map σ f b]
  | or a b => by simp only [map, eval, eval_map σ f a, eval_map σ f b]

theorem inVars_map {n m : Nat} {f : Nat → Nat} (hf : ∀ i, i < n → f i < m) :
    ∀ {φ : EqForm}, φ.inVars n = true → (φ.map f).inVars m = true
  | lit _, _ => rfl
  | atom i j, h => by
    simp only [map, inVars, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨hf i h.1, hf j h.2⟩
  | not a, h => inVars_map hf (φ := a) h
  | and a b, h => by
    simp only [map, inVars, Bool.and_eq_true] at h ⊢
    exact ⟨inVars_map hf h.1, inVars_map hf h.2⟩
  | or a b, h => by
    simp only [map, inVars, Bool.and_eq_true] at h ⊢
    exact ⟨inVars_map hf h.1, inVars_map hf h.2⟩

/-- The value depends only on which of the variables below `n` are equal. -/
theorem eval_congr {α β : Type} [DecidableEq α] [DecidableEq β] {n : Nat} {σ : Nat → α} {τ : Nat → β}
    (h : ∀ i j, i < n → j < n → (σ i = σ j ↔ τ i = τ j)) :
    ∀ {φ : EqForm}, φ.inVars n = true → φ.eval σ = φ.eval τ
  | lit _, _ => rfl
  | atom i j, hb => by
    simp only [inVars, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [eval, h i j hb.1 hb.2]
  | not a, hb => by simp only [eval, eval_congr h (φ := a) hb]
  | and a b, hb => by
    simp only [inVars, Bool.and_eq_true] at hb
    simp only [eval, eval_congr h hb.1, eval_congr h hb.2]
  | or a b, hb => by
    simp only [inVars, Bool.and_eq_true] at hb
    simp only [eval, eval_congr h hb.1, eval_congr h hb.2]

end EqForm

/-! ## Labelings -/

/-- The lists of `n` labels where the label of each position is at most the position. -/
def labelings : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (labelings n).flatMap fun l => (List.range (n + 1)).map fun j => l ++ [j]

theorem labelings_length : ∀ {n : Nat} {l : List Nat}, l ∈ labelings n → l.length = n
  | 0, l, h => by simp [labelings] at h; subst h; rfl
  | n + 1, l, h => by
    simp only [labelings, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨l', hl', j, -, rfl⟩ := h
    simp [labelings_length hl']

/-- Every list of `n` labels where the label of each position is at most the position is one of
`labelings n`. -/
theorem mem_labelings : ∀ {n : Nat} {l : List Nat}, l.length = n →
    (∀ i (h : i < l.length), l[i] ≤ i) → l ∈ labelings n
  | 0, l, hl, _ => by simp [labelings, List.length_eq_zero_iff.mp hl]
  | n + 1, l, hl, h => by
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      have hne : l ≠ [] := by intro h; subst h; simp at hl
      exact ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
    simp only [labelings, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨l', mem_labelings hl fun i hi => ?_, a, ?_, rfl⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h l'.length (by simp)
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at this
      omega

/-- The labels of a list, `0` past its end. -/
def lab (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- The least variable from `j` on whose value is that of `i`, or `i`. -/
def leastFrom {α : Type} [DecidableEq α] (σ : Nat → α) (i j : Nat) : Nat :=
  if i ≤ j then i else if σ j = σ i then j else leastFrom σ i (j + 1)
termination_by i - j

theorem leastFrom_spec {α : Type} [DecidableEq α] (σ : Nat → α) (i : Nat) :
    ∀ j, j ≤ i → j ≤ leastFrom σ i j ∧ leastFrom σ i j ≤ i ∧ σ (leastFrom σ i j) = σ i ∧
      ∀ m, j ≤ m → m < leastFrom σ i j → σ m ≠ σ i := by
  intro j
  induction j using leastFrom.induct σ i with
  | case1 j h =>
    intro hj
    have e : leastFrom σ i j = i := by rw [leastFrom]; simp [h]
    rw [e]; exact ⟨hj, Nat.le_refl _, rfl, fun m h1 h2 => by omega⟩
  | case2 j h he =>
    intro hj
    have e : leastFrom σ i j = j := by rw [leastFrom]; simp [h, he]
    rw [e]
    exact ⟨Nat.le_refl _, hj, he, fun m h1 h2 => by omega⟩
  | case3 j h he ih =>
    intro hj
    have e : leastFrom σ i j = leastFrom σ i (j + 1) := by rw [leastFrom]; simp [h, he]
    rw [e]
    obtain ⟨a, b, c, d⟩ := ih (by omega)
    refine ⟨by omega, b, c, fun m h1 h2 => ?_⟩
    by_cases hm : m = j
    · subst hm; exact he
    · exact d m (by omega) h2

/-- The least variable whose value is that of `i`. -/
def leastEq {α : Type} [DecidableEq α] (σ : Nat → α) (i : Nat) : Nat := leastFrom σ i 0

theorem leastEq_le {α : Type} [DecidableEq α] (σ : Nat → α) (i : Nat) : leastEq σ i ≤ i :=
  (leastFrom_spec σ i 0 (Nat.zero_le _)).2.1

theorem leastEq_iff {α : Type} [DecidableEq α] (σ : Nat → α) (i j : Nat) :
    σ i = σ j ↔ leastEq σ i = leastEq σ j := by
  obtain ⟨-, -, hi, mi⟩ := leastFrom_spec σ i 0 (Nat.zero_le _)
  obtain ⟨-, -, hj, mj⟩ := leastFrom_spec σ j 0 (Nat.zero_le _)
  unfold leastEq
  constructor
  · intro h
    rcases Nat.lt_trichotomy (leastFrom σ i 0) (leastFrom σ j 0) with hl | hl | hl
    · exact absurd (hi.trans h) (mj _ (Nat.zero_le _) hl)
    · exact hl
    · exact absurd (hj.trans h.symm) (mi _ (Nat.zero_le _) hl)
  · intro h
    rw [← hi, ← hj, h]

/-- Which of the values of the variables below `n` are equal is that of one of `labelings n`. -/
theorem labelings_cover {α : Type} [DecidableEq α] (σ : Nat → α) (n : Nat) :
    ∃ l ∈ labelings n, ∀ i j, i < n → j < n → (σ i = σ j ↔ lab l i = lab l j) := by
  refine ⟨(List.range n).map (leastEq σ), mem_labelings (by simp) fun i hi => ?_, fun i j hi hj => ?_⟩
  · simp only [List.getElem_map, List.getElem_range]
    exact leastEq_le σ i
  · have e : ∀ k, k < n → lab ((List.range n).map (leastEq σ)) k = leastEq σ k := fun k hk => by
      simp [lab, List.getD_eq_getElem?_getD, hk]
    rw [e i hi, e j hj]
    exact leastEq_iff σ i j

/-! ## The laws, decided -/

/-- The variables of the second representation as those of the first. -/
def reflV (k : Nat) (i : Nat) : Nat := if i < k then i else i - k

/-- The variables of both representations swapped. -/
def swapV (k : Nat) (i : Nat) : Nat := if i < k then i + k else i - k

/-- The variables of the second and third of three representations. -/
def shiftV (k : Nat) (i : Nat) : Nat := i + k

/-- The variables of the first and third of three representations. -/
def outerV (k : Nat) (i : Nat) : Nat := if i < k then i else i + k

/-- The formula holds of a representation and itself. -/
def reflB (k : Nat) (φ : EqForm) : Bool :=
  (labelings k).all fun l => φ.eval (lab l ∘ reflV k)

/-- The formula is symmetric. -/
def symmB (k : Nat) (φ : EqForm) : Bool :=
  (labelings (2 * k)).all fun l => !φ.eval (lab l) || φ.eval (lab l ∘ swapV k)

/-- The formula is transitive. -/
def transB (k : Nat) (φ : EqForm) : Bool :=
  (labelings (3 * k)).all fun l =>
    !(φ.eval (lab l) && φ.eval (lab l ∘ shiftV k)) || φ.eval (lab l ∘ outerV k)

theorem below_comp {α : Type} [DecidableEq α] {n m : Nat} {σ : Nat → α} {τ : Nat → Nat} {f : Nat → Nat}
    (hf : ∀ i, i < n → f i < m) (h : ∀ i j, i < m → j < m → (σ i = σ j ↔ τ i = τ j)) {φ : EqForm}
    (hb : φ.inVars n = true) : φ.eval (σ ∘ f) = φ.eval (τ ∘ f) :=
  EqForm.eval_congr (fun i j hi hj => h (f i) (f j) (hf i hi) (hf j hj)) hb

theorem reflB_sound {α : Type} [DecidableEq α] {k : Nat} {φ : EqForm} (hb : φ.inVars (2 * k) = true)
    (h : reflB k φ = true) (σ : Nat → α) : φ.eval (σ ∘ reflV k) = true := by
  obtain ⟨l, hl, he⟩ := labelings_cover σ k
  rw [below_comp (m := k) (fun i hi => by unfold reflV; by_cases h : i < k <;> simp [h] <;> omega) he hb]
  exact List.all_eq_true.mp h l hl

theorem symmB_sound {α : Type} [DecidableEq α] {k : Nat} {φ : EqForm} (hb : φ.inVars (2 * k) = true)
    (h : symmB k φ = true) (σ : Nat → α) (hσ : φ.eval σ = true) : φ.eval (σ ∘ swapV k) = true := by
  obtain ⟨l, hl, he⟩ := labelings_cover σ (2 * k)
  have h1 := below_comp (f := id) (fun i hi => hi) he hb
  rw [below_comp (m := 2 * k) (fun i hi => by unfold swapV; by_cases h : i < k <;> simp [h] <;> omega) he hb]
  have := List.all_eq_true.mp h l hl
  simp only [Function.comp_id] at h1
  rw [h1] at hσ
  simpa [hσ] using this

theorem transB_sound {α : Type} [DecidableEq α] {k : Nat} {φ : EqForm} (hb : φ.inVars (2 * k) = true)
    (h : transB k φ = true) (σ : Nat → α) (h1 : φ.eval σ = true) (h2 : φ.eval (σ ∘ shiftV k) = true) :
    φ.eval (σ ∘ outerV k) = true := by
  obtain ⟨l, hl, he⟩ := labelings_cover σ (3 * k)
  have e1 := below_comp (f := id) (fun i hi => by simp only [id]; omega) he hb
  have e2 := below_comp (m := 3 * k) (f := shiftV k) (fun i hi => by unfold shiftV; omega) he hb
  rw [below_comp (m := 3 * k) (fun i hi => by unfold outerV; by_cases h : i < k <;> simp [h] <;> omega) he hb]
  have := List.all_eq_true.mp h l hl
  simp only [Function.comp_id] at e1
  rw [e1] at h1
  rw [e2] at h2
  simpa [h1, h2] using this

end Inox.Quotient
