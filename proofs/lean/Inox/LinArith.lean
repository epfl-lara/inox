/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Extend
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Comparisons of linear terms that differ by a constant

`cmpL` decides a comparison of two terms of integers or reals, such as `x + 1 <= x`, where the other
terms that they are made of cancel out (`lin`), so that they differ by a number that is known.
-/

namespace Inox.LinArith

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

/-- A sum of multiples of terms, and of a number. -/
abbrev Lin := List (SmtTerm × ℚ) × ℚ

/-- `l`, and `c` times `t`. -/
def addTerm (t : SmtTerm) (c : ℚ) : List (SmtTerm × ℚ) → List (SmtTerm × ℚ)
  | [] => if c = 0 then [] else [(t, c)]
  | (u, d) :: l => if smtBEq.beq t u then (if c + d = 0 then l else (u, c + d) :: l) else
      (u, d) :: addTerm t c l

/-- `c` times `a`, and `b`. -/
def addMul (c : ℚ) (a b : Lin) : Lin :=
  (a.1.foldr (fun p l => addTerm p.1 (c * p.2) l) b.1, c * a.2 + b.2)

/-- The term as a sum of multiples of terms. -/
def lin (t : SmtTerm) : Lin :=
  match t with
  | .Numeral n => ([], (n : ℚ))
  | .Rational q => ([], q)
  | .to_real a => lin a
  | .uneg a => addMul (-1) (lin a) ([], 0)
  | .plus a b => addMul 1 (lin a) (lin b)
  | .neg a b => addMul (-1) (lin b) (lin a)
  | .mult a b => match lin a, lin b with
    | ([], c), l => addMul c l ([], 0)
    | l, ([], c) => addMul c l ([], 0)
    | _, _ => ([(t, 1)], 0)
  | t => ([(t, 1)], 0)

/-- The number that a value is, `0` for one that is none. -/
noncomputable def numV : SmtValue → ℝ
  | .Numeral n => (n : ℝ)
  | .Real r => r
  | _ => 0

/-- The value of a sum of multiples of terms. -/
noncomputable def valL (M : SmtModel) (l : List (SmtTerm × ℚ)) : ℝ :=
  (l.map fun p => (p.2 : ℝ) * numV (__smtx_model_eval M p.1)).sum

/-- The value of `lin`. -/
noncomputable def valN (M : SmtModel) (l : Lin) : ℝ := valL M l.1 + l.2

theorem valL_addTerm (M : SmtModel) (t : SmtTerm) (c : ℚ) : ∀ l : List (SmtTerm × ℚ),
    valL M (addTerm t c l) = c * numV (__smtx_model_eval M t) + valL M l
  | [] => by
    unfold addTerm
    split
    · next h => simp [valL, h]
    · simp [valL]
  | (u, d) :: l => by
    unfold addTerm
    split
    · next h =>
      cases (smtBEq_iff _ _).mp h
      split
      · next h =>
        have h : (c : ℝ) + d = 0 := by exact_mod_cast h
        simp only [valL, List.map_cons, List.sum_cons]
        rw [← add_assoc, ← add_mul, h, zero_mul, zero_add]
      · simp only [valL, List.map_cons, List.sum_cons]
        push_cast
        ring
    · have ih := valL_addTerm M t c l
      simp only [valL, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring

theorem valN_addMul (M : SmtModel) (c : ℚ) (a b : Lin) :
    valN M (addMul c a b) = c * valN M a + valN M b := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  simp only [valN, addMul]
  have : valL M (a.foldr (fun p l => addTerm p.1 (c * p.2) l) b) = c * valL M a + valL M b := by
    induction a with
    | nil => simp [valL]
    | cons p a ih =>
      rw [List.foldr_cons, valL_addTerm, ih]
      simp only [valL, List.map_cons, List.sum_cons]
      push_cast
      ring
  rw [this]
  push_cast
  ring

/-- The value is a number. -/
def IsNum (v : SmtValue) : Prop := (∃ n, v = .Numeral n) ∨ ∃ r, v = .Real r

theorem valN_atom (M : SmtModel) (t : SmtTerm) :
    valN M ([(t, 1)], 0) = numV (__smtx_model_eval M t) := by
  simp [valN, valL]

/-- The value of a term that is a number is that of `lin`. -/
theorem lin_ok {M : SmtModel} : ∀ (t : SmtTerm), IsNum (__smtx_model_eval M t) →
    valN M (lin t) = numV (__smtx_model_eval M t) := by
  intro t
  fun_induction lin t with
  | case1 n => intro _; simp [valN, valL, numV, __smtx_model_eval]
  | case2 q => intro _; simp [valN, valL, numV, __smtx_model_eval, native_rat_to_real]
  | case3 a ih =>
    intro h
    rw [__smtx_model_eval] at h ⊢
    cases hv : __smtx_model_eval M a <;> rw [hv] at h ih <;>
      simp only [IsNum, __smtx_model_eval_to_real, reduceCtorEq, exists_false, or_false] at h
    rw [ih (.inl ⟨_, rfl⟩)]
    simp [__smtx_model_eval_to_real, numV, native_int_to_real]
  | case4 a ih =>
    intro h
    rw [__smtx_model_eval] at h ⊢
    cases hv : __smtx_model_eval M a <;> rw [hv] at h ih <;>
      simp only [IsNum, __smtx_model_eval_uneg, reduceCtorEq, exists_false, or_false] at h
    all_goals
      rw [valN_addMul, ih (by simp [IsNum])]
      simp [valN, valL, numV, __smtx_model_eval_uneg, native_zneg, native_rneg]
  | case5 a b iha ihb =>
    intro h
    rw [__smtx_model_eval] at h ⊢
    cases hv : __smtx_model_eval M a <;> cases hw : __smtx_model_eval M b <;> rw [hv, hw] at h <;>
      rw [hv] at iha <;> rw [hw] at ihb <;>
      simp only [IsNum, __smtx_model_eval_plus, reduceCtorEq, exists_false, or_false] at h
    all_goals
      rw [valN_addMul, iha (by simp [IsNum]), ihb (by simp [IsNum])]
      simp [numV, __smtx_model_eval_plus, native_zplus, native_rplus]
  | case6 a b ihb iha =>
    intro h
    rw [__smtx_model_eval] at h ⊢
    cases hv : __smtx_model_eval M a <;> cases hw : __smtx_model_eval M b <;> rw [hv, hw] at h <;>
      rw [hv] at iha <;> rw [hw] at ihb <;>
      simp only [IsNum, __smtx_model_eval__, reduceCtorEq, exists_false, or_false] at h
    all_goals
      rw [valN_addMul, iha (by simp [IsNum]), ihb (by simp [IsNum])]
      simp [numV, __smtx_model_eval__, native_zplus, native_rplus, native_zneg, native_rneg]
      ring
  | case7 a b c hc iha ihb =>
    intro h
    rw [__smtx_model_eval] at h ⊢
    cases hv : __smtx_model_eval M a <;> cases hw : __smtx_model_eval M b <;> rw [hv, hw] at h <;>
      rw [hv] at iha <;> rw [hw] at ihb <;>
      simp only [IsNum, __smtx_model_eval_mult, reduceCtorEq, exists_false, or_false] at h
    all_goals
      have ha := iha (by simp [IsNum])
      have hb := ihb (by simp [IsNum])
      rw [hc] at ha
      rw [valN_addMul, hb]
      simp [valN, valL, numV] at ha
      simp [valN, valL, numV, __smtx_model_eval_mult, native_zmult, native_rmult, ha]
  | case8 a b c hc _ iha ihb =>
    intro h
    rw [__smtx_model_eval] at h ⊢
    cases hv : __smtx_model_eval M a <;> cases hw : __smtx_model_eval M b <;> rw [hv, hw] at h <;>
      rw [hv] at iha <;> rw [hw] at ihb <;>
      simp only [IsNum, __smtx_model_eval_mult, reduceCtorEq, exists_false, or_false] at h
    all_goals
      have ha := iha (by simp [IsNum])
      have hb := ihb (by simp [IsNum])
      rw [hc] at hb
      rw [valN_addMul, ha]
      simp [valN, valL, numV] at hb
      simp [valN, valL, numV, __smtx_model_eval_mult, native_zmult, native_rmult, hb, mul_comm]
  | case9 => intro _; exact valN_atom M _
  | case10 => intro _; exact valN_atom M _

/-- The term is made of others by arithmetic. -/
def isArith : SmtTerm → Bool
  | .plus _ _ | .neg _ _ | .mult _ _ | .uneg _ | .to_real _ => true
  | _ => false

/-- The number that `x` is more than `y`, where the terms that they are made of cancel out. -/
def diffL (x y : SmtTerm) : Option ℚ :=
  if (isArith x || isArith y) && decide (__smtx_typeof (.lt x y) = .Bool) then
    match addMul (-1) (lin y) (lin x) with
    | ([], c) => some c
    | _ => none
  else none

/-- `diffL`, which reads the types of the terms only where what they are made of cancels out. -/
def diffLazy (x y : SmtTerm) : Option ℚ :=
  if isArith x || isArith y then
    match addMul (-1) (lin y) (lin x) with
    | ([], c) => if decide (__smtx_typeof (.lt x y) = .Bool) then some c else none
    | _ => none
  else none

@[csimp] theorem diffL_eq_lazy : @diffL = @diffLazy := by
  funext x y
  unfold diffL diffLazy
  cases isArith x || isArith y <;> cases decide (__smtx_typeof (.lt x y) = .Bool) <;> simp
  split <;> rfl

/-- Two values that are compared are integers, or reals, that differ by the number of `diffL`. -/
theorem diffL_ok (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {x y : SmtTerm} {c : ℚ}
    (h : diffL x y = some c) :
    (∃ m n : native_Int, __smtx_model_eval M x = .Numeral m ∧ __smtx_model_eval M y = .Numeral n ∧
      (m : ℝ) - n = c) ∨
    ∃ m n : native_Real, __smtx_model_eval M x = .Real m ∧ __smtx_model_eval M y = .Real n ∧
      m - n = c := by
  unfold diffL at h
  split at h
  swap
  · cases h
  next hb =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  split at h
  swap
  · cases h
  next hl =>
  cases h
  have hv := valN_addMul M (-1) (lin y) (lin x)
  rw [hl] at hv
  obtain ⟨b, hb⟩ := eval_bool hty hwf hb.2
  rw [__smtx_model_eval] at hb
  have hx := lin_ok (M := M) x
  have hy := lin_ok (M := M) y
  revert hb hx hy
  cases __smtx_model_eval M x <;> cases __smtx_model_eval M y <;> intro hb hx hy <;>
    simp only [__smtx_model_eval_lt, reduceCtorEq] at hb
  · next m n =>
    rw [hx (.inl ⟨_, rfl⟩), hy (.inl ⟨_, rfl⟩)] at hv
    refine .inl ⟨m, n, rfl, rfl, ?_⟩
    simp [valN, valL, numV] at hv
    linarith
  · next m n =>
    rw [hx (.inr ⟨_, rfl⟩), hy (.inr ⟨_, rfl⟩)] at hv
    refine .inr ⟨m, n, rfl, rfl, ?_⟩
    simp [valN, valL, numV] at hv
    linarith

/-- The value of a comparison of two terms that differ by a number that is known. -/
def cmpL : SmtTerm → Option Bool
  | .lt x y => (diffL x y).map fun c => decide (c < 0)
  | .leq x y => (diffL x y).map fun c => decide (c ≤ 0)
  | .gt x y => (diffL x y).map fun c => decide (0 < c)
  | .geq x y => (diffL x y).map fun c => decide (0 ≤ c)
  | .eq x y => (diffL x y).map fun c => decide (c = 0)
  | _ => none

theorem cmpL_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {t : SmtTerm} {b : Bool}
    (h : cmpL t = some b) : __smtx_model_eval M t = SmtValue.Boolean b := by
  unfold cmpL at h
  split at h
  case h_6 => cases h
  all_goals
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 : c < 0 ↔ (c : ℝ) < 0 := by norm_num
    have h2 : c ≤ 0 ↔ (c : ℝ) ≤ 0 := by norm_num
    have h3 : 0 < c ↔ 0 < (c : ℝ) := by norm_num
    have h4 : 0 ≤ c ↔ 0 ≤ (c : ℝ) := by norm_num
    have h5 : c = 0 ↔ (c : ℝ) = 0 := by norm_num
    rw [__smtx_model_eval]
    rcases diffL_ok hty hwf hc with ⟨m, n, hx, hy, he⟩ | ⟨m, n, hx, hy, he⟩ <;> rw [hx, hy] <;>
      simp [__smtx_model_eval_lt, __smtx_model_eval_leq, __smtx_model_eval_gt,
        __smtx_model_eval_geq, __smtx_model_eval_eq, native_veq, native_zlt, native_zleq, native_rlt,
        native_rleq, h1, h2, h3, h4, h5, ← he, sub_eq_zero]

end Inox.LinArith
