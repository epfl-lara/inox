/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Data
public import Inox.FEval
public import Mathlib.Tactic.LinearCombination
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The grouping of sums and products of values

Sums and products of values are associative where they are defined (`plus_assoc`, `times_assoc`):
integers, bit-vectors, whose sums wrap around, and reals, which are fractions in lowest terms. These
are the facts about values that `Inox.Steps.Assoc` regroups sums with, apart from the expressions,
so that the round trip of the input (`Inox.InputEval`) uses them without the simplifier.
-/

namespace Inox.Steps.Assoc

open Inox.Semantics

section
variable {As : Asm} {O : Oracle} {P : Program} {fuel : Int} {env : Env}

theorem ratOf_eq (n d : Int) : Inox.Bridge.ratOf n d = Rat.divInt n d := by
  rw [Inox.Bridge.ratOf, Rat.divInt_eq_div]

/-- A fraction only depends on the rational number that it is. -/
theorem real_congr {n d n' d' : Int} (hd : d ≠ 0) (hd' : d' ≠ 0) (h : n * d' = n' * d) :
    real n d = real n' d' := by
  let _ : Inox.Bridge.FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  rw [Inox.Bridge.real_eq hd, Inox.Bridge.real_eq hd', ratOf_eq, ratOf_eq,
    (Rat.divInt_eq_divInt_iff hd hd').mpr h]

/-- The fraction in lowest terms is the same rational number. -/
theorem real_red {n d : Int} (hd : d ≠ 0) :
    ∃ m e, real n d = .Ok (.RealV m e) ∧ e ≠ 0 ∧ m * d = n * e := by
  let _ : Inox.Bridge.FunCodes := ⟨fun _ => 0, fun _ => rfl⟩
  refine ⟨_, _, Inox.Bridge.real_eq hd, by simp, ?_⟩
  rw [ratOf_eq]
  exact (Rat.divInt_eq_divInt_iff (by simp) hd).mp (Rat.num_divInt_den _)

theorem real_stuck {n : Int} : real n 0 = .Stuck := by simp [real]

/-- The kind of a number: an integer, a bit-vector or a real. -/
def num : Value → Nat
  | .IntV _ => 1
  | .BVV _ _ _ => 2
  | .RealV _ _ => 3
  | _ => 0

theorem plus_num {x y w : Value} (h : arith_plus x y = .Ok w) :
    num x = num y ∧ num x = num w ∧ num x ≠ 0 := by
  cases x <;> simp only [arith_plus, reduceCtorEq] at h <;> cases y <;>
    simp only [reduceCtorEq] at h
  · cases h; simp [num]
  · next n d m e =>
    by_cases hd : d * e = 0
    · rw [hd, real_stuck] at h; cases h
    · obtain ⟨_, _, hr, -⟩ := real_red (n := n * e + m * d) hd
      rw [hr] at h; cases h; simp [num]
  · split at h
    · cases h; simp [num, bv]
    · cases h

/-- Sums of integers, of reals and of bit-vectors are associative, also where they are stuck. -/
theorem plus_assoc (x y z v : Value) :
    (∃ w, arith_plus x y = .Ok w ∧ arith_plus w z = .Ok v) ↔
      ∃ w, arith_plus y z = .Ok w ∧ arith_plus x w = .Ok v := by
  by_cases hk : num x = num y ∧ num y = num z ∧ num x ≠ 0
  swap
  · constructor
    · rintro ⟨w, h1, h2⟩
      have := plus_num h1; have := plus_num h2
      omega
    · rintro ⟨w, h1, h2⟩
      have := plus_num h1; have := plus_num h2
      omega
  obtain ⟨h1, h2, h0⟩ := hk
  cases x <;> try exact absurd rfl h0
  all_goals cases y <;> try (simp only [num] at h1; omega)
  all_goals cases z <;> try (simp only [num] at h2; omega)
  · simp [arith_plus, Int.add_assoc]
  · next n d m e p q =>
    simp only [arith_plus]
    by_cases he : e = 0
    · subst he; simp [real_stuck]
    by_cases hd : d = 0
    · subst hd
      by_cases hq : q = 0
      · subst hq; simp [real_stuck]
      · obtain ⟨_, _, hr, -⟩ := real_red (n := m * q + p * e) (Int.mul_ne_zero he hq)
        simp [hr, real_stuck]
    by_cases hq : q = 0
    · subst hq
      obtain ⟨_, _, hr, -⟩ := real_red (n := n * e + m * d) (Int.mul_ne_zero hd he)
      simp [hr, real_stuck]
    obtain ⟨a, b, hr, hb, h1⟩ := real_red (n := n * e + m * d) (Int.mul_ne_zero hd he)
    obtain ⟨a', b', hr', hb', h2⟩ := real_red (n := m * q + p * e) (Int.mul_ne_zero he hq)
    simp only [hr, hr', Result.Ok.injEq, exists_eq_left']
    rw [real_congr (Int.mul_ne_zero hb hq) (Int.mul_ne_zero hd hb')]
    refine Int.eq_of_mul_eq_mul_right he ?_
    linear_combination (q * b') * h1 - (d * b) * h2
  · next s w a s' w' b s2 w2 c =>
    by_cases h1 : s = s' ∧ w = w'
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases h2 : s = s2 ∧ w = w2
      · obtain ⟨rfl, rfl⟩ := h2
        simp [arith_plus, bv, same_bv, Int.add_assoc]
      · simp [arith_plus, bv, same_bv, h2]
    · by_cases h2 : s' = s2 ∧ w' = w2
      · obtain ⟨rfl, rfl⟩ := h2
        simp [arith_plus, bv, same_bv, h1]
      · simp [arith_plus, same_bv, h1, h2]

theorem times_num {x y w : Value} (h : arith_times x y = .Ok w) :
    num x = num y ∧ num x = num w ∧ num x ≠ 0 := by
  cases x <;> simp only [arith_times, reduceCtorEq] at h <;> cases y <;>
    simp only [reduceCtorEq] at h
  · cases h; simp [num]
  · next n d m e =>
    by_cases hd : d * e = 0
    · rw [hd, real_stuck] at h; cases h
    · obtain ⟨_, _, hr, -⟩ := real_red (n := n * m) hd
      rw [hr] at h; cases h; simp [num]
  · split at h
    · cases h; simp [num, bv]
    · cases h

/-- Products of integers, of reals and of bit-vectors are associative, also where they are stuck. -/
theorem times_assoc (x y z v : Value) :
    (∃ w, arith_times x y = .Ok w ∧ arith_times w z = .Ok v) ↔
      ∃ w, arith_times y z = .Ok w ∧ arith_times x w = .Ok v := by
  by_cases hk : num x = num y ∧ num y = num z ∧ num x ≠ 0
  swap
  · constructor
    · rintro ⟨w, h1, h2⟩
      have := times_num h1; have := times_num h2
      omega
    · rintro ⟨w, h1, h2⟩
      have := times_num h1; have := times_num h2
      omega
  obtain ⟨h1, h2, h0⟩ := hk
  cases x <;> try exact absurd rfl h0
  all_goals cases y <;> try (simp only [num] at h1; omega)
  all_goals cases z <;> try (simp only [num] at h2; omega)
  · simp [arith_times, Int.mul_assoc]
  · next n d m e p q =>
    simp only [arith_times]
    by_cases he : e = 0
    · subst he; simp [real_stuck]
    by_cases hd : d = 0
    · subst hd
      by_cases hq : q = 0
      · subst hq; simp [real_stuck]
      · obtain ⟨_, _, hr, -⟩ := real_red (n := m * p) (Int.mul_ne_zero he hq)
        simp [hr, real_stuck]
    by_cases hq : q = 0
    · subst hq
      obtain ⟨_, _, hr, -⟩ := real_red (n := n * m) (Int.mul_ne_zero hd he)
      simp [hr, real_stuck]
    obtain ⟨a, b, hr, hb, h1⟩ := real_red (n := n * m) (Int.mul_ne_zero hd he)
    obtain ⟨a', b', hr', hb', h2⟩ := real_red (n := m * p) (Int.mul_ne_zero he hq)
    simp only [hr, hr', Result.Ok.injEq, exists_eq_left']
    rw [real_congr (Int.mul_ne_zero hb hq) (Int.mul_ne_zero hd hb')]
    refine Int.eq_of_mul_eq_mul_right he ?_
    linear_combination (p * b') * h1 - (n * b) * h2
  · next s w a s' w' b s2 w2 c =>
    by_cases h1 : s = s' ∧ w = w'
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases h2 : s = s2 ∧ w = w2
      · obtain ⟨rfl, rfl⟩ := h2
        have e : a * b % pow2 w * c % pow2 w = a * (b * c % pow2 w) % pow2 w := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_emod a (b * c % pow2 w),
            Int.emod_emod, ← Int.mul_emod, Int.mul_assoc]
        simp [arith_times, bv, same_bv, e]
      · simp [arith_times, bv, same_bv, h2]
    · by_cases h2 : s' = s2 ∧ w' = w2
      · obtain ⟨rfl, rfl⟩ := h2
        simp [arith_times, bv, same_bv, h1]
      · simp [arith_times, same_bv, h1, h2]

theorem plus_ok {a b : Expr} {v : Value} :
    fevalA As noGraph O P fuel env (.Plus a b) = .Ok v ↔
      ∃ x y, fevalA As noGraph O P fuel env a = .Ok x ∧ fevalA As noGraph O P fuel env b = .Ok y ∧
        arith_plus x y = .Ok v := by
  simp only [fevalA]
  cases fevalA As noGraph O P fuel env a <;> cases fevalA As noGraph O P fuel env b <;> simp

theorem times_ok {a b : Expr} {v : Value} :
    fevalA As noGraph O P fuel env (.Times a b) = .Ok v ↔
      ∃ x y, fevalA As noGraph O P fuel env a = .Ok x ∧ fevalA As noGraph O P fuel env b = .Ok y ∧
        arith_times x y = .Ok v := by
  simp only [fevalA]
  cases fevalA As noGraph O P fuel env a <;> cases fevalA As noGraph O P fuel env b <;> simp

end

end Inox.Steps.Assoc
