/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Arith
public import Mathlib.Tactic.Ring
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Terms of integers that are the same polynomial

A step of the rule `arith` between terms of integers that are the same polynomial of the terms inside of them that
aren't sums, differences, negations or products, however it orders and groups these, and whatever it cancels:
`x + (y + 0)` is `x + y`, and `x * (y + 1) - x` is `x * y` (`polyCheck`).
-/

namespace Inox.Steps.Poly

open Inox.Semantics Inox.Simplified
open Inox.Lowered (exprEq exprEq_eq)

/-! ## Polynomials -/

/-- A sum of monomials, each a list of the indices of its atoms with its coefficient. -/
abbrev Sum := List (List Nat × Int)

/-- The polynomial times `c`. -/
def scale (c : Int) (p : Sum) : Sum := p.map fun m => (m.1, c * m.2)

/-- The product of two polynomials. -/
def mul (p q : Sum) : Sum :=
  p.flatMap fun m => q.map fun n => ((m.1 ++ n.1).mergeSort (· ≤ ·), m.2 * n.2)

/-- The polynomial with the monomial added to that of the same atoms. -/
def addMono (m : List Nat × Int) : Sum → Sum
  | [] => [m]
  | n :: p => if m.1 == n.1 then (n.1, m.2 + n.2) :: p else n :: addMono m p

/-- Whether the coefficients of the monomials of the polynomial sum to zero, those of the same atoms together. -/
def isZero (p : Sum) : Bool := (p.foldr addMono []).all (·.2 == 0)

/-- The value of the polynomial, where `ρ` gives those of the atoms. -/
def den (ρ : Nat → Int) (p : Sum) : Int := (p.map fun m => (m.1.map ρ).prod * m.2).sum

theorem den_append (ρ : Nat → Int) (p q : Sum) : den ρ (p ++ q) = den ρ p + den ρ q := by
  simp [den]

theorem den_cons (ρ : Nat → Int) (m : List Nat × Int) (p : Sum) :
    den ρ (m :: p) = (m.1.map ρ).prod * m.2 + den ρ p := by simp [den]

theorem den_scale (ρ : Nat → Int) (c : Int) : ∀ p : Sum, den ρ (scale c p) = c * den ρ p
  | [] => by simp [den, scale]
  | m :: p => by
    have ih := den_scale ρ c p
    simp only [scale, List.map_cons, den_cons] at ih ⊢
    rw [ih, mul_add]; ring

theorem prod_perm {xs ys : List Int} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.prod_cons]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

theorem den_mul (ρ : Nat → Int) (q : Sum) : ∀ p : Sum, den ρ (mul p q) = den ρ p * den ρ q
  | [] => by simp [den, mul]
  | m :: p => by
    have ih := den_mul ρ q p
    simp only [mul, List.flatMap_cons, den_append, den_cons] at ih ⊢
    rw [ih, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp [den]
    | cons n q ihq =>
      simp only [List.map_cons, den_cons, ihq]
      rw [prod_perm ((List.mergeSort_perm (m.1 ++ n.1) _).map ρ), List.map_append, List.prod_append]
      ring

theorem den_addMono (ρ : Nat → Int) (m : List Nat × Int) : ∀ p : Sum,
    den ρ (addMono m p) = (m.1.map ρ).prod * m.2 + den ρ p
  | [] => by simp [addMono, den]
  | n :: p => by
    simp only [addMono]
    split
    · next h =>
      simp only [den_cons, beq_iff_eq.mp h]
      ring
    · simp only [den_cons, den_addMono ρ m p]
      ring

theorem den_isZero (ρ : Nat → Int) {p : Sum} (h : isZero p = true) : den ρ p = 0 := by
  have e : den ρ (p.foldr addMono []) = den ρ p := by
    clear h
    induction p with
    | nil => rfl
    | cons m p ih => rw [List.foldr_cons, den_addMono, ih, den_cons]
  rw [← e]
  unfold isZero at h
  generalize p.foldr addMono [] = q at h
  induction q with
  | nil => rfl
  | cons n q ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [den_cons, h.1, ih h.2]; simp

/-! ## The polynomials of terms -/

/-- The parts of `e` that aren't literals, sums, differences, negations or products. -/
def atoms : Expr → List Expr
  | .IntegerLiteral _ => []
  | .Plus a b | .Minus a b | .Times a b => atoms a ++ atoms b
  | .UMinus a => atoms a
  | e => [e]

/-- The polynomial of `e`, of the atoms `as`. -/
def polyOf (as : List Expr) : Expr → Sum
  | .IntegerLiteral i => [([], i)]
  | .Plus a b => polyOf as a ++ polyOf as b
  | .Minus a b => polyOf as a ++ scale (-1) (polyOf as b)
  | .Times a b => mul (polyOf as a) (polyOf as b)
  | .UMinus a => scale (-1) (polyOf as a)
  | e => [([as.findIdx fun a => exprEq 1000 a e], 1)]

/-- How many monomials the polynomial of `e` has. -/
def monos : Expr → Nat
  | .Plus a b | .Minus a b => monos a + monos b
  | .Times a b => monos a * monos b
  | .UMinus a => monos a
  | _ => 1

/-- Whether a part of `e` is an integer where it has a value, and so is `e`. -/
def intPart (Fs : List Fact) : Expr → Bool
  | .Plus a b | .Minus a b | .Times a b => intPart Fs a || intPart Fs b
  | .UMinus a => intPart Fs a
  | e => Arith.intShaped Fs e

/-- Whether `t` is of integers and `t'` is the same polynomial of atoms of `t`. -/
def polyCheck (Fs : List Fact) (t t' : Expr) : Bool :=
  let as := atoms t
  (match t with | .Plus _ _ | .Minus _ _ | .Times _ _ | .UMinus _ => true | _ => false) &&
    (monos t ≤ 200 && monos t' ≤ 200) && intPart Fs t &&
    (atoms t').all (fun a => as.any (exprEq 1000 · a)) &&
    isZero (polyOf as t ++ scale (-1) (polyOf as t'))

section
variable {As : Asm} {O : Oracle} {P : Program} {fuel : Int} {env : Env}

/-- The integer that `e` evaluates to, if it is one. -/
noncomputable def intAt (As : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Int :=
  match fevalA As noGraph O P fuel env e with
  | .Ok (.IntV i) => i
  | _ => 0

/-- `e` evaluates to an integer. -/
def IntAt (As : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Prop :=
  fevalA As noGraph O P fuel env e = .Ok (.IntV (intAt As O P fuel env e))

theorem intAt_of {e : Expr} {i : Int} (h : fevalA As noGraph O P fuel env e = .Ok (.IntV i)) :
    intAt As O P fuel env e = i ∧ IntAt As O P fuel env e := by
  have : intAt As O P fuel env e = i := by simp only [intAt, h]
  exact ⟨this, by rw [IntAt, this, h]⟩

/-- An operation has an integer value exactly where its operands do. -/
theorem plus_int {a b : Expr} {i : Int} : fevalA As noGraph O P fuel env (.Plus a b) = .Ok (.IntV i) ↔
    IntAt As O P fuel env a ∧ IntAt As O P fuel env b ∧ i = intAt As O P fuel env a + intAt As O P fuel env b := by
  constructor
  · intro h
    rw [fevalA] at h
    cases ha : fevalA As noGraph O P fuel env a <;> simp only [ha, reduceCtorEq] at h
    cases hb : fevalA As noGraph O P fuel env b <;> simp only [hb, reduceCtorEq] at h
    next v w =>
    cases v <;> cases w <;> simp [arith_plus, real, bv] at h <;>
      first
      | (subst h; obtain ⟨e, h1⟩ := intAt_of ha; obtain ⟨e', h2⟩ := intAt_of hb; exact ⟨h1, h2, by rw [e, e']⟩)
      | (split at h <;> simp at h)
  · rintro ⟨ha, hb, rfl⟩
    unfold IntAt at ha hb
    rw [fevalA, ha, hb]; rfl

theorem minus_int {a b : Expr} {i : Int} : fevalA As noGraph O P fuel env (.Minus a b) = .Ok (.IntV i) ↔
    IntAt As O P fuel env a ∧ IntAt As O P fuel env b ∧ i = intAt As O P fuel env a - intAt As O P fuel env b := by
  constructor
  · intro h
    rw [fevalA] at h
    cases ha : fevalA As noGraph O P fuel env a <;> simp only [ha, reduceCtorEq] at h
    cases hb : fevalA As noGraph O P fuel env b <;> simp only [hb, reduceCtorEq] at h
    next v w =>
    cases v <;> cases w <;> simp [arith_minus, real, bv] at h <;>
      first
      | (subst h; obtain ⟨e, h1⟩ := intAt_of ha; obtain ⟨e', h2⟩ := intAt_of hb; exact ⟨h1, h2, by rw [e, e']⟩)
      | (split at h <;> simp at h)
  · rintro ⟨ha, hb, rfl⟩
    unfold IntAt at ha hb
    rw [fevalA, ha, hb]; rfl

theorem times_int {a b : Expr} {i : Int} : fevalA As noGraph O P fuel env (.Times a b) = .Ok (.IntV i) ↔
    IntAt As O P fuel env a ∧ IntAt As O P fuel env b ∧ i = intAt As O P fuel env a * intAt As O P fuel env b := by
  constructor
  · intro h
    rw [fevalA] at h
    cases ha : fevalA As noGraph O P fuel env a <;> simp only [ha, reduceCtorEq] at h
    cases hb : fevalA As noGraph O P fuel env b <;> simp only [hb, reduceCtorEq] at h
    next v w =>
    cases v <;> cases w <;> simp [arith_times, real, bv] at h <;>
      first
      | (subst h; obtain ⟨e, h1⟩ := intAt_of ha; obtain ⟨e', h2⟩ := intAt_of hb; exact ⟨h1, h2, by rw [e, e']⟩)
      | (split at h <;> simp at h)
  · rintro ⟨ha, hb, rfl⟩
    unfold IntAt at ha hb
    rw [fevalA, ha, hb]; rfl

theorem uminus_int {a : Expr} {i : Int} : fevalA As noGraph O P fuel env (.UMinus a) = .Ok (.IntV i) ↔
    IntAt As O P fuel env a ∧ i = -intAt As O P fuel env a := by
  constructor
  · intro h
    rw [fevalA] at h
    cases ha : fevalA As noGraph O P fuel env a <;> simp only [ha, reduceCtorEq] at h
    next v =>
    cases v <;> simp [arith_neg, bv] at h
    obtain ⟨e, h1⟩ := intAt_of ha
    exact ⟨h1, by omega⟩
  · rintro ⟨ha, rfl⟩
    unfold IntAt at ha
    rw [fevalA, ha]; simp [arith_neg]

/-- A term with an integer part is an integer where it has a value. -/
theorem intPart_int {Fs : List Fact} (hF : ∀ f ∈ Fs, f.Holds (A := As) O P fuel env) : ∀ {e : Expr} {v : Value},
    intPart Fs e = true → fevalA As noGraph O P fuel env e = .Ok v → ∃ i, v = .IntV i := by
  intro e
  fun_induction intPart Fs e with
  | case1 a b iha ihb | case2 a b iha ihb | case3 a b iha ihb =>
    intro v h hv
    rw [fevalA] at hv
    cases ha : fevalA As noGraph O P fuel env a <;> simp only [ha, reduceCtorEq] at hv
    cases hb : fevalA As noGraph O P fuel env b <;> simp only [hb, reduceCtorEq] at hv
    next x y =>
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h ha
      cases y <;> simp [arith_plus, arith_minus, arith_times] at hv
      exact ⟨_, hv.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hb
      cases x <;> simp [arith_plus, arith_minus, arith_times] at hv
      exact ⟨_, hv.symm⟩
  | case4 a iha =>
    intro v h hv
    rw [fevalA] at hv
    cases ha : fevalA As noGraph O P fuel env a <;> simp only [ha, reduceCtorEq] at hv
    obtain ⟨i, rfl⟩ := iha h ha
    simp [arith_neg] at hv
    exact ⟨_, hv.symm⟩
  | case5 e => exact fun h hv => Arith.intShaped_int hF h hv

/-- A term with an integer value has it in its atoms, and is the value of its polynomial; and a term whose atoms are
integers has the value of its polynomial. -/
theorem poly_int (as : List Expr) : ∀ e : Expr, (∀ a ∈ atoms e, as.any (exprEq 1000 · a) = true) →
    ((IntAt As O P fuel env e ↔ ∀ a ∈ atoms e, IntAt As O P fuel env a) ∧
      (IntAt As O P fuel env e → intAt As O P fuel env e =
        den (fun n => (as[n]?.map (intAt As O P fuel env)).getD 0) (polyOf as e))) := by
  intro e
  have split : ∀ {a b : Expr} {Q : Expr → Prop}, (∀ x ∈ atoms a ++ atoms b, Q x) ↔
      (∀ x ∈ atoms a, Q x) ∧ ∀ x ∈ atoms b, Q x := by
    intro a b Q; simp only [List.mem_append, or_imp, forall_and]
  fun_induction atoms e with
  | case1 i =>
    intro _
    have h : fevalA As noGraph O P fuel env (.IntegerLiteral i) = .Ok (.IntV i) := by rw [fevalA]
    obtain ⟨h1, h2⟩ := intAt_of h
    exact ⟨by simp [h2], fun _ => by simp [h1, polyOf, den]⟩
  | case2 a b iha ihb =>
    intro hs
    obtain ⟨ia, va⟩ := iha (split.1 hs).1
    obtain ⟨ib, vb⟩ := ihb (split.1 hs).2
    refine ⟨?_, fun h => ?_⟩
    · rw [split, ← ia, ← ib]
      exact ⟨fun h => ⟨(plus_int.1 h).1, (plus_int.1 h).2.1⟩, fun h => (intAt_of (plus_int.2 ⟨h.1, h.2, rfl⟩)).2⟩
    · obtain ⟨h1, h2, h3⟩ := plus_int.1 h
      rw [h3, va h1, vb h2, polyOf, den_append]
  | case3 a b iha ihb =>
    intro hs
    obtain ⟨ia, va⟩ := iha (split.1 hs).1
    obtain ⟨ib, vb⟩ := ihb (split.1 hs).2
    refine ⟨?_, fun h => ?_⟩
    · rw [split, ← ia, ← ib]
      exact ⟨fun h => ⟨(minus_int.1 h).1, (minus_int.1 h).2.1⟩, fun h => (intAt_of (minus_int.2 ⟨h.1, h.2, rfl⟩)).2⟩
    · obtain ⟨h1, h2, h3⟩ := minus_int.1 h
      rw [h3, va h1, vb h2, polyOf, den_append, den_scale]; ring
  | case4 a b iha ihb =>
    intro hs
    obtain ⟨ia, va⟩ := iha (split.1 hs).1
    obtain ⟨ib, vb⟩ := ihb (split.1 hs).2
    refine ⟨?_, fun h => ?_⟩
    · rw [split, ← ia, ← ib]
      exact ⟨fun h => ⟨(times_int.1 h).1, (times_int.1 h).2.1⟩, fun h => (intAt_of (times_int.2 ⟨h.1, h.2, rfl⟩)).2⟩
    · obtain ⟨h1, h2, h3⟩ := times_int.1 h
      rw [h3, va h1, vb h2, polyOf, den_mul]
  | case5 a iha =>
    intro hs
    obtain ⟨ia, va⟩ := iha hs
    refine ⟨?_, fun h => ?_⟩
    · rw [← ia]
      exact ⟨fun h => (uminus_int.1 h).1, fun h => (intAt_of (uminus_int.2 ⟨h, rfl⟩)).2⟩
    · obtain ⟨h1, h3⟩ := uminus_int.1 h
      rw [h3, va h1, polyOf, den_scale]; ring
  | case6 e h1 h2 h3 h4 h5 =>
    intro hs
    refine ⟨by simp, fun _ => ?_⟩
    have hp : polyOf as e = [([as.findIdx fun a => exprEq 1000 a e], 1)] := by
      unfold polyOf
      split <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _) |
        exact absurd rfl (h4 _ _) | exact absurd rfl (h5 _)
    have ha := hs e (by simp)
    obtain ⟨x, hx, he⟩ := List.any_eq_true.1 ha
    have hl : (as.findIdx fun a => exprEq 1000 a e) < as.length := List.findIdx_lt_length_of_exists ⟨x, hx, he⟩
    have hg := List.findIdx_getElem (w := hl)
    rw [hp]
    simp only [den, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
      List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, mul_one, add_zero, exprEq_eq _ _ _ hg]

theorem polyCheck_refines {Fs : List Fact} {t t' : Expr} (h : polyCheck Fs t t' = true) :
    Refines (A := As) O P Fs t t' := by
  intro fuel env v hF hv
  simp only [polyCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hi⟩, ha⟩, hz⟩ := h
  obtain ⟨i, rfl⟩ := intPart_int hF hi hv
  obtain ⟨e, h1⟩ := intAt_of hv
  obtain ⟨ht, vt⟩ := poly_int (As := As) (O := O) (P := P) (fuel := fuel) (env := env) (atoms t) t
    fun a ha => List.any_eq_true.2 ⟨a, ha, Inox.exprBeq_refl a⟩
  obtain ⟨ht', vt'⟩ := poly_int (As := As) (O := O) (P := P) (fuel := fuel) (env := env) (atoms t) t' ha
  have h2 : IntAt As O P fuel env t' := ht'.2 fun a hm => by
    obtain ⟨b, hb, he⟩ := List.any_eq_true.1 (ha a hm)
    rw [← exprEq_eq _ _ _ he]
    exact ht.1 h1 b hb
  have hz := den_isZero (fun n => ((atoms t)[n]?.map (intAt As O P fuel env)).getD 0) hz
  rw [den_append, den_scale, ← vt h1, ← vt' h2] at hz
  rw [h2, ← e, show intAt As O P fuel env t' = intAt As O P fuel env t by omega]

end

end Inox.Steps.Poly
