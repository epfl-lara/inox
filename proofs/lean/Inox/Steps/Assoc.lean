/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Arith
public import Inox.Data
public import Mathlib.Tactic.LinearCombination
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Steps of the rule `logic`: how sums and products are grouped

A certificate prints the sum `(m + a) + b` as `(+ m a b)`, which is read as `m + (a + b)`. Inox makes
such sums where it puts the value of a variable in its place. `sumNorm` nests the sums and the
products to the right, so that two expressions that differ in how they group them are the same
(`sameSums`). This keeps the values of every type that has sums: integers, bit-vectors, whose sums
wrap around, and reals, which are fractions in lowest terms. The sum may also bind its operands by
lets, as where Inox applies a lambda: `(let x 1 (x + a)) + b` is `1 + a + b` (`inlineLets`).
-/

namespace Inox.Steps.Assoc

open Inox.Semantics Inox.Simplified
open Inox.Lowered (exprEq exprEq_eq)

/-- `a + c`, where the sums of `a` are nested to the right. -/
def addR : Expr → Expr → Expr
  | .Plus a b, c => addR a (addR b c)
  | a, c => .Plus a c

/-- `a * c`, where the products of `a` are nested to the right. -/
def mulR : Expr → Expr → Expr
  | .Times a b, c => mulR a (mulR b c)
  | a, c => .Times a c

/-- `e`, `n` deep, where the sums and the products are nested to the right. -/
def sumNorm : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let go := sumNorm n
    match e with
    | .Plus a b => addR (go a) (go b)
    | .Times a b => mulR (go a) (go b)
    | .Minus a b => .Minus (go a) (go b)
    | .Division a b => .Division (go a) (go b)
    | .Remainder a b => .Remainder (go a) (go b)
    | .Modulo a b => .Modulo (go a) (go b)
    | .UMinus a => .UMinus (go a)
    | .LessThan a b => .LessThan (go a) (go b)
    | .GreaterThan a b => .GreaterThan (go a) (go b)
    | .LessEquals a b => .LessEquals (go a) (go b)
    | .GreaterEquals a b => .GreaterEquals (go a) (go b)
    | .Equals a b => .Equals (go a) (go b)
    | .Not a => .Not (go a)
    | .Implies a b => .Implies (go a) (go b)
    | .IfExpr c a b => .IfExpr (go c) (go a) (go b)
    | .Assume c a => .Assume (go c) (go a)
    | .IsConstructor a c => .IsConstructor (go a) c
    | .ADTSelector a f => .ADTSelector (go a) f
    | .TupleSelect a i => .TupleSelect (go a) i
    | .And es => .And (es.map go)
    | .Or es => .Or (es.map go)
    | .Tuple es => .Tuple (es.map go)
    | .ADT c tps es => .ADT c tps (es.map go)
    | .Application f es => .Application (go f) (es.map go)
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map go)
    | e => e

/-- `e`, `n` deep, where the lets among its operands are their bodies with the values of their
variables. The lets in the bodies of lambdas and of quantifiers stay. -/
def inlineLets : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let go := inlineLets n
    match e with
    | .Let x v b =>
      match subst x v 1000 b with
      | some b' => go b'
      | none => .Let x (go v) (go b)
    | .Plus a b => .Plus (go a) (go b)
    | .Times a b => .Times (go a) (go b)
    | .Minus a b => .Minus (go a) (go b)
    | .Division a b => .Division (go a) (go b)
    | .Remainder a b => .Remainder (go a) (go b)
    | .Modulo a b => .Modulo (go a) (go b)
    | .UMinus a => .UMinus (go a)
    | .LessThan a b => .LessThan (go a) (go b)
    | .GreaterThan a b => .GreaterThan (go a) (go b)
    | .LessEquals a b => .LessEquals (go a) (go b)
    | .GreaterEquals a b => .GreaterEquals (go a) (go b)
    | .Equals a b => .Equals (go a) (go b)
    | .Not a => .Not (go a)
    | .Implies a b => .Implies (go a) (go b)
    | .IfExpr c a b => .IfExpr (go c) (go a) (go b)
    | .Assume c a => .Assume (go c) (go a)
    | .IsConstructor a c => .IsConstructor (go a) c
    | .ADTSelector a f => .ADTSelector (go a) f
    | .TupleSelect a i => .TupleSelect (go a) i
    | .And es => .And (es.map go)
    | .Or es => .Or (es.map go)
    | .Tuple es => .Tuple (es.map go)
    | .ADT c tps es => .ADT c tps (es.map go)
    | .Application f es => .Application (go f) (es.map go)
    | .FunctionInvocation f tps es => .FunctionInvocation f tps (es.map go)
    | e => e

/-- `logic` of a term without its lets into one that groups its sums in another way. -/
def sameSums (_ : List Fact) (t t' : Expr) : Bool :=
  let u' := sumNorm 1000 t'
  exprEq 1000 (sumNorm 1000 (unlet 100 t)) u' || exprEq 1000 (sumNorm 1000 (inlineLets 1000 t)) u'

section
variable {As : Asm} {O : Oracle} {P : Program} {fuel : Int} {env : Env}

/-- `e` and `e'` have the same values. -/
def SameOk (As : Asm) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e e' : Expr) : Prop :=
  ∀ v, fevalA As noGraph O P fuel env e = .Ok v ↔ fevalA As noGraph O P fuel env e' = .Ok v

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

/-- `addR` keeps the values. -/
theorem addR_same (a : Expr) : ∀ (c : Expr), SameOk As O P fuel env (addR a c) (.Plus a c) := by
  intro c v
  unfold addR
  split
  · next a b =>
    rw [addR_same a _ v, plus_ok, plus_ok]
    constructor
    · rintro ⟨x, w, ha, hw, hv⟩
      obtain ⟨y, z, hb, hc, hw⟩ := plus_ok.mp ((addR_same b c w).mp hw)
      obtain ⟨u, hu, hv⟩ := (plus_assoc x y z v).mpr ⟨w, hw, hv⟩
      exact ⟨u, z, plus_ok.mpr ⟨x, y, ha, hb, hu⟩, hc, hv⟩
    · rintro ⟨u, z, hu, hc, hv⟩
      obtain ⟨x, y, ha, hb, hu⟩ := plus_ok.mp hu
      obtain ⟨w, hw, hv⟩ := (plus_assoc x y z v).mp ⟨u, hu, hv⟩
      exact ⟨x, w, ha, (addR_same b c w).mpr (plus_ok.mpr ⟨y, z, hb, hc, hw⟩), hv⟩
  · rfl
termination_by sizeOf a

/-- `mulR` keeps the values. -/
theorem mulR_same (a : Expr) : ∀ (c : Expr), SameOk As O P fuel env (mulR a c) (.Times a c) := by
  intro c v
  unfold mulR
  split
  · next a b =>
    rw [mulR_same a _ v, times_ok, times_ok]
    constructor
    · rintro ⟨x, w, ha, hw, hv⟩
      obtain ⟨y, z, hb, hc, hw⟩ := times_ok.mp ((mulR_same b c w).mp hw)
      obtain ⟨u, hu, hv⟩ := (times_assoc x y z v).mpr ⟨w, hw, hv⟩
      exact ⟨u, z, times_ok.mpr ⟨x, y, ha, hb, hu⟩, hc, hv⟩
    · rintro ⟨u, z, hu, hc, hv⟩
      obtain ⟨x, y, ha, hb, hu⟩ := times_ok.mp hu
      obtain ⟨w, hw, hv⟩ := (times_assoc x y z v).mp ⟨u, hu, hv⟩
      exact ⟨x, w, ha, (mulR_same b c w).mpr (times_ok.mpr ⟨y, z, hb, hc, hw⟩), hv⟩
  · rfl
termination_by sizeOf a

theorem sameOk_cases {e e' : Expr} (h : SameOk As O P fuel env e e') :
    (∃ v, fevalA As noGraph O P fuel env e = .Ok v ∧ fevalA As noGraph O P fuel env e' = .Ok v) ∨
    ((fevalA As noGraph O P fuel env e = .Stuck ∨ fevalA As noGraph O P fuel env e = .OutOfFuel) ∧
      (fevalA As noGraph O P fuel env e' = .Stuck ∨ fevalA As noGraph O P fuel env e' = .OutOfFuel)) := by
  cases he : fevalA As noGraph O P fuel env e with
  | Ok v => exact .inl ⟨v, rfl, (h v).mp he⟩
  | _ =>
    right
    cases he' : fevalA As noGraph O P fuel env e' with
    | Ok v => rw [(h v).mpr he'] at he; cases he
    | _ => simp

/-- `sumNorm` keeps the values. -/
theorem sumNorm_same : ∀ (n : Nat) (e : Expr), SameOk As O P fuel env (sumNorm n e) e
  | 0, e => fun _ => Iff.rfl
  | n + 1, e => by
    have ih := sumNorm_same n
    have hl : ∀ es : List Expr, (∀ vs, feval_listA As noGraph O P fuel env (es.map (sumNorm n)) = .Ok vs ↔
        feval_listA As noGraph O P fuel env es = .Ok vs) ∧
        (∀ v, feval_andA As noGraph O P fuel env (es.map (sumNorm n)) = .Ok v ↔
          feval_andA As noGraph O P fuel env es = .Ok v) ∧
        (∀ v, feval_orA As noGraph O P fuel env (es.map (sumNorm n)) = .Ok v ↔
          feval_orA As noGraph O P fuel env es = .Ok v) := by
      intro es
      induction es with
      | nil => simp
      | cons e es ihs =>
        obtain ⟨h1, h2, h3⟩ := ihs
        rcases sameOk_cases (ih e) with ⟨v, he, he'⟩ | ⟨he | he, he' | he'⟩ <;>
          simp only [List.map_cons, feval_listA, feval_andA, feval_orA, feval_boolA, he, he']
        case inl =>
          refine ⟨fun vs => ?_, fun w => ?_, fun w => ?_⟩
          · have := h1
            cases hx : feval_listA As noGraph O P fuel env (es.map (sumNorm n)) <;>
              cases hy : feval_listA As noGraph O P fuel env es <;> simp_all
          · cases v <;> simp
            split <;> simp_all
          · cases v <;> simp
            split <;> simp_all
        all_goals simp
    unfold sumNorm
    intro v
    cases e with
    | Plus a b =>
      have hp : SameOk As O P fuel env (.Plus (sumNorm n a) (sumNorm n b)) (.Plus a b) := by
        intro v
        rcases sameOk_cases (ih a) with ⟨va, ha, ha'⟩ | ⟨ha | ha, ha' | ha'⟩ <;>
        rcases sameOk_cases (ih b) with ⟨vb, hb, hb'⟩ | ⟨hb | hb, hb' | hb'⟩ <;>
        simp [fevalA, ha, ha', hb, hb']
      exact (addR_same _ _ v).trans (hp v)
    | Times a b =>
      have hp : SameOk As O P fuel env (.Times (sumNorm n a) (sumNorm n b)) (.Times a b) := by
        intro v
        rcases sameOk_cases (ih a) with ⟨va, ha, ha'⟩ | ⟨ha | ha, ha' | ha'⟩ <;>
        rcases sameOk_cases (ih b) with ⟨vb, hb, hb'⟩ | ⟨hb | hb, hb' | hb'⟩ <;>
        simp [fevalA, ha, ha', hb, hb']
      exact (mulR_same _ _ v).trans (hp v)
    | IfExpr c a b =>
      rcases sameOk_cases (ih c) with ⟨vc, hc, hc'⟩ | ⟨hc | hc, hc' | hc'⟩ <;>
        simp only [fevalA, feval_boolA, hc, hc']
      · cases vc <;> simp
        split
        · exact ih a v
        · exact ih b v
      all_goals simp
    | Assume c a =>
      rcases sameOk_cases (ih c) with ⟨vc, hc, hc'⟩ | ⟨hc | hc, hc' | hc'⟩ <;>
        simp only [fevalA, feval_boolA, hc, hc']
      · cases vc <;> simp
        split
        · exact ih a v
        · simp
      all_goals simp
    | And es => simpa only [fevalA] using (hl es).2.1 v
    | Or es => simpa only [fevalA] using (hl es).2.2 v
    | Tuple es | ADT c tps es | FunctionInvocation f tps es =>
      have := (hl es).1
      simp only [fevalA]
      cases hx : feval_listA As noGraph O P fuel env (es.map (sumNorm n)) <;>
        cases hy : feval_listA As noGraph O P fuel env es <;> simp_all
    | Application f es =>
      have := (hl es).1
      rcases sameOk_cases (ih f) with ⟨va, ha, ha'⟩ | ⟨ha | ha, ha' | ha'⟩ <;>
        simp only [fevalA, ha, ha']
      · cases hx : feval_listA As noGraph O P fuel env (es.map (sumNorm n)) <;>
          cases hy : feval_listA As noGraph O P fuel env es <;> simp_all
      all_goals simp
    | UMinus a | Not a | IsConstructor a c | ADTSelector a f | TupleSelect a i =>
      rcases sameOk_cases (ih a) with ⟨va, ha, ha'⟩ | ⟨ha | ha, ha' | ha'⟩ <;>
        simp [fevalA, feval_boolA, ha, ha']
    | Minus a b | Division a b | Remainder a b | Modulo a b | LessThan a b | GreaterThan a b
    | LessEquals a b | GreaterEquals a b | Equals a b | Implies a b =>
      rcases sameOk_cases (ih a) with ⟨va, ha, ha'⟩ | ⟨ha | ha, ha' | ha'⟩ <;>
      rcases sameOk_cases (ih b) with ⟨vb, hb, hb'⟩ | ⟨hb | hb, hb' | hb'⟩ <;>
      simp [fevalA, feval_boolA, ha, ha', hb, hb'] <;> (cases va <;> simp; split <;> simp)
    | _ => exact Iff.rfl

/-- `inlineLets` keeps the values. -/
theorem inlineLets_ok : ∀ (n : Nat) (e : Expr) (env : Env) (v : Value),
    fevalA As noGraph O P fuel env e = .Ok v →
      fevalA As noGraph O P fuel env (inlineLets n e) = .Ok v
  | 0, _, _, _, h => h
  | n + 1, e, env, v, h => by
    have ih := inlineLets_ok n
    have hl : ∀ es : List Expr,
        (∀ vs, feval_listA As noGraph O P fuel env es = .Ok vs →
          feval_listA As noGraph O P fuel env (es.map (inlineLets n)) = .Ok vs) ∧
        (∀ v, feval_andA As noGraph O P fuel env es = .Ok v →
          feval_andA As noGraph O P fuel env (es.map (inlineLets n)) = .Ok v) ∧
        (∀ v, feval_orA As noGraph O P fuel env es = .Ok v →
          feval_orA As noGraph O P fuel env (es.map (inlineLets n)) = .Ok v) := by
      intro es
      induction es with
      | nil => simp
      | cons e es ihs =>
        obtain ⟨h1, h2, h3⟩ := ihs
        cases he : fevalA As noGraph O P fuel env e with
        | Ok w =>
          have he' := ih e env w he
          simp only [List.map_cons, feval_listA, feval_andA, feval_orA, feval_boolA, he, he']
          refine ⟨fun vs => ?_, fun u => ?_, fun u => ?_⟩
          · cases hx : feval_listA As noGraph O P fuel env es with
            | Ok ws => rw [h1 ws hx]; exact id
            | _ => simp
          all_goals
            cases w <;> try (simp; done)
            next b => cases b <;> simp_all
        | _ => simp [feval_listA, feval_andA, feval_orA, feval_boolA, he]
    unfold inlineLets
    cases e with
    | Let x a b =>
      simp only [fevalA] at h
      cases ha : fevalA As noGraph O P fuel env a with
      | Ok w =>
        rw [ha] at h
        dsimp only
        split
        · next b' hb => exact ih b' env v ((subst_eval ha 1000 b b' hb).symm ▸ h)
        · simp only [fevalA, ih a env w ha]
          exact ih b _ v h
      | _ => rw [ha] at h; cases h
    | IfExpr c a b =>
      simp only [fevalA, feval_boolA] at h ⊢
      cases hc : fevalA As noGraph O P fuel env c with
      | Ok w =>
        rw [hc] at h
        rw [ih c env w hc]
        cases w <;> simp only [reduceCtorEq] at h ⊢
        split at h
        · next hb => simp only [hb]; exact ih a env v h
        · next hb => simp only [hb]; exact ih b env v h
      | _ => simp [hc] at h
    | Assume c a =>
      simp only [fevalA, feval_boolA] at h ⊢
      cases hc : fevalA As noGraph O P fuel env c with
      | Ok w =>
        rw [hc] at h
        rw [ih c env w hc]
        cases w <;> simp only [reduceCtorEq] at h ⊢
        split at h
        · next hb => simp only [hb]; exact ih a env v h
        · cases h
      | _ => simp [hc] at h
    | And es => simp only [fevalA] at h ⊢; exact (hl es).2.1 v h
    | Or es => simp only [fevalA] at h ⊢; exact (hl es).2.2 v h
    | Tuple es | ADT c tps es | FunctionInvocation f tps es =>
      simp only [fevalA] at h ⊢
      cases hx : feval_listA As noGraph O P fuel env es with
      | Ok ws => rw [(hl es).1 ws hx]; rw [hx] at h; exact h
      | _ => simp [hx] at h
    | Application f es =>
      simp only [fevalA] at h ⊢
      cases hf : fevalA As noGraph O P fuel env f with
      | Ok w =>
        rw [ih f env w hf]
        rw [hf] at h
        cases hx : feval_listA As noGraph O P fuel env es with
        | Ok ws => rw [(hl es).1 ws hx]; rw [hx] at h; exact h
        | _ => simp [hx] at h
      | _ => simp [hf] at h
    | UMinus a | Not a | IsConstructor a c | ADTSelector a f | TupleSelect a i =>
      simp only [fevalA, feval_boolA] at h ⊢
      cases ha : fevalA As noGraph O P fuel env a with
      | Ok w => rw [ih a env w ha]; rw [ha] at h; exact h
      | _ => simp [ha] at h
    | Plus a b | Times a b | Minus a b | Division a b | Remainder a b | Modulo a b | LessThan a b
    | GreaterThan a b | LessEquals a b | GreaterEquals a b | Equals a b =>
      simp only [fevalA] at h ⊢
      cases ha : fevalA As noGraph O P fuel env a with
      | Ok w =>
        rw [ih a env w ha]
        rw [ha] at h
        cases hb : fevalA As noGraph O P fuel env b with
        | Ok u => rw [ih b env u hb]; rw [hb] at h; exact h
        | _ => simp [hb] at h
      | _ => simp [ha] at h
    | Implies a b =>
      simp only [fevalA, feval_boolA] at h ⊢
      cases ha : fevalA As noGraph O P fuel env a with
      | Ok w =>
        rw [ih a env w ha]
        rw [ha] at h
        cases hb : fevalA As noGraph O P fuel env b with
        | Ok u => rw [ih b env u hb]; rw [hb] at h; exact h
        | _ =>
          cases w <;> try (simp at h; done)
          next c => cases c <;> simp_all
      | _ => simp [ha] at h
    | _ => exact h

end

theorem sameSums_refines {As : Asm} {O : Oracle} {P : Program} {Fs : List Fact} {t t' : Expr}
    (h : sameSums Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v hFs hv
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hu := unlet_refines 100 t fuel env v hFs hv
    exact (sumNorm_same 1000 t' v).mp (exprEq_eq 1000 _ _ h ▸ (sumNorm_same 1000 _ v).mpr hu)
  · have hu := inlineLets_ok 1000 t env v hv
    exact (sumNorm_same 1000 t' v).mp (exprEq_eq 1000 _ _ h ▸ (sumNorm_same 1000 _ v).mpr hu)

end Inox.Steps.Assoc
