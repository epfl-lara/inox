/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputNorm
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm

@[expose] public section

/-!
# The simulation of the scalar operations

An operation that gives a scalar from the values of its operands, and that inspects only their
scalars and the constructors of the others, gives the same value on the values that the rewriting
`normV` gives. Each such construct of the language is simulated (`SimAt`) when its operands are.
-/

namespace Inox.InputNorm
open Inox.Semantics

/-- The values that hold no expression and no other value. -/
def Scalar : Value → Bool
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ => true
  | _ => false

/-- The Boolean of a result, as `feval_boolA` reads it. -/
def asBool (r : Result Value) : Result Bool :=
  match r with
  | .Ok v => (match v with
    | .BoolV b => .Ok b
    | _ => .Stuck)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The integer of a result, as `feval_intA` reads it. -/
def asInt (r : Result Value) : Result Int :=
  match r with
  | .Ok v => (match v with
    | .IntV i => .Ok i
    | _ => .Stuck)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The characters of a result, as `feval_stringA` reads them. -/
def asStr (r : Result Value) : Result (List Int) :=
  match r with
  | .Ok v => (match v with
    | .StringV cs => .Ok cs
    | _ => .Stuck)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

/-- The rounding mode of a result, as `feval_rmA` reads it. -/
def asRM (r : Result Value) : Result RoundingMode :=
  match r with
  | .Ok v => (match v with
    | .RoundingModeV m => .Ok m
    | _ => .Stuck)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

theorem scalar_norm (f : Expr → Expr) (Good : Expr → Prop) {v : Value} (h : Scalar v = true) :
    normV f v = v ∧ WFV Good v := by
  cases v <;> simp only [Scalar, reduceCtorEq] at h <;> exact ⟨rfl, trivial⟩

theorem real_sc {n d : Int} {v : Value} (h : real n d = .Ok v) : Scalar v = true := by
  unfold real at h
  split at h
  · cases h
  · cases h; rfl

/-- Splits an operation that gives `v` into its cases, each a scalar or impossible. -/
macro "sc_cases" : tactic => `(tactic| (
  rename_i h
  (try dsimp only at h)
  repeat' (split at h <;> (try dsimp only at h))
  all_goals first
    | (cases h; rfl)
    | exact real_sc h
    | (cases h; done)))

theorem plus_sc {a b v : Value} (h : arith_plus a b = .Ok v) : Scalar v = true := by
  unfold arith_plus at h; sc_cases
theorem minus_sc {a b v : Value} (h : arith_minus a b = .Ok v) : Scalar v = true := by
  unfold arith_minus at h; sc_cases
theorem neg_sc {a v : Value} (h : arith_neg a = .Ok v) : Scalar v = true := by
  unfold arith_neg at h; sc_cases
theorem times_sc {a b v : Value} (h : arith_times a b = .Ok v) : Scalar v = true := by
  unfold arith_times at h; sc_cases
theorem div_sc {a b v : Value} (h : arith_div a b = .Ok v) : Scalar v = true := by
  unfold arith_div at h; sc_cases
theorem rem_sc {a b v : Value} (h : arith_rem a b = .Ok v) : Scalar v = true := by
  unfold arith_rem at h; sc_cases
theorem mod_sc {a b v : Value} (h : arith_mod a b = .Ok v) : Scalar v = true := by
  unfold arith_mod at h; sc_cases
theorem bv_binary_sc {op : BitOp} {a b v : Value} (h : bv_binary op a b = .Ok v) :
    Scalar v = true := by
  unfold bv_binary bit_op at h; sc_cases
theorem bv_cast_sc {a v : Value} {w : Int} (h : bv_cast a w = .Ok v) : Scalar v = true := by
  unfold bv_cast at h; sc_cases
theorem fp_rel_sc {r : FPRel} {a b v : Value} (h : fp_rel r a b = .Ok v) : Scalar v = true := by
  unfold fp_rel at h; sc_cases
theorem fp_binary_sc {op : FPOp} {m : RoundingMode} {a b v : Value}
    (h : fp_binary op m a b = .Ok v) : Scalar v = true := by
  unfold fp_binary at h; sc_cases
theorem fp_class_sc {k : FPClass} {a v : Value} (h : fp_class k a = .Ok v) : Scalar v = true := by
  unfold fp_class at h; sc_cases

/-- Shows that an evaluation that gives `v` gives a scalar. -/
macro "k_scalar" : tactic => `(tactic| (
  intros
  rename_i h
  (try dsimp only [asBool, asInt, asStr, asRM] at h)
  repeat' (split at h <;> (try dsimp only at h))
  all_goals first
    | (cases h; rfl)
    | (cases h; done)
    | exact real_sc h
    | exact plus_sc h
    | exact minus_sc h
    | exact neg_sc h
    | exact times_sc h
    | exact div_sc h
    | exact rem_sc h
    | exact mod_sc h
    | exact bv_binary_sc h
    | exact bv_cast_sc h
    | exact fp_rel_sc h
    | exact fp_binary_sc h
    | exact fp_class_sc h))

/-- Shows that a construct evaluates as its operands' results, read by `K`, give. -/
macro "k_unfold" : tactic => `(tactic| (
  (try simp only [fevalA, feval_boolA, feval_intA, feval_stringA, feval_rmA]) <;> rfl))

set_option linter.unusedTactic false

section
variable {f : Expr → Expr} {Good : Expr → Prop} {As As' : Asm} {O : Oracle} {P : Program} {fuel : Int}

theorem scong0 {e : Expr} {r : Result Value}
    (hC : ∀ B Q env, fevalA B noGraph O Q fuel env e = r)
    (hs : ∀ v, r = .Ok v → Scalar v = true) : SimAt f Good As As' O P fuel e e := by
  intro env v he h
  rw [hC] at h
  obtain ⟨n, w⟩ := scalar_norm f Good (hs v h)
  exact ⟨w, by rw [hC, h, n]⟩

theorem scong1 {C : Expr → Expr} {K : Result Value → Result Value}
    (hC : ∀ B Q env a, fevalA B noGraph O Q fuel env (C a) = K (fevalA B noGraph O Q fuel env a))
    (hK : ∀ r v, K r = .Ok v → ∃ x, r = .Ok x)
    (hinv : ∀ x, K (.Ok (normV f x)) = K (.Ok x))
    (hs : ∀ x v, K (.Ok x) = .Ok v → Scalar v = true)
    {a a' : Expr} (ha : SimAt f Good As As' O P fuel a a') :
    SimAt f Good As As' O P fuel (C a) (C a') := by
  intro env v he h
  rw [hC] at h
  obtain ⟨x, hx⟩ := hK _ _ h
  rw [hx] at h
  obtain ⟨-, e1⟩ := ha env x he hx
  obtain ⟨n, w⟩ := scalar_norm f Good (hs _ _ h)
  exact ⟨w, by rw [hC, e1, hinv, h, n]⟩

theorem scong2 {C : Expr → Expr → Expr} {K : Result Value → Result Value → Result Value}
    (hC : ∀ B Q env a b, fevalA B noGraph O Q fuel env (C a b) =
      K (fevalA B noGraph O Q fuel env a) (fevalA B noGraph O Q fuel env b))
    (hK : ∀ r s v, K r s = .Ok v → (∃ x, r = .Ok x) ∧ (∃ y, s = .Ok y))
    (hinv : ∀ x y, K (.Ok (normV f x)) (.Ok (normV f y)) = K (.Ok x) (.Ok y))
    (hs : ∀ x y v, K (.Ok x) (.Ok y) = .Ok v → Scalar v = true)
    {a a' b b' : Expr} (ha : SimAt f Good As As' O P fuel a a') (hb : SimAt f Good As As' O P fuel b b') :
    SimAt f Good As As' O P fuel (C a b) (C a' b') := by
  intro env v he h
  rw [hC] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hK _ _ _ h
  rw [hx, hy] at h
  obtain ⟨-, e1⟩ := ha env x he hx
  obtain ⟨-, e2⟩ := hb env y he hy
  obtain ⟨n, w⟩ := scalar_norm f Good (hs _ _ _ h)
  exact ⟨w, by rw [hC, e1, e2, hinv, h, n]⟩

theorem scong3 {C : Expr → Expr → Expr → Expr}
    {K : Result Value → Result Value → Result Value → Result Value}
    (hC : ∀ B Q env a b c, fevalA B noGraph O Q fuel env (C a b c) =
      K (fevalA B noGraph O Q fuel env a) (fevalA B noGraph O Q fuel env b)
        (fevalA B noGraph O Q fuel env c))
    (hK : ∀ r s t v, K r s t = .Ok v → (∃ x, r = .Ok x) ∧ (∃ y, s = .Ok y) ∧ (∃ z, t = .Ok z))
    (hinv : ∀ x y z, K (.Ok (normV f x)) (.Ok (normV f y)) (.Ok (normV f z)) =
      K (.Ok x) (.Ok y) (.Ok z))
    (hs : ∀ x y z v, K (.Ok x) (.Ok y) (.Ok z) = .Ok v → Scalar v = true)
    {a a' b b' c c' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') (hc : SimAt f Good As As' O P fuel c c') :
    SimAt f Good As As' O P fuel (C a b c) (C a' b' c') := by
  intro env v he h
  rw [hC] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hK _ _ _ _ h
  rw [hx, hy, hz] at h
  obtain ⟨-, e1⟩ := ha env x he hx
  obtain ⟨-, e2⟩ := hb env y he hy
  obtain ⟨-, e3⟩ := hc env z he hz
  obtain ⟨n, w⟩ := scalar_norm f Good (hs _ _ _ _ h)
  exact ⟨w, by rw [hC, e1, e2, e3, hinv, h, n]⟩

theorem scong4 {C : Expr → Expr → Expr → Expr → Expr}
    {K : Result Value → Result Value → Result Value → Result Value → Result Value}
    (hC : ∀ B Q env a b c d, fevalA B noGraph O Q fuel env (C a b c d) =
      K (fevalA B noGraph O Q fuel env a) (fevalA B noGraph O Q fuel env b)
        (fevalA B noGraph O Q fuel env c) (fevalA B noGraph O Q fuel env d))
    (hK : ∀ r s t u v, K r s t u = .Ok v →
      (∃ x, r = .Ok x) ∧ (∃ y, s = .Ok y) ∧ (∃ z, t = .Ok z) ∧ (∃ w, u = .Ok w))
    (hinv : ∀ x y z w, K (.Ok (normV f x)) (.Ok (normV f y)) (.Ok (normV f z)) (.Ok (normV f w)) =
      K (.Ok x) (.Ok y) (.Ok z) (.Ok w))
    (hs : ∀ x y z w v, K (.Ok x) (.Ok y) (.Ok z) (.Ok w) = .Ok v → Scalar v = true)
    {a a' b b' c c' d d' : Expr} (ha : SimAt f Good As As' O P fuel a a')
    (hb : SimAt f Good As As' O P fuel b b') (hc : SimAt f Good As As' O P fuel c c')
    (hd : SimAt f Good As As' O P fuel d d') :
    SimAt f Good As As' O P fuel (C a b c d) (C a' b' c' d') := by
  intro env v he h
  rw [hC] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨u, hu⟩⟩ := hK _ _ _ _ _ h
  rw [hx, hy, hz, hu] at h
  obtain ⟨-, e1⟩ := ha env x he hx
  obtain ⟨-, e2⟩ := hb env y he hy
  obtain ⟨-, e3⟩ := hc env z he hz
  obtain ⟨-, e4⟩ := hd env u he hu
  obtain ⟨n, w⟩ := scalar_norm f Good (hs _ _ _ _ _ h)
  exact ⟨w, by rw [hC, e1, e2, e3, e4, hinv, h, n]⟩

theorem scong_CharLiteral {c} :
    SimAt f Good As As' O P fuel (.CharLiteral c) (.CharLiteral c) :=
  scong0 (e := (.CharLiteral c)) (r := (Result.Ok (Value.CharV c)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_BVLiteral {s} {w} {x} :
    SimAt f Good As As' O P fuel (.BVLiteral s w x) (.BVLiteral s w x) :=
  scong0 (e := (.BVLiteral s w x)) (r := (Result.Ok (Value.BVV s w x)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_IntegerLiteral {i} :
    SimAt f Good As As' O P fuel (.IntegerLiteral i) (.IntegerLiteral i) :=
  scong0 (e := (.IntegerLiteral i)) (r := (Result.Ok (Value.IntV i)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_FractionLiteral {n} {d} :
    SimAt f Good As As' O P fuel (.FractionLiteral n d) (.FractionLiteral n d) :=
  scong0 (e := (.FractionLiteral n d)) (r := (real n d))
    (by intros; k_unfold) (by k_scalar)

theorem scong_FPLiteral {e} {s} {x} :
    SimAt f Good As As' O P fuel (.FPLiteral e s x) (.FPLiteral e s x) :=
  scong0 (e := (.FPLiteral e s x)) (r := (Result.Ok (Value.FPV e s (fp_canonical e s x))))
    (by intros; k_unfold) (by k_scalar)

theorem scong_BooleanLiteral {b} :
    SimAt f Good As As' O P fuel (.BooleanLiteral b) (.BooleanLiteral b) :=
  scong0 (e := (.BooleanLiteral b)) (r := (Result.Ok (Value.BoolV b)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_StringLiteral {cs} :
    SimAt f Good As As' O P fuel (.StringLiteral cs) (.StringLiteral cs) :=
  scong0 (e := (.StringLiteral cs)) (r := (Result.Ok (Value.StringV cs)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_UnitLiteral  :
    SimAt f Good As As' O P fuel .UnitLiteral .UnitLiteral :=
  scong0 (e := .UnitLiteral) (r := (Result.Ok Value.UnitV))
    (by intros; k_unfold) (by k_scalar)

theorem scong_RoundNearestTiesToEven  :
    SimAt f Good As As' O P fuel .RoundNearestTiesToEven .RoundNearestTiesToEven :=
  scong0 (e := .RoundNearestTiesToEven) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RNE)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_RoundNearestTiesToAway  :
    SimAt f Good As As' O P fuel .RoundNearestTiesToAway .RoundNearestTiesToAway :=
  scong0 (e := .RoundNearestTiesToAway) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RNA)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_RoundTowardPositive  :
    SimAt f Good As As' O P fuel .RoundTowardPositive .RoundTowardPositive :=
  scong0 (e := .RoundTowardPositive) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RTP)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_RoundTowardNegative  :
    SimAt f Good As As' O P fuel .RoundTowardNegative .RoundTowardNegative :=
  scong0 (e := .RoundTowardNegative) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RTN)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_RoundTowardZero  :
    SimAt f Good As As' O P fuel .RoundTowardZero .RoundTowardZero :=
  scong0 (e := .RoundTowardZero) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RTZ)))
    (by intros; k_unfold) (by k_scalar)

theorem scong_IsConstructor {c} {adt adt' : Expr} (h_adt : SimAt f Good As As' O P fuel adt adt') :
    SimAt f Good As As' O P fuel (.IsConstructor adt c) (.IsConstructor adt' c) :=
  scong1 (C := fun adt => (.IsConstructor adt c)) (K := fun r_adt =>
      (match (r_adt) with
          | Result.Ok v =>
            (match v with
            | (Value.ADTV d _ _) =>
              (Result.Ok (Value.BoolV (decide (c = d))))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_adt

theorem scong_Not  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.Not expr) (.Not expr') :=
  scong1 (C := fun expr => (.Not expr)) (K := fun r_expr =>
      (match (asBool r_expr) with
          | Result.Ok a =>
            (Result.Ok (Value.BoolV (!a)))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_StringConcat  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.StringConcat lhs rhs) (.StringConcat lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.StringConcat lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (asStr r_lhs) with
          | Result.Ok a =>
            (match (asStr r_rhs) with
            | Result.Ok b =>
              (Result.Ok (Value.StringV (append_chars a b)))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_SubString  {expr expr' : Expr} {start start' : Expr} {end_ end_' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') (h_start : SimAt f Good As As' O P fuel start start') (h_end_ : SimAt f Good As As' O P fuel end_ end_') :
    SimAt f Good As As' O P fuel (.SubString expr start end_) (.SubString expr' start' end_') :=
  scong3 (C := fun expr start end_ => (.SubString expr start end_)) (K := fun r_expr r_start r_end_ =>
      (match (asStr r_expr) with
          | Result.Ok cs =>
            (match (asInt r_start) with
            | Result.Ok b =>
              (match (asInt r_end_) with
              | Result.Ok c =>
                (if _h : (b < (0 : Int)) ∨ (c ≤ b) then
                  (Result.Ok (Value.StringV List.nil))
                else
                  (Result.Ok (Value.StringV (take (c - b) (drop b cs)))))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2 x3; cases x1 <;> (try rfl) <;> cases x2 <;> (try rfl) <;> cases x3 <;> rfl) (by k_scalar) h_expr h_start h_end_

theorem scong_StringLength  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.StringLength expr) (.StringLength expr') :=
  scong1 (C := fun expr => (.StringLength expr)) (K := fun r_expr =>
      (match (asStr r_expr) with
          | Result.Ok cs =>
            (Result.Ok (Value.IntV (length cs)))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_Plus  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.Plus lhs rhs) (.Plus lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.Plus lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_plus a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_Minus  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.Minus lhs rhs) (.Minus lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.Minus lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_minus a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_UMinus  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.UMinus expr) (.UMinus expr') :=
  scong1 (C := fun expr => (.UMinus expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (arith_neg a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_Times  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.Times lhs rhs) (.Times lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.Times lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_times a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_Division  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.Division lhs rhs) (.Division lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.Division lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_div a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_Remainder  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.Remainder lhs rhs) (.Remainder lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.Remainder lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_rem a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_Modulo  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.Modulo lhs rhs) (.Modulo lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.Modulo lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_mod a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_LessThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.LessThan lhs rhs) (.LessThan lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.LessThan lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (match (arith_lt a b) with
              | Result.Ok r =>
                (Result.Ok (Value.BoolV r))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_GreaterThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.GreaterThan lhs rhs) (.GreaterThan lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.GreaterThan lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (match (arith_lt b a) with
              | Result.Ok r =>
                (Result.Ok (Value.BoolV r))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_LessEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.LessEquals lhs rhs) (.LessEquals lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.LessEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (match (arith_le a b) with
              | Result.Ok r =>
                (Result.Ok (Value.BoolV r))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_GreaterEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.GreaterEquals lhs rhs) (.GreaterEquals lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.GreaterEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (match (arith_le b a) with
              | Result.Ok r =>
                (Result.Ok (Value.BoolV r))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVNot  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.BVNot expr) (.BVNot expr') :=
  scong1 (C := fun expr => (.BVNot expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV s w x) =>
              (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_BVAnd  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.BVAnd lhs rhs) (.BVAnd lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.BVAnd lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.AndOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVOr  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.BVOr lhs rhs) (.BVOr lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.BVOr lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.OrOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVXor  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.BVXor lhs rhs) (.BVXor lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.BVXor lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.XorOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVShiftLeft  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.BVShiftLeft lhs rhs) (.BVShiftLeft lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.BVShiftLeft lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.ShiftLeftOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVAShiftRight  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.BVAShiftRight lhs rhs) (.BVAShiftRight lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.BVAShiftRight lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.AShiftRightOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVLShiftRight  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.BVLShiftRight lhs rhs) (.BVLShiftRight lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.BVLShiftRight lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.LShiftRightOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_BVNarrowingCast {w} {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.BVNarrowingCast expr w) (.BVNarrowingCast expr' w) :=
  scong1 (C := fun expr => (.BVNarrowingCast expr w)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (bv_cast a w)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_BVWideningCast {w} {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.BVWideningCast expr w) (.BVWideningCast expr' w) :=
  scong1 (C := fun expr => (.BVWideningCast expr w)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (bv_cast a w)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_BVUnsignedToSigned  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.BVUnsignedToSigned expr) (.BVUnsignedToSigned expr') :=
  scong1 (C := fun expr => (.BVUnsignedToSigned expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV false w x) =>
              (Result.Ok (Value.BVV true w x))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_BVSignedToUnsigned  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.BVSignedToUnsigned expr) (.BVSignedToUnsigned expr') :=
  scong1 (C := fun expr => (.BVSignedToUnsigned expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV true w x) =>
              (Result.Ok (Value.BVV false w x))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_BVToInt  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.BVToInt expr) (.BVToInt expr') :=
  scong1 (C := fun expr => (.BVToInt expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV s w x) =>
              (Result.Ok (Value.IntV (bv_int s w x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_IntToBV {w} {s} {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.IntToBV w s expr) (.IntToBV w s expr') :=
  scong1 (C := fun expr => (.IntToBV w s expr)) (K := fun r_expr =>
      (match (asInt r_expr) with
          | Result.Ok i =>
            (Result.Ok (bv s w i))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPEquals lhs rhs) (.FPEquals lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPEqRel a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPAdd  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPAdd rm lhs rhs) (.FPAdd rm' lhs' rhs') :=
  scong3 (C := fun rm lhs rhs => (.FPAdd rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_lhs) with
            | Result.Ok a =>
              (match (r_rhs) with
              | Result.Ok b =>
                (fp_binary FPOp.FPAddOp m a b)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2 x3; cases x1 <;> (try rfl) <;> cases x2 <;> (try rfl) <;> cases x3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem scong_FPSub  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPSub rm lhs rhs) (.FPSub rm' lhs' rhs') :=
  scong3 (C := fun rm lhs rhs => (.FPSub rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_lhs) with
            | Result.Ok a =>
              (match (r_rhs) with
              | Result.Ok b =>
                (fp_binary FPOp.FPSubOp m a b)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2 x3; cases x1 <;> (try rfl) <;> cases x2 <;> (try rfl) <;> cases x3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem scong_FPUMinus  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPUMinus expr) (.FPUMinus expr') :=
  scong1 (C := fun expr => (.FPUMinus expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.FPV e s x) =>
              (Result.Ok (Value.FPV e s (fp_neg e s x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPFMA  {rm rm' : Expr} {e1 e1' : Expr} {e2 e2' : Expr} {e3 e3' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_e1 : SimAt f Good As As' O P fuel e1 e1') (h_e2 : SimAt f Good As As' O P fuel e2 e2') (h_e3 : SimAt f Good As As' O P fuel e3 e3') :
    SimAt f Good As As' O P fuel (.FPFMA rm e1 e2 e3) (.FPFMA rm' e1' e2' e3') :=
  scong4 (C := fun rm e1 e2 e3 => (.FPFMA rm e1 e2 e3)) (K := fun r_rm r_e1 r_e2 r_e3 =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_e1) with
            | Result.Ok a =>
              (match (r_e2) with
              | Result.Ok b =>
                (match (r_e3) with
                | Result.Ok c =>
                  (match a with
                  | (Value.FPV e s x) =>
                    (match b with
                    | (Value.FPV e2 s2 y) =>
                      (match c with
                      | (Value.FPV e3 s3 z) =>
                        (if _h : ((e = e2) ∧ (s = s2)) ∧ ((e = e3) ∧ (s = s3)) then
                          (Result.Ok (Value.FPV e s (fp_fma m e s x y z)))
                        else
                          Result.Stuck)
                      | _ =>
                        Result.Stuck)
                    | _ =>
                      Result.Stuck)
                  | _ =>
                    Result.Stuck)
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 r3 r4 v h; cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2 x3 x4; cases x1 <;> (try rfl) <;> cases x2 <;> (try rfl) <;> cases x3 <;> (try rfl) <;> cases x4 <;> rfl) (by k_scalar) h_rm h_e1 h_e2 h_e3

theorem scong_FPMul  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPMul rm lhs rhs) (.FPMul rm' lhs' rhs') :=
  scong3 (C := fun rm lhs rhs => (.FPMul rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_lhs) with
            | Result.Ok a =>
              (match (r_rhs) with
              | Result.Ok b =>
                (fp_binary FPOp.FPMulOp m a b)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2 x3; cases x1 <;> (try rfl) <;> cases x2 <;> (try rfl) <;> cases x3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem scong_FPDiv  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPDiv rm lhs rhs) (.FPDiv rm' lhs' rhs') :=
  scong3 (C := fun rm lhs rhs => (.FPDiv rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_lhs) with
            | Result.Ok a =>
              (match (r_rhs) with
              | Result.Ok b =>
                (fp_binary FPOp.FPDivOp m a b)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2 x3; cases x1 <;> (try rfl) <;> cases x2 <;> (try rfl) <;> cases x3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem scong_FPAbs  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPAbs expr) (.FPAbs expr') :=
  scong1 (C := fun expr => (.FPAbs expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.FPV e s x) =>
              (Result.Ok (Value.FPV e s (fp_abs e s x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPMax  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPMax lhs rhs) (.FPMax lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPMax lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPMin  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPMin lhs rhs) (.FPMin lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPMin lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_binary FPOp.FPMinOp RoundingMode.RNE a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPRound  {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPRound rm expr) (.FPRound rm' expr') :=
  scong2 (C := fun rm expr => (.FPRound rm expr)) (K := fun r_rm r_expr =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_expr) with
            | Result.Ok a =>
              (match a with
              | (Value.FPV e s x) =>
                (Result.Ok (Value.FPV e s (fp_round_integral m e s x)))
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_rm h_expr

theorem scong_Sqrt  {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.Sqrt rm expr) (.Sqrt rm' expr') :=
  scong2 (C := fun rm expr => (.Sqrt rm expr)) (K := fun r_rm r_expr =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_expr) with
            | Result.Ok a =>
              (match a with
              | (Value.FPV e s x) =>
                (Result.Ok (Value.FPV e s (fp_sqrt m e s x)))
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_rm h_expr

theorem scong_FPCast {e} {s} {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPCast e s rm expr) (.FPCast e s rm' expr') :=
  scong2 (C := fun rm expr => (.FPCast e s rm expr)) (K := fun r_rm r_expr =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_expr) with
            | Result.Ok a =>
              (match (fp_cast m e s a) with
              | Result.Ok x =>
                (Result.Ok (Value.FPV e s x))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_rm h_expr

theorem scong_FPFromBinary {e} {s} {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPFromBinary e s expr) (.FPFromBinary e s expr') :=
  scong1 (C := fun expr => (.FPFromBinary e s expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV _ w x) =>
              (if _h : w = (e + s) then
                (Result.Ok (Value.FPV e s (fp_canonical e s x)))
              else
                Result.Stuck)
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPToBV {w} {sg} {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimAt f Good As As' O P fuel rm rm') (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPToBV w sg rm expr) (.FPToBV w sg rm' expr') :=
  scong2 (C := fun rm expr => (.FPToBV w sg rm expr)) (K := fun r_rm r_expr =>
      (match (asRM r_rm) with
          | Result.Ok m =>
            (match (r_expr) with
            | Result.Ok a =>
              (match a with
              | (Value.FPV e s x) =>
                (let lo := (if _h : sg = true then
                    ((0 : Int) - (pow2 (w - (1 : Int))))
                  else
                    (0 : Int))
                (let hi := (if _h : sg = true then
                    ((pow2 (w - (1 : Int))) - (1 : Int))
                  else
                    ((pow2 w) - (1 : Int)))
                (Result.Ok (bv sg w (fp_to_int m e s x lo hi)))))
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_rm h_expr

theorem scong_FPToReal  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPToReal expr) (.FPToReal expr') :=
  scong1 (C := fun expr => (.FPToReal expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.FPV e s x) =>
              (if _h : ((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true) then
                Result.Stuck
              else
                (match (fp_rat e s x) with
                | (Rat.Rat n d) =>
                  (real n d)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPLessThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPLessThan lhs rhs) (.FPLessThan lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPLessThan lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLtRel a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPGreaterThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPGreaterThan lhs rhs) (.FPGreaterThan lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPGreaterThan lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLtRel b a)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPLessEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPLessEquals lhs rhs) (.FPLessEquals lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPLessEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLeRel a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPGreaterEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimAt f Good As As' O P fuel lhs lhs') (h_rhs : SimAt f Good As As' O P fuel rhs rhs') :
    SimAt f Good As As' O P fuel (.FPGreaterEquals lhs rhs) (.FPGreaterEquals lhs' rhs') :=
  scong2 (C := fun lhs rhs => (.FPGreaterEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLeRel b a)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x2; cases x1 <;> (try rfl) <;> cases x2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem scong_FPIsZero  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsZero expr) (.FPIsZero expr') :=
  scong1 (C := fun expr => (.FPIsZero expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.ZeroClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPIsInfinite  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsInfinite expr) (.FPIsInfinite expr') :=
  scong1 (C := fun expr => (.FPIsInfinite expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.InfiniteClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPIsNaN  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsNaN expr) (.FPIsNaN expr') :=
  scong1 (C := fun expr => (.FPIsNaN expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.NaNClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPIsNegative  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsNegative expr) (.FPIsNegative expr') :=
  scong1 (C := fun expr => (.FPIsNegative expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.NegativeClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPIsPositive  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsPositive expr) (.FPIsPositive expr') :=
  scong1 (C := fun expr => (.FPIsPositive expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.PositiveClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPIsNormal  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsNormal expr) (.FPIsNormal expr') :=
  scong1 (C := fun expr => (.FPIsNormal expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.NormalClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

theorem scong_FPIsSubnormal  {expr expr' : Expr} (h_expr : SimAt f Good As As' O P fuel expr expr') :
    SimAt f Good As As' O P fuel (.FPIsSubnormal expr) (.FPIsSubnormal expr') :=
  scong1 (C := fun expr => (.FPIsSubnormal expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.SubnormalClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1; cases x1 <;> rfl) (by k_scalar) h_expr

end

end Inox.InputNorm
