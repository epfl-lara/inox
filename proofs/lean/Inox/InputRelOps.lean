/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelSim
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputNormOps
import all Inox.InputRel
import all Inox.InputRelSim

@[expose] public section

/-!
# The simulation of the scalar operations up to a relation

An operation that gives a scalar from the values of its operands, and that inspects only their
scalars and the constructors of the others, gives the same value on related values (`RV`), as
those have the same scalars and constructors. Each such construct of the language is simulated
up to a relation (`SimR`) when its operands are: the port of `Inox/InputNormOps.lean`.
-/

namespace Inox.InputNorm
open Inox.Semantics

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program} {fuel : Int}

theorem rcong0 {e : Expr} {r : Result Value}
    (hC : ∀ B Q env, fevalA B noGraph O Q fuel env e = r)
    (hs : ∀ v, r = .Ok v → Scalar v = true) : SimR R As As' O P P' fuel e e := by
  intro env env' v _ h
  rw [hC] at h
  exact ⟨v, by rw [hC, h], .scalar (hs v h)⟩

theorem rcong1 {C : Expr → Expr} {K : Result Value → Result Value}
    (hC : ∀ B Q env a, fevalA B noGraph O Q fuel env (C a) = K (fevalA B noGraph O Q fuel env a))
    (hK : ∀ r v, K r = .Ok v → ∃ x, r = .Ok x)
    (hinv : ∀ x x', RV R x x' → K (.Ok x') = K (.Ok x))
    (hs : ∀ x v, K (.Ok x) = .Ok v → Scalar v = true)
    {a a' : Expr} (ha : SimR R As As' O P P' fuel a a') :
    SimR R As As' O P P' fuel (C a) (C a') := by
  intro env env' v he h
  rw [hC] at h
  obtain ⟨x, hx⟩ := hK _ _ h
  rw [hx] at h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  exact ⟨v, by rw [hC, e1, hinv x x' r1, h], .scalar (hs _ _ h)⟩

theorem rcong2 {C : Expr → Expr → Expr} {K : Result Value → Result Value → Result Value}
    (hC : ∀ B Q env a b, fevalA B noGraph O Q fuel env (C a b) =
      K (fevalA B noGraph O Q fuel env a) (fevalA B noGraph O Q fuel env b))
    (hK : ∀ r s v, K r s = .Ok v → (∃ x, r = .Ok x) ∧ (∃ y, s = .Ok y))
    (hinv : ∀ x x' y y', RV R x x' → RV R y y' → K (.Ok x') (.Ok y') = K (.Ok x) (.Ok y))
    (hs : ∀ x y v, K (.Ok x) (.Ok y) = .Ok v → Scalar v = true)
    {a a' b b' : Expr} (ha : SimR R As As' O P P' fuel a a') (hb : SimR R As As' O P P' fuel b b') :
    SimR R As As' O P P' fuel (C a b) (C a' b') := by
  intro env env' v he h
  rw [hC] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hK _ _ _ h
  rw [hx, hy] at h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  exact ⟨v, by rw [hC, e1, e2, hinv x x' y y' r1 r2, h], .scalar (hs _ _ _ h)⟩

theorem rcong3 {C : Expr → Expr → Expr → Expr}
    {K : Result Value → Result Value → Result Value → Result Value}
    (hC : ∀ B Q env a b c, fevalA B noGraph O Q fuel env (C a b c) =
      K (fevalA B noGraph O Q fuel env a) (fevalA B noGraph O Q fuel env b)
        (fevalA B noGraph O Q fuel env c))
    (hK : ∀ r s t v, K r s t = .Ok v → (∃ x, r = .Ok x) ∧ (∃ y, s = .Ok y) ∧ (∃ z, t = .Ok z))
    (hinv : ∀ x x' y y' z z', RV R x x' → RV R y y' → RV R z z' →
      K (.Ok x') (.Ok y') (.Ok z') = K (.Ok x) (.Ok y) (.Ok z))
    (hs : ∀ x y z v, K (.Ok x) (.Ok y) (.Ok z) = .Ok v → Scalar v = true)
    {a a' b b' c c' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') (hc : SimR R As As' O P P' fuel c c') :
    SimR R As As' O P P' fuel (C a b c) (C a' b' c') := by
  intro env env' v he h
  rw [hC] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hK _ _ _ _ h
  rw [hx, hy, hz] at h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  obtain ⟨z', e3, r3⟩ := hc env env' z he hz
  exact ⟨v, by rw [hC, e1, e2, e3, hinv x x' y y' z z' r1 r2 r3, h], .scalar (hs _ _ _ _ h)⟩

theorem rcong4 {C : Expr → Expr → Expr → Expr → Expr}
    {K : Result Value → Result Value → Result Value → Result Value → Result Value}
    (hC : ∀ B Q env a b c d, fevalA B noGraph O Q fuel env (C a b c d) =
      K (fevalA B noGraph O Q fuel env a) (fevalA B noGraph O Q fuel env b)
        (fevalA B noGraph O Q fuel env c) (fevalA B noGraph O Q fuel env d))
    (hK : ∀ r s t u v, K r s t u = .Ok v →
      (∃ x, r = .Ok x) ∧ (∃ y, s = .Ok y) ∧ (∃ z, t = .Ok z) ∧ (∃ w, u = .Ok w))
    (hinv : ∀ x x' y y' z z' w w', RV R x x' → RV R y y' → RV R z z' → RV R w w' →
      K (.Ok x') (.Ok y') (.Ok z') (.Ok w') = K (.Ok x) (.Ok y) (.Ok z) (.Ok w))
    (hs : ∀ x y z w v, K (.Ok x) (.Ok y) (.Ok z) (.Ok w) = .Ok v → Scalar v = true)
    {a a' b b' c c' d d' : Expr} (ha : SimR R As As' O P P' fuel a a')
    (hb : SimR R As As' O P P' fuel b b') (hc : SimR R As As' O P P' fuel c c')
    (hd : SimR R As As' O P P' fuel d d') :
    SimR R As As' O P P' fuel (C a b c d) (C a' b' c' d') := by
  intro env env' v he h
  rw [hC] at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨u, hu⟩⟩ := hK _ _ _ _ _ h
  rw [hx, hy, hz, hu] at h
  obtain ⟨x', e1, r1⟩ := ha env env' x he hx
  obtain ⟨y', e2, r2⟩ := hb env env' y he hy
  obtain ⟨z', e3, r3⟩ := hc env env' z he hz
  obtain ⟨u', e4, r4⟩ := hd env env' u he hu
  exact ⟨v, by rw [hC, e1, e2, e3, e4, hinv x x' y y' z z' u u' r1 r2 r3 r4, h],
    .scalar (hs _ _ _ _ _ h)⟩

theorem rcong_CharLiteral {c} :
    SimR R As As' O P P' fuel (.CharLiteral c) (.CharLiteral c) :=
  rcong0 (e := (.CharLiteral c)) (r := (Result.Ok (Value.CharV c)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_BVLiteral {s} {w} {x} :
    SimR R As As' O P P' fuel (.BVLiteral s w x) (.BVLiteral s w x) :=
  rcong0 (e := (.BVLiteral s w x)) (r := (Result.Ok (Value.BVV s w x)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_IntegerLiteral {i} :
    SimR R As As' O P P' fuel (.IntegerLiteral i) (.IntegerLiteral i) :=
  rcong0 (e := (.IntegerLiteral i)) (r := (Result.Ok (Value.IntV i)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_FractionLiteral {n} {d} :
    SimR R As As' O P P' fuel (.FractionLiteral n d) (.FractionLiteral n d) :=
  rcong0 (e := (.FractionLiteral n d)) (r := (real n d))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_FPLiteral {e} {s} {x} :
    SimR R As As' O P P' fuel (.FPLiteral e s x) (.FPLiteral e s x) :=
  rcong0 (e := (.FPLiteral e s x)) (r := (Result.Ok (Value.FPV e s (fp_canonical e s x))))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_BooleanLiteral {b} :
    SimR R As As' O P P' fuel (.BooleanLiteral b) (.BooleanLiteral b) :=
  rcong0 (e := (.BooleanLiteral b)) (r := (Result.Ok (Value.BoolV b)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_StringLiteral {cs} :
    SimR R As As' O P P' fuel (.StringLiteral cs) (.StringLiteral cs) :=
  rcong0 (e := (.StringLiteral cs)) (r := (Result.Ok (Value.StringV cs)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_UnitLiteral  :
    SimR R As As' O P P' fuel .UnitLiteral .UnitLiteral :=
  rcong0 (e := .UnitLiteral) (r := (Result.Ok Value.UnitV))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_RoundNearestTiesToEven  :
    SimR R As As' O P P' fuel .RoundNearestTiesToEven .RoundNearestTiesToEven :=
  rcong0 (e := .RoundNearestTiesToEven) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RNE)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_RoundNearestTiesToAway  :
    SimR R As As' O P P' fuel .RoundNearestTiesToAway .RoundNearestTiesToAway :=
  rcong0 (e := .RoundNearestTiesToAway) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RNA)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_RoundTowardPositive  :
    SimR R As As' O P P' fuel .RoundTowardPositive .RoundTowardPositive :=
  rcong0 (e := .RoundTowardPositive) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RTP)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_RoundTowardNegative  :
    SimR R As As' O P P' fuel .RoundTowardNegative .RoundTowardNegative :=
  rcong0 (e := .RoundTowardNegative) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RTN)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_RoundTowardZero  :
    SimR R As As' O P P' fuel .RoundTowardZero .RoundTowardZero :=
  rcong0 (e := .RoundTowardZero) (r := (Result.Ok (Value.RoundingModeV RoundingMode.RTZ)))
    (by intros; k_unfold) (by k_scalar)

theorem rcong_IsConstructor {c} {adt adt' : Expr} (h_adt : SimR R As As' O P P' fuel adt adt') :
    SimR R As As' O P P' fuel (.IsConstructor adt c) (.IsConstructor adt' c) :=
  rcong1 (C := fun adt => (.IsConstructor adt c)) (K := fun r_adt =>
      (match (r_adt) with
          | Result.Ok v =>
            (match v with
            | (Value.ADTV d _ _) =>
              (Result.Ok (Value.BoolV (decide (c = d))))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_adt

theorem rcong_Not  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.Not expr) (.Not expr') :=
  rcong1 (C := fun expr => (.Not expr)) (K := fun r_expr =>
      (match (asBool r_expr) with
          | Result.Ok a =>
            (Result.Ok (Value.BoolV (!a)))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_StringConcat  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.StringConcat lhs rhs) (.StringConcat lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.StringConcat lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (asStr r_lhs) with
          | Result.Ok a =>
            (match (asStr r_rhs) with
            | Result.Ok b =>
              (Result.Ok (Value.StringV (append_chars a b)))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_SubString  {expr expr' : Expr} {start start' : Expr} {end_ end_' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') (h_start : SimR R As As' O P P' fuel start start') (h_end_ : SimR R As As' O P P' fuel end_ end_') :
    SimR R As As' O P P' fuel (.SubString expr start end_) (.SubString expr' start' end_') :=
  rcong3 (C := fun expr start end_ => (.SubString expr start end_)) (K := fun r_expr r_start r_end_ =>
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
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' x3 x3' h1 h2 h3; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> (try rfl) <;> cases x3 <;> cases h3 <;> rfl) (by k_scalar) h_expr h_start h_end_

theorem rcong_StringLength  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.StringLength expr) (.StringLength expr') :=
  rcong1 (C := fun expr => (.StringLength expr)) (K := fun r_expr =>
      (match (asStr r_expr) with
          | Result.Ok cs =>
            (Result.Ok (Value.IntV (length cs)))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_Plus  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.Plus lhs rhs) (.Plus lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.Plus lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_plus a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_Minus  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.Minus lhs rhs) (.Minus lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.Minus lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_minus a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_UMinus  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.UMinus expr) (.UMinus expr') :=
  rcong1 (C := fun expr => (.UMinus expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (arith_neg a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_Times  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.Times lhs rhs) (.Times lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.Times lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_times a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_Division  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.Division lhs rhs) (.Division lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.Division lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_div a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_Remainder  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.Remainder lhs rhs) (.Remainder lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.Remainder lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_rem a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_Modulo  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.Modulo lhs rhs) (.Modulo lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.Modulo lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (arith_mod a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_LessThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.LessThan lhs rhs) (.LessThan lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.LessThan lhs rhs)) (K := fun r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_GreaterThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.GreaterThan lhs rhs) (.GreaterThan lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.GreaterThan lhs rhs)) (K := fun r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_LessEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.LessEquals lhs rhs) (.LessEquals lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.LessEquals lhs rhs)) (K := fun r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_GreaterEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.GreaterEquals lhs rhs) (.GreaterEquals lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.GreaterEquals lhs rhs)) (K := fun r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVNot  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.BVNot expr) (.BVNot expr') :=
  rcong1 (C := fun expr => (.BVNot expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV s w x) =>
              (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_BVAnd  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.BVAnd lhs rhs) (.BVAnd lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.BVAnd lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.AndOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVOr  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.BVOr lhs rhs) (.BVOr lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.BVOr lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.OrOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVXor  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.BVXor lhs rhs) (.BVXor lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.BVXor lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.XorOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVShiftLeft  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.BVShiftLeft lhs rhs) (.BVShiftLeft lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.BVShiftLeft lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.ShiftLeftOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVAShiftRight  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.BVAShiftRight lhs rhs) (.BVAShiftRight lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.BVAShiftRight lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.AShiftRightOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVLShiftRight  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.BVLShiftRight lhs rhs) (.BVLShiftRight lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.BVLShiftRight lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (bv_binary BitOp.LShiftRightOp a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_BVNarrowingCast {w} {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.BVNarrowingCast expr w) (.BVNarrowingCast expr' w) :=
  rcong1 (C := fun expr => (.BVNarrowingCast expr w)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (bv_cast a w)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_BVWideningCast {w} {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.BVWideningCast expr w) (.BVWideningCast expr' w) :=
  rcong1 (C := fun expr => (.BVWideningCast expr w)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (bv_cast a w)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_BVUnsignedToSigned  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.BVUnsignedToSigned expr) (.BVUnsignedToSigned expr') :=
  rcong1 (C := fun expr => (.BVUnsignedToSigned expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV false w x) =>
              (Result.Ok (Value.BVV true w x))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_BVSignedToUnsigned  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.BVSignedToUnsigned expr) (.BVSignedToUnsigned expr') :=
  rcong1 (C := fun expr => (.BVSignedToUnsigned expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV true w x) =>
              (Result.Ok (Value.BVV false w x))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_BVToInt  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.BVToInt expr) (.BVToInt expr') :=
  rcong1 (C := fun expr => (.BVToInt expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.BVV s w x) =>
              (Result.Ok (Value.IntV (bv_int s w x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_IntToBV {w} {s} {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.IntToBV w s expr) (.IntToBV w s expr') :=
  rcong1 (C := fun expr => (.IntToBV w s expr)) (K := fun r_expr =>
      (match (asInt r_expr) with
          | Result.Ok i =>
            (Result.Ok (bv s w i))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPEquals lhs rhs) (.FPEquals lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPEqRel a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPAdd  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPAdd rm lhs rhs) (.FPAdd rm' lhs' rhs') :=
  rcong3 (C := fun rm lhs rhs => (.FPAdd rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' x3 x3' h1 h2 h3; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> (try rfl) <;> cases x3 <;> cases h3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem rcong_FPSub  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPSub rm lhs rhs) (.FPSub rm' lhs' rhs') :=
  rcong3 (C := fun rm lhs rhs => (.FPSub rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' x3 x3' h1 h2 h3; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> (try rfl) <;> cases x3 <;> cases h3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem rcong_FPUMinus  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPUMinus expr) (.FPUMinus expr') :=
  rcong1 (C := fun expr => (.FPUMinus expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.FPV e s x) =>
              (Result.Ok (Value.FPV e s (fp_neg e s x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPFMA  {rm rm' : Expr} {e1 e1' : Expr} {e2 e2' : Expr} {e3 e3' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_e1 : SimR R As As' O P P' fuel e1 e1') (h_e2 : SimR R As As' O P P' fuel e2 e2') (h_e3 : SimR R As As' O P P' fuel e3 e3') :
    SimR R As As' O P P' fuel (.FPFMA rm e1 e2 e3) (.FPFMA rm' e1' e2' e3') :=
  rcong4 (C := fun rm e1 e2 e3 => (.FPFMA rm e1 e2 e3)) (K := fun r_rm r_e1 r_e2 r_e3 =>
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
    (by intros; k_unfold) (by intro r1 r2 r3 r4 v h; cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' x3 x3' x4 x4' h1 h2 h3 h4; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> (try rfl) <;> cases x3 <;> cases h3 <;> (try rfl) <;> cases x4 <;> cases h4 <;> rfl) (by k_scalar) h_rm h_e1 h_e2 h_e3

theorem rcong_FPMul  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPMul rm lhs rhs) (.FPMul rm' lhs' rhs') :=
  rcong3 (C := fun rm lhs rhs => (.FPMul rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' x3 x3' h1 h2 h3; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> (try rfl) <;> cases x3 <;> cases h3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem rcong_FPDiv  {rm rm' : Expr} {lhs lhs' : Expr} {rhs rhs' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPDiv rm lhs rhs) (.FPDiv rm' lhs' rhs') :=
  rcong3 (C := fun rm lhs rhs => (.FPDiv rm lhs rhs)) (K := fun r_rm r_lhs r_rhs =>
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
    (by intros; k_unfold) (by intro r1 r2 r3 v h; cases r1 <;> cases r2 <;> cases r3 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' x3 x3' h1 h2 h3; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> (try rfl) <;> cases x3 <;> cases h3 <;> rfl) (by k_scalar) h_rm h_lhs h_rhs

theorem rcong_FPAbs  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPAbs expr) (.FPAbs expr') :=
  rcong1 (C := fun expr => (.FPAbs expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (match a with
            | (Value.FPV e s x) =>
              (Result.Ok (Value.FPV e s (fp_abs e s x)))
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPMax  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPMax lhs rhs) (.FPMax lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPMax lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPMin  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPMin lhs rhs) (.FPMin lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPMin lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_binary FPOp.FPMinOp RoundingMode.RNE a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPRound  {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPRound rm expr) (.FPRound rm' expr') :=
  rcong2 (C := fun rm expr => (.FPRound rm expr)) (K := fun r_rm r_expr =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_rm h_expr

theorem rcong_Sqrt  {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.Sqrt rm expr) (.Sqrt rm' expr') :=
  rcong2 (C := fun rm expr => (.Sqrt rm expr)) (K := fun r_rm r_expr =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_rm h_expr

theorem rcong_FPCast {e} {s} {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPCast e s rm expr) (.FPCast e s rm' expr') :=
  rcong2 (C := fun rm expr => (.FPCast e s rm expr)) (K := fun r_rm r_expr =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_rm h_expr

theorem rcong_FPFromBinary {e} {s} {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPFromBinary e s expr) (.FPFromBinary e s expr') :=
  rcong1 (C := fun expr => (.FPFromBinary e s expr)) (K := fun r_expr =>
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
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPToBV {w} {sg} {rm rm' : Expr} {expr expr' : Expr} (h_rm : SimR R As As' O P P' fuel rm rm') (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPToBV w sg rm expr) (.FPToBV w sg rm' expr') :=
  rcong2 (C := fun rm expr => (.FPToBV w sg rm expr)) (K := fun r_rm r_expr =>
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
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_rm h_expr

theorem rcong_FPToReal  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPToReal expr) (.FPToReal expr') :=
  rcong1 (C := fun expr => (.FPToReal expr)) (K := fun r_expr =>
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
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPLessThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPLessThan lhs rhs) (.FPLessThan lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPLessThan lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLtRel a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPGreaterThan  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPGreaterThan lhs rhs) (.FPGreaterThan lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPGreaterThan lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLtRel b a)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPLessEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPLessEquals lhs rhs) (.FPLessEquals lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPLessEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLeRel a b)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPGreaterEquals  {lhs lhs' : Expr} {rhs rhs' : Expr} (h_lhs : SimR R As As' O P P' fuel lhs lhs') (h_rhs : SimR R As As' O P P' fuel rhs rhs') :
    SimR R As As' O P P' fuel (.FPGreaterEquals lhs rhs) (.FPGreaterEquals lhs' rhs') :=
  rcong2 (C := fun lhs rhs => (.FPGreaterEquals lhs rhs)) (K := fun r_lhs r_rhs =>
      (match (r_lhs) with
          | Result.Ok a =>
            (match (r_rhs) with
            | Result.Ok b =>
              (fp_rel FPRel.FPLeRel b a)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 r2 v h; cases r1 <;> cases r2 <;> first | exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' x2 x2' h1 h2; cases x1 <;> cases h1 <;> (try rfl) <;> cases x2 <;> cases h2 <;> rfl) (by k_scalar) h_lhs h_rhs

theorem rcong_FPIsZero  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsZero expr) (.FPIsZero expr') :=
  rcong1 (C := fun expr => (.FPIsZero expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.ZeroClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPIsInfinite  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsInfinite expr) (.FPIsInfinite expr') :=
  rcong1 (C := fun expr => (.FPIsInfinite expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.InfiniteClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPIsNaN  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsNaN expr) (.FPIsNaN expr') :=
  rcong1 (C := fun expr => (.FPIsNaN expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.NaNClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPIsNegative  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsNegative expr) (.FPIsNegative expr') :=
  rcong1 (C := fun expr => (.FPIsNegative expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.NegativeClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPIsPositive  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsPositive expr) (.FPIsPositive expr') :=
  rcong1 (C := fun expr => (.FPIsPositive expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.PositiveClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPIsNormal  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsNormal expr) (.FPIsNormal expr') :=
  rcong1 (C := fun expr => (.FPIsNormal expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.NormalClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

theorem rcong_FPIsSubnormal  {expr expr' : Expr} (h_expr : SimR R As As' O P P' fuel expr expr') :
    SimR R As As' O P P' fuel (.FPIsSubnormal expr) (.FPIsSubnormal expr') :=
  rcong1 (C := fun expr => (.FPIsSubnormal expr)) (K := fun r_expr =>
      (match (r_expr) with
          | Result.Ok a =>
            (fp_class FPClass.SubnormalClass a)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
    (by intros; k_unfold) (by intro r1 v h; cases r1 <;> first | exact ⟨_, rfl⟩ | (dsimp only [asBool, asInt, asStr, asRM] at h; (repeat' split at h) <;> cases h)) (by intro x1 x1' h1; cases x1 <;> cases h1 <;> rfl) (by k_scalar) h_expr

end

end Inox.InputNorm
