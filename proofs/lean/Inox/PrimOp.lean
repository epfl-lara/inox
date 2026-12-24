/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Operators on primitive values

The operators whose operands and results are primitive values: integers, booleans, characters,
the unit, reals, bit-vectors, floating-point numbers and rounding modes. `PrimOp e e' es es' ks k`
says that `e` and `e'` are the same operator, on the operands `es` and `es'`, of the kinds `ks`,
with a result of the kind `k`. Such an operator is a function of the values of its operands
alone: where the operands of `e'` have the values of those of `e`, `e'` has the value of `e`,
whatever the program, the environment and the fuel (`primOp_cong`).
-/

namespace Inox.Prim

open Inox.Semantics

/-- The kinds of the operands and results of the operators on primitive values. -/
inductive PrimK where
  | int
  | bool
  | prim
deriving DecidableEq

/-- The values of a kind: an integer, a boolean, or any primitive value. -/
def PrimK.Has : PrimK → Value → Prop
  | .int, v => ∃ n, v = .IntV n
  | .bool, v => ∃ b, v = .BoolV b
  | .prim, v => match v with
    | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
    | .RoundingModeV _ => True
    | _ => False

/-- The operators on primitive values that the encoders keep. -/
inductive PrimOp : Expr → Expr → List Expr → List Expr → List PrimK → PrimK → Prop where
  | char (c : Int) : PrimOp (.CharLiteral c) (.CharLiteral c) [] [] [] .prim
  | unit : PrimOp .UnitLiteral .UnitLiteral [] [] [] .prim
  | fpLit (e s b : Int) : PrimOp (.FPLiteral e s b) (.FPLiteral e s b) [] [] [] .prim
  | rne : PrimOp .RoundNearestTiesToEven .RoundNearestTiesToEven [] [] [] .prim
  | rna : PrimOp .RoundNearestTiesToAway .RoundNearestTiesToAway [] [] [] .prim
  | rtp : PrimOp .RoundTowardPositive .RoundTowardPositive [] [] [] .prim
  | rtn : PrimOp .RoundTowardNegative .RoundTowardNegative [] [] [] .prim
  | rtz : PrimOp .RoundTowardZero .RoundTowardZero [] [] [] .prim
  | plus (a b a' b' : Expr) :
      PrimOp (.Plus a b) (.Plus a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | minus (a b a' b' : Expr) :
      PrimOp (.Minus a b) (.Minus a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | times (a b a' b' : Expr) :
      PrimOp (.Times a b) (.Times a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | rem (a b a' b' : Expr) :
      PrimOp (.Remainder a b) (.Remainder a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | mod (a b a' b' : Expr) :
      PrimOp (.Modulo a b) (.Modulo a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | uminus (a a' : Expr) : PrimOp (.UMinus a) (.UMinus a') [a] [a'] [.prim] .prim
  | lt (a b a' b' : Expr) :
      PrimOp (.LessThan a b) (.LessThan a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | gt (a b a' b' : Expr) :
      PrimOp (.GreaterThan a b) (.GreaterThan a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | le (a b a' b' : Expr) :
      PrimOp (.LessEquals a b) (.LessEquals a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | ge (a b a' b' : Expr) :
      PrimOp (.GreaterEquals a b) (.GreaterEquals a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | bvNot (a a' : Expr) : PrimOp (.BVNot a) (.BVNot a') [a] [a'] [.prim] .prim
  | bvAnd (a b a' b' : Expr) :
      PrimOp (.BVAnd a b) (.BVAnd a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | bvOr (a b a' b' : Expr) :
      PrimOp (.BVOr a b) (.BVOr a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | bvXor (a b a' b' : Expr) :
      PrimOp (.BVXor a b) (.BVXor a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | bvShl (a b a' b' : Expr) :
      PrimOp (.BVShiftLeft a b) (.BVShiftLeft a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | bvAShr (a b a' b' : Expr) :
      PrimOp (.BVAShiftRight a b) (.BVAShiftRight a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | bvLShr (a b a' b' : Expr) :
      PrimOp (.BVLShiftRight a b) (.BVLShiftRight a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | narrow (a a' : Expr) (w : Int) :
      PrimOp (.BVNarrowingCast a w) (.BVNarrowingCast a' w) [a] [a'] [.prim] .prim
  | widen (a a' : Expr) (w : Int) :
      PrimOp (.BVWideningCast a w) (.BVWideningCast a' w) [a] [a'] [.prim] .prim
  | bvToInt (a a' : Expr) : PrimOp (.BVToInt a) (.BVToInt a') [a] [a'] [.prim] .int
  | intToBV (w : Int) (s : Bool) (a a' : Expr) :
      PrimOp (.IntToBV w s a) (.IntToBV w s a') [a] [a'] [.int] .prim
  | fpEq (a b a' b' : Expr) :
      PrimOp (.FPEquals a b) (.FPEquals a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | fpAdd (m a b m' a' b' : Expr) :
      PrimOp (.FPAdd m a b) (.FPAdd m' a' b') [m, a, b] [m', a', b'] [.prim, .prim, .prim] .prim
  | fpSub (m a b m' a' b' : Expr) :
      PrimOp (.FPSub m a b) (.FPSub m' a' b') [m, a, b] [m', a', b'] [.prim, .prim, .prim] .prim
  | fpMul (m a b m' a' b' : Expr) :
      PrimOp (.FPMul m a b) (.FPMul m' a' b') [m, a, b] [m', a', b'] [.prim, .prim, .prim] .prim
  | fpDiv (m a b m' a' b' : Expr) :
      PrimOp (.FPDiv m a b) (.FPDiv m' a' b') [m, a, b] [m', a', b'] [.prim, .prim, .prim] .prim
  | fpFMA (m a b c m' a' b' c' : Expr) :
      PrimOp (.FPFMA m a b c) (.FPFMA m' a' b' c') [m, a, b, c] [m', a', b', c']
        [.prim, .prim, .prim, .prim] .prim
  | fpNeg (a a' : Expr) : PrimOp (.FPUMinus a) (.FPUMinus a') [a] [a'] [.prim] .prim
  | fpAbs (a a' : Expr) : PrimOp (.FPAbs a) (.FPAbs a') [a] [a'] [.prim] .prim
  | fpMax (a b a' b' : Expr) :
      PrimOp (.FPMax a b) (.FPMax a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | fpMin (a b a' b' : Expr) :
      PrimOp (.FPMin a b) (.FPMin a' b') [a, b] [a', b'] [.prim, .prim] .prim
  | fpRound (m a m' a' : Expr) :
      PrimOp (.FPRound m a) (.FPRound m' a') [m, a] [m', a'] [.prim, .prim] .prim
  | sqrt (m a m' a' : Expr) : PrimOp (.Sqrt m a) (.Sqrt m' a') [m, a] [m', a'] [.prim, .prim] .prim
  | fpCast (e s : Int) (m a m' a' : Expr) :
      PrimOp (.FPCast e s m a) (.FPCast e s m' a') [m, a] [m', a'] [.prim, .prim] .prim
  | fpFromBinary (e s : Int) (a a' : Expr) :
      PrimOp (.FPFromBinary e s a) (.FPFromBinary e s a') [a] [a'] [.prim] .prim
  | fpToBV (w : Int) (sg : Bool) (m a m' a' : Expr) :
      PrimOp (.FPToBV w sg m a) (.FPToBV w sg m' a') [m, a] [m', a'] [.prim, .prim] .prim
  | fpToReal (a a' : Expr) : PrimOp (.FPToReal a) (.FPToReal a') [a] [a'] [.prim] .prim
  | fpLt (a b a' b' : Expr) :
      PrimOp (.FPLessThan a b) (.FPLessThan a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | fpGt (a b a' b' : Expr) :
      PrimOp (.FPGreaterThan a b) (.FPGreaterThan a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | fpLe (a b a' b' : Expr) :
      PrimOp (.FPLessEquals a b) (.FPLessEquals a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | fpGe (a b a' b' : Expr) :
      PrimOp (.FPGreaterEquals a b) (.FPGreaterEquals a' b') [a, b] [a', b'] [.prim, .prim] .bool
  | fpIsZero (a a' : Expr) : PrimOp (.FPIsZero a) (.FPIsZero a') [a] [a'] [.prim] .bool
  | fpIsInfinite (a a' : Expr) : PrimOp (.FPIsInfinite a) (.FPIsInfinite a') [a] [a'] [.prim] .bool
  | fpIsNaN (a a' : Expr) : PrimOp (.FPIsNaN a) (.FPIsNaN a') [a] [a'] [.prim] .bool
  | fpIsNegative (a a' : Expr) : PrimOp (.FPIsNegative a) (.FPIsNegative a') [a] [a'] [.prim] .bool
  | fpIsPositive (a a' : Expr) : PrimOp (.FPIsPositive a) (.FPIsPositive a') [a] [a'] [.prim] .bool
  | fpIsNormal (a a' : Expr) : PrimOp (.FPIsNormal a) (.FPIsNormal a') [a] [a'] [.prim] .bool
  | fpIsSubnormal (a a' : Expr) :
      PrimOp (.FPIsSubnormal a) (.FPIsSubnormal a') [a] [a'] [.prim] .bool

section
variable {A A' : Asm} {G G' : Graph} {O O' : Oracle} {P P' : Program} {fuel fuel' : Int}
  {env env' : Env}

theorem rmA_ok {e : Expr} {m : RoundingMode} (h : feval_rmA A G O P fuel env e = .Ok m) :
    fevalA A G O P fuel env e = .Ok (.RoundingModeV m) := by
  simp only [feval_rmA] at h
  split at h
  · next w hw => split at h <;> simp_all
  · cases h
  · cases h

theorem intA_ok {e : Expr} {n : Int} (h : feval_intA A G O P fuel env e = .Ok n) :
    fevalA A G O P fuel env e = .Ok (.IntV n) := by
  simp only [feval_intA] at h
  split at h
  · next w hw => split at h <;> simp_all
  · cases h
  · cases h

/-- The operands of an operator that has a value have values. -/
theorem primOp_args {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK} {v : Value}
    (hp : PrimOp e e' es es' ks k) (he : fevalA A G O P fuel env e = .Ok v) :
    ∃ ws, feval_listA A G O P fuel env es = .Ok ws := by
  cases hp <;> simp only [fevalA] at he <;> simp only [feval_listA] <;>
    (repeat' split at he) <;>
    (try (cases he; done)) <;>
    simp_all [rmA_ok, intA_ok]


theorem listA_cons {e : Expr} {es : List Expr} {ws : List Value} :
    feval_listA A G O P fuel env (e :: es) = .Ok ws ↔
      ∃ w ws', fevalA A G O P fuel env e = .Ok w ∧ feval_listA A G O P fuel env es = .Ok ws' ∧
        ws = w :: ws' := by
  rw [feval_listA]
  constructor
  · intro h
    split at h
    · next w hw =>
      split at h
      · next ws' hws => cases h; exact ⟨w, ws', hw, hws, rfl⟩
      · cases h
      · cases h
    · cases h
    · cases h
  · rintro ⟨w, ws', hw, hws, rfl⟩
    simp only [hw, hws]

theorem listA_nil {ws : List Value} : feval_listA A G O P fuel env [] = .Ok ws ↔ ws = [] := by
  rw [feval_listA]
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

/-- An operator whose operands have the values of those of another has its value. -/
theorem primOp_cong {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} {v : Value} (hp : PrimOp e e' es es' ks k)
    (h1 : feval_listA A G O P fuel env es = .Ok ws)
    (h2 : feval_listA A' G' O' P' fuel' env' es' = .Ok ws)
    (he : fevalA A G O P fuel env e = .Ok v) : fevalA A' G' O' P' fuel' env' e' = .Ok v := by
  cases hp
  all_goals
    simp only [listA_cons, listA_nil] at h1 h2
    (try casesm* ∃ _, _, _ ∧ _)
    subst_vars
    simp only [List.cons.injEq, and_true] at *
    (try casesm* _ ∧ _)
    subst_vars
    simp_all [fevalA, feval_rmA, feval_intA]

theorem listA_cons_stuck {e : Expr} {es : List Expr} :
    feval_listA A G O P fuel env (e :: es) = .Stuck ↔
      fevalA A G O P fuel env e = .Stuck ∨
        (∃ w, fevalA A G O P fuel env e = .Ok w) ∧ feval_listA A G O P fuel env es = .Stuck := by
  rw [feval_listA]
  split <;> simp_all
  split <;> simp_all

theorem listA_cons_oof {e : Expr} {es : List Expr} :
    feval_listA A G O P fuel env (e :: es) = .OutOfFuel ↔
      fevalA A G O P fuel env e = .OutOfFuel ∨
        (∃ w, fevalA A G O P fuel env e = .Ok w) ∧ feval_listA A G O P fuel env es = .OutOfFuel := by
  rw [feval_listA]
  split <;> simp_all
  split <;> simp_all

/-- An operator whose operands get stuck gets stuck. -/
theorem primOp_stuck_of_list {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    (hp : PrimOp e e' es es' ks k) (h : feval_listA A G O P fuel env es' = .Stuck) :
    fevalA A G O P fuel env e' = .Stuck := by
  cases hp <;> (try simp only [listA_cons_stuck] at h) <;>
    (try (simp [feval_listA] at h; done)) <;>
    casesm* _ ∨ _, _ ∧ _, ∃ _, _ <;>
    (try simp [feval_listA] at *) <;>
    simp only [fevalA, feval_rmA, feval_intA, *] <;> (repeat' split) <;> simp_all
  all_goals (split at * <;> simp_all)

/-- An operator whose operands have the values of those of another that gets stuck gets
stuck. -/
theorem primOp_stuck_cong {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} (hp : PrimOp e e' es es' ks k)
    (h1 : feval_listA A G O P fuel env es = .Ok ws)
    (h2 : feval_listA A' G' O' P' fuel' env' es' = .Ok ws)
    (he : fevalA A G O P fuel env e = .Stuck) : fevalA A' G' O' P' fuel' env' e' = .Stuck := by
  cases hp
  all_goals
    simp only [listA_cons, listA_nil] at h1 h2
    (try casesm* ∃ _, _, _ ∧ _)
    subst_vars
    simp only [List.cons.injEq, and_true] at *
    (try casesm* _ ∧ _)
    subst_vars
    simp_all [fevalA, feval_rmA, feval_intA]

/-- An operator that gets stuck where its operands run out of fuel gets stuck on the value of its
first operand, a rounding mode: so does any operator of the same kind whose first operand has
that value. -/
theorem primOp_stuck_oof {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    (hp : PrimOp e e' es es' ks k) (h : feval_listA A G O P fuel env es = .OutOfFuel)
    (he : fevalA A G O P fuel env e = .Stuck) :
    ∃ m rest m' rest' v, es = m :: rest ∧ es' = m' :: rest' ∧
      fevalA A G O P fuel env m = .Ok v ∧
      ∀ {A' : Asm} {G' : Graph} {O' : Oracle} {P' : Program} {fuel' : Int} {env' : Env},
        fevalA A' G' O' P' fuel' env' m' = .Ok v → fevalA A' G' O' P' fuel' env' e' = .Stuck := by
  cases hp <;> (try simp only [listA_cons_oof] at h) <;>
    (try (simp [feval_listA] at h; done)) <;>
    casesm* _ ∨ _, _ ∧ _, ∃ _, _ <;>
    (try (simp [feval_listA] at *; done)) <;>
    simp only [fevalA, feval_rmA, feval_intA] at he
  all_goals first
    | (exfalso; simp_all; done)
    | (refine ⟨_, _, _, _, _, rfl, rfl, ‹_›, fun h' => ?_⟩
       simp only [fevalA, feval_rmA, h']
       (repeat' split) <;> simp_all)

/-- The value of an operator is of the kind of its result. -/
theorem primOp_has {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK} {v : Value}
    (hp : PrimOp e e' es es' ks k) (he : fevalA A G O P fuel env e = .Ok v) : k.Has v := by
  cases hp <;> simp only [fevalA, arith_plus, arith_minus, arith_times, arith_rem, arith_mod,
      arith_neg, arith_lt, arith_le, bv_binary, bv_cast, fp_binary, fp_rel, fp_class, fp_fma,
      fp_neg, fp_abs, fp_cast, fp_sqrt, fp_round_integral, real] at he <;>
    (repeat' split at he) <;> (try (cases he; done)) <;> cases he <;>
    simp [PrimK.Has, bv, bit_op]

end

end Inox.Prim
