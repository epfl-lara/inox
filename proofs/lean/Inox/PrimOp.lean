/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEval
public import Inox.PrimValid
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

/-- The classes of the primitive values other than integers and booleans, one for each of their types: bit
vectors have a sign and a width, and floating-point numbers the widths of their parts. Two values of the
same class can be compared. -/
inductive PrimC where
  | unit
  | char
  | real
  | string
  | bv (sg : Bool) (w : Int)
  | fp (e s : Int)
  | rm
deriving DecidableEq

/-- Whether a value is a valid value of a class: a character of a code below 65536, a reduced
fraction, a string of valid characters, a bit vector whose bits are below its width, and a
floating-point value of at least one bit of exponent and two of significand whose bits are below its
width and canonical. These are the values of the types of the class. -/
def PrimC.has : PrimC → Value → Bool
  | .unit, .UnitV | .rm, .RoundingModeV _ => true
  | .char, .CharV c => decide (0 ≤ c ∧ c < 65536)
  | .real, .RealV n d => decide (0 < d ∧ gcd (abs n) d = 1)
  | .string, .StringV cs => valid_chars cs
  | .bv sg w, .BVV sg' w' x => decide (sg' = sg ∧ w' = w ∧ 0 ≤ x ∧ x < pow2 w)
  | .fp e s, .FPV e' s' x => decide (e' = e ∧ s' = s ∧
      (1 ≤ e ∧ 2 ≤ s) ∧ (0 ≤ x ∧ x < pow2 (e + s)) ∧ fp_canonical e s x = x)
  | _, _ => false

/-- The kinds of the operands and results of the operators on primitive values. -/
inductive PrimK where
  | int
  | bool
  | prim (c : PrimC)
deriving DecidableEq

/-- The values of a kind: an integer, a boolean, or a primitive value of a class. -/
def PrimK.Has : PrimK → Value → Prop
  | .int, v => ∃ n, v = .IntV n
  | .bool, v => ∃ b, v = .BoolV b
  | .prim c, v => c.has v = true

/-- The operators on primitive values that the encoders keep. An operator that `type_of` accepts
on operands of any scalar type has its operands at any kind `k` of `PrimK`, and its result at the
kind of the type that `type_of` gives it: where the kinds of the values of its operands don't fit,
it is stuck in the input and in its encoding alike. -/
inductive PrimOp : Expr → Expr → List Expr → List Expr → List PrimK → PrimK → Prop where
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : PrimOp (.CharLiteral c) (.CharLiteral c) [] [] [] (.prim .char)
  | unit : PrimOp .UnitLiteral .UnitLiteral [] [] [] (.prim .unit)
  | fpLit {e s b : Int} (hf : 1 ≤ e ∧ 2 ≤ s) (h : 0 ≤ fp_canonical e s b ∧ fp_canonical e s b < pow2 (e + s)) :
      PrimOp (.FPLiteral e s b) (.FPLiteral e s b) [] [] [] (.prim (.fp e s))
  | rne : PrimOp .RoundNearestTiesToEven .RoundNearestTiesToEven [] [] [] (.prim .rm)
  | rna : PrimOp .RoundNearestTiesToAway .RoundNearestTiesToAway [] [] [] (.prim .rm)
  | rtp : PrimOp .RoundTowardPositive .RoundTowardPositive [] [] [] (.prim .rm)
  | rtn : PrimOp .RoundTowardNegative .RoundTowardNegative [] [] [] (.prim .rm)
  | rtz : PrimOp .RoundTowardZero .RoundTowardZero [] [] [] (.prim .rm)
  | plus {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Plus a b) (.Plus a' b') [a, b] [a', b'] [k, k] k
  | minus {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Minus a b) (.Minus a' b') [a, b] [a', b'] [k, k] k
  | times {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Times a b) (.Times a' b') [a, b] [a', b'] [k, k] k
  | div {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Division a b) (.Division a' b') [a, b] [a', b'] [k, k] k
  | rem {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Remainder a b) (.Remainder a' b') [a, b] [a', b'] [k, k] k
  | mod {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.Modulo a b) (.Modulo a' b') [a, b] [a', b'] [k, k] k
  | uminus {k : PrimK} (a a' : Expr) : PrimOp (.UMinus a) (.UMinus a') [a] [a'] [k] k
  | lt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.LessThan a b) (.LessThan a' b') [a, b] [a', b'] [k, k] .bool
  | gt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.GreaterThan a b) (.GreaterThan a' b') [a, b] [a', b'] [k, k] .bool
  | le {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.LessEquals a b) (.LessEquals a' b') [a, b] [a', b'] [k, k] .bool
  | ge {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.GreaterEquals a b) (.GreaterEquals a' b') [a, b] [a', b'] [k, k] .bool
  | bvNot {k : PrimK} (a a' : Expr) : PrimOp (.BVNot a) (.BVNot a') [a] [a'] [k] k
  | bvAnd {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVAnd a b) (.BVAnd a' b') [a, b] [a', b'] [k, k] k
  | bvOr {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVOr a b) (.BVOr a' b') [a, b] [a', b'] [k, k] k
  | bvXor {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVXor a b) (.BVXor a' b') [a, b] [a', b'] [k, k] k
  | bvShl {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVShiftLeft a b) (.BVShiftLeft a' b') [a, b] [a', b'] [k, k] k
  | bvAShr {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVAShiftRight a b) (.BVAShiftRight a' b') [a, b] [a', b'] [k, k] k
  | bvLShr {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.BVLShiftRight a b) (.BVLShiftRight a' b') [a, b] [a', b'] [k, k] k
  | narrow {sg : Bool} {w0 : Int} (a a' : Expr) (w : Int) :
      PrimOp (.BVNarrowingCast a w) (.BVNarrowingCast a' w) [a] [a'] [.prim (.bv sg w0)] (.prim (.bv sg w))
  | widen {sg : Bool} {w0 : Int} (a a' : Expr) (w : Int) :
      PrimOp (.BVWideningCast a w) (.BVWideningCast a' w) [a] [a'] [.prim (.bv sg w0)] (.prim (.bv sg w))
  | bvToInt {sg : Bool} {w : Int} (a a' : Expr) :
      PrimOp (.BVToInt a) (.BVToInt a') [a] [a'] [.prim (.bv sg w)] .int
  | intToBV (w : Int) (s : Bool) (a a' : Expr) :
      PrimOp (.IntToBV w s a) (.IntToBV w s a') [a] [a'] [.int] (.prim (.bv s w))
  | fpEq {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPEquals a b) (.FPEquals a' b') [a, b] [a', b'] [k, k] .bool
  | fpAdd {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPAdd m a b) (.FPAdd m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpSub {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPSub m a b) (.FPSub m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpMul {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPMul m a b) (.FPMul m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpDiv {k : PrimK} (m a b m' a' b' : Expr) :
      PrimOp (.FPDiv m a b) (.FPDiv m' a' b') [m, a, b] [m', a', b'] [.prim .rm, k, k] k
  | fpFMA {k : PrimK} (m a b c m' a' b' c' : Expr) :
      PrimOp (.FPFMA m a b c) (.FPFMA m' a' b' c') [m, a, b, c] [m', a', b', c']
        [.prim .rm, k, k, k] k
  | fpNeg {k : PrimK} (a a' : Expr) : PrimOp (.FPUMinus a) (.FPUMinus a') [a] [a'] [k] k
  | fpAbs {k : PrimK} (a a' : Expr) : PrimOp (.FPAbs a) (.FPAbs a') [a] [a'] [k] k
  | fpMax {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPMax a b) (.FPMax a' b') [a, b] [a', b'] [k, k] k
  | fpMin {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPMin a b) (.FPMin a' b') [a, b] [a', b'] [k, k] k
  | fpRound {k : PrimK} (m a m' a' : Expr) :
      PrimOp (.FPRound m a) (.FPRound m' a') [m, a] [m', a'] [.prim .rm, k] k
  | sqrt {k : PrimK} (m a m' a' : Expr) :
      PrimOp (.Sqrt m a) (.Sqrt m' a') [m, a] [m', a'] [.prim .rm, k] k
  | fpCast {k : PrimK} (e s : Int) (m a m' a' : Expr) (hf : 1 ≤ e ∧ 2 ≤ s) :
      PrimOp (.FPCast e s m a) (.FPCast e s m' a') [m, a] [m', a'] [.prim .rm, k] (.prim (.fp e s))
  | fpFromBinary {k : PrimK} (e s : Int) (a a' : Expr) (hf : 1 ≤ e ∧ 2 ≤ s) :
      PrimOp (.FPFromBinary e s a) (.FPFromBinary e s a') [a] [a'] [k] (.prim (.fp e s))
  | fpToBV {k : PrimK} (w : Int) (sg : Bool) (m a m' a' : Expr) :
      PrimOp (.FPToBV w sg m a) (.FPToBV w sg m' a') [m, a] [m', a'] [.prim .rm, k] (.prim (.bv sg w))
  | fpToReal {k : PrimK} (a a' : Expr) : PrimOp (.FPToReal a) (.FPToReal a') [a] [a'] [k] (.prim .real)
  | fpLt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPLessThan a b) (.FPLessThan a' b') [a, b] [a', b'] [k, k] .bool
  | fpGt {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPGreaterThan a b) (.FPGreaterThan a' b') [a, b] [a', b'] [k, k] .bool
  | fpLe {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPLessEquals a b) (.FPLessEquals a' b') [a, b] [a', b'] [k, k] .bool
  | fpGe {k : PrimK} (a b a' b' : Expr) :
      PrimOp (.FPGreaterEquals a b) (.FPGreaterEquals a' b') [a, b] [a', b'] [k, k] .bool
  | fpIsZero {k : PrimK} (a a' : Expr) : PrimOp (.FPIsZero a) (.FPIsZero a') [a] [a'] [k] .bool
  | fpIsInfinite {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsInfinite a) (.FPIsInfinite a') [a] [a'] [k] .bool
  | fpIsNaN {k : PrimK} (a a' : Expr) : PrimOp (.FPIsNaN a) (.FPIsNaN a') [a] [a'] [k] .bool
  | fpIsNegative {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsNegative a) (.FPIsNegative a') [a] [a'] [k] .bool
  | fpIsPositive {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsPositive a) (.FPIsPositive a') [a] [a'] [k] .bool
  | fpIsNormal {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsNormal a) (.FPIsNormal a') [a] [a'] [k] .bool
  | fpIsSubnormal {k : PrimK} (a a' : Expr) :
      PrimOp (.FPIsSubnormal a) (.FPIsSubnormal a') [a] [a'] [k] .bool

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

/-- The values are of the kinds. -/
def AllHas : List PrimK → List Value → Prop
  | [], [] => True
  | k :: ks, v :: vs => k.Has v ∧ AllHas ks vs
  | _, _ => False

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

/-- The operators that take reals and bit-vectors give values of the class of their operands. -/
theorem arith_class {c : PrimC} {a v : Value} (ha : c.has a = true)
    (h : (∃ b, arith_plus a b = .Ok v) ∨ (∃ b, arith_minus a b = .Ok v) ∨
      (∃ b, arith_times a b = .Ok v) ∨ (∃ b, arith_rem a b = .Ok v) ∨
      (∃ b, arith_mod a b = .Ok v) ∨ (∃ b, arith_div a b = .Ok v) ∨ arith_neg a = .Ok v) :
    c.has v = true := by
  cases a <;> cases c <;> simp only [PrimC.has, Bool.false_eq_true] at ha <;>
    rcases h with ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | ⟨b, h⟩ | h <;>
    simp only [arith_plus, arith_minus, arith_times, arith_rem, arith_mod, arith_div,
      arith_neg] at h <;>
    (repeat' split at h) <;> (try (cases h; done)) <;>
    first
    | (obtain ⟨n', d', rfl, h1, h2⟩ := Valid.real_valid h; simp [PrimC.has, h1, h2])
    | (cases h
       first
       | exact ha
       | (simp only [PrimC.has, bv, decide_eq_true_eq] at ha ⊢
          obtain ⟨rfl, rfl, -⟩ := ha
          exact ⟨rfl, rfl, Valid.bv_range _ _⟩)
       | (simp only [PrimC.has, decide_eq_true_eq, Valid.abs_neg] at ha ⊢; exact ha))

/-- A floating-point value whose bits are in range and canonical is valid at widths of at least one bit
of exponent and two of significand. -/
theorem fp_has_of {e s r : Int} (hf : 1 ≤ e ∧ 2 ≤ s)
    (h : 1 ≤ e → 2 ≤ s → Lowered.FpRange.InR e s r ∧ fp_canonical e s r = r) :
    PrimC.has (.fp e s) (.FPV e s r) = true := by
  simp only [PrimC.has, decide_eq_true_eq, true_and]; exact ⟨hf, h hf.1 hf.2⟩

theorem fp_fmt_of_has {e s x : Int} (h : PrimC.has (.fp e s) (.FPV e s x) = true) : 1 ≤ e ∧ 2 ≤ s := by
  simp only [PrimC.has, decide_eq_true_eq, true_and] at h; exact h.1

theorem fp_of_has {e s x : Int} (h : PrimC.has (.fp e s) (.FPV e s x) = true) :
    Lowered.FpRange.InR e s x := by
  simp only [PrimC.has, decide_eq_true_eq, true_and] at h; exact h.2.1

set_option hygiene false in
/-- Splits the operands of an operator and the cases of its evaluation. -/
local macro "prim_pre" : tactic => `(tactic| (
  repeat (rw [listA_cons] at h1; obtain ⟨_, _, _, h1, rfl⟩ := h1)
  rw [listA_nil] at h1
  subst h1
  simp only [AllHas, and_true] at hw
  (try casesm* _ ∧ _)
  simp only [fevalA, arith_lt, arith_le, bv_binary, bv_cast, fp_binary, fp_rel, fp_class, *] at he
  (repeat' split at he) <;> (try (cases he; done)) <;>
  (try simp only [has_bvv, has_fpv, has_realv, true_and] at *) <;> (try casesm* _ ∧ _) <;>
  (try subst_vars)))

/-- A bit vector is of the kind of bit vectors of its sign and width only. -/
theorem has_bvv {k : PrimK} {s : Bool} {w x : Int} :
    k.Has (.BVV s w x) ↔ k = .prim (.bv s w) ∧ PrimC.has (.bv s w) (.BVV s w x) = true := by
  cases k with
  | prim c => cases c <;> simp [PrimK.Has, PrimC.has]; grind
  | _ => simp [PrimK.Has]

/-- A floating-point value is of the kind of floating-point values of its widths only. -/
theorem has_fpv {k : PrimK} {e s x : Int} :
    k.Has (.FPV e s x) ↔ k = .prim (.fp e s) ∧ PrimC.has (.fp e s) (.FPV e s x) = true := by
  cases k with
  | prim c => cases c <;> simp [PrimK.Has, PrimC.has]; grind
  | _ => simp [PrimK.Has]

/-- A real is of the kind of reals only. -/
theorem has_realv {k : PrimK} {n d : Int} :
    k.Has (.RealV n d) ↔ k = .prim .real ∧ PrimC.has .real (.RealV n d) = true := by
  cases k with
  | prim c => cases c <;> simp [PrimK.Has, PrimC.has]
  | _ => simp [PrimK.Has]

/-- The reals of a kind have denominators that aren't negative. -/
theorem den_of_has {k : PrimK} {v : Value} (h : k.Has v) : ∀ n d, v = .RealV n d → 0 ≤ d := by
  rintro n d rfl
  have h := (has_realv.1 h).2
  simp only [PrimC.has, decide_eq_true_eq] at h
  omega

/-- The value of an operator is of the kind of its result, where those of its operands are of
theirs. -/
theorem primOp_has {e e' : Expr} {es es' : List Expr} {ks : List PrimK} {k : PrimK}
    {ws : List Value} {v : Value} (hp : PrimOp e e' es es' ks k)
    (h1 : feval_listA A G O P fuel env es = .Ok ws) (hw : AllHas ks ws)
    (he : fevalA A G O P fuel env e = .Ok v) : k.Has v := by
  cases hp
  -- the arithmetic operators, whose result is of the kind of their operands
  case plus | minus | times | div | rem | mod | uminus =>
    rw [listA_cons] at h1
    obtain ⟨w, ws', hw1, hr, rfl⟩ := h1
    have hk := hw.1
    simp only [fevalA, hw1] at he
    cases k with
    | prim c =>
      refine arith_class hk ?_
      (try split at he) <;> first | cases he | exact .inl ⟨_, he⟩ |
        exact .inr (.inl ⟨_, he⟩) | exact .inr (.inr (.inl ⟨_, he⟩)) |
        exact .inr (.inr (.inr (.inl ⟨_, he⟩))) | exact .inr (.inr (.inr (.inr (.inl ⟨_, he⟩)))) |
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, he⟩))))) |
        exact .inr (.inr (.inr (.inr (.inr (.inr he)))))
    | int =>
      obtain ⟨n, rfl⟩ := hk
      simp only [arith_plus, arith_minus, arith_times, arith_rem, arith_mod, arith_div,
        arith_neg] at he
      (repeat' split at he) <;> (first | (cases he; done) | (cases he; exact ⟨_, rfl⟩))
    | bool =>
      obtain ⟨n, rfl⟩ := hk
      (repeat' split at he) <;> cases he
  case lt | gt | le | ge | fpEq | fpLt | fpGt | fpLe | fpGe | fpIsZero | fpIsInfinite | fpIsNaN
      | fpIsNegative | fpIsPositive | fpIsNormal | fpIsSubnormal | bvToInt =>
    prim_pre
    all_goals (cases he; exact ⟨_, rfl⟩)
  case char h => simp only [fevalA] at he; cases he; simpa [PrimK.Has, PrimC.has] using h
  case unit | rne | rna | rtp | rtn | rtz => simp only [fevalA] at he; cases he; rfl
  case fpLit hf h =>
    simp only [fevalA] at he; cases he
    exact fp_has_of hf fun a b => ⟨h, Lowered.FpCanon.canon_canonical⟩
  case fpToReal =>
    prim_pre
    obtain ⟨n', d', rfl, h1, h2⟩ := Valid.real_valid he
    simp [PrimK.Has, PrimC.has, h1, h2]
  case bvNot | bvAnd | bvOr | bvXor | bvShl | bvAShr | bvLShr | narrow | widen | intToBV
      | fpToBV =>
    prim_pre
    all_goals
      cases he
      simp only [PrimK.Has, PrimC.has, decide_eq_true_eq, bv, bit_op, same_bv,
        Bool.and_eq_true] at *
      (try casesm* _ ∧ _)
      subst_vars
      simp only [true_and]
    all_goals first
      | exact Valid.bv_range _ _
      | exact ⟨by simp_all, Valid.bv_range _ _⟩
      | omega
      | exact Valid.bit_and_range ⟨by assumption, by assumption⟩
      | exact Valid.bit_or_range ⟨by assumption, by assumption⟩ ⟨by assumption, by assumption⟩
      | exact Valid.bit_xor_range ⟨by assumption, by assumption⟩ ⟨by assumption, by assumption⟩
      | exact ⟨Int.ediv_nonneg (by omega) (Int.le_of_lt (Valid.pow2_pos _)),
          Int.lt_of_le_of_lt (Int.ediv_le_self _ (by omega)) (by omega)⟩
  case fpAdd | fpSub | fpMul | fpDiv | fpMax | fpMin =>
    prim_pre
    cases he
    exact fp_has_of (fp_fmt_of_has (by assumption)) fun a b => ⟨Lowered.FpRange.fp_op_range a b (fp_of_has (by assumption))
      (fp_of_has (by assumption)), Lowered.FpCanon.fp_op_canon a b⟩
  case fpFMA =>
    prim_pre
    cases he
    exact fp_has_of (fp_fmt_of_has (by assumption)) fun a b => ⟨Lowered.FpRange.fp_fma_range a b (fp_of_has (by assumption)),
      Lowered.FpCanon.fp_fma_canon a b⟩
  case fpNeg =>
    prim_pre
    cases he
    exact fp_has_of (fp_fmt_of_has (by assumption)) fun a b => ⟨Lowered.FpRange.fp_neg_range a b (fp_of_has (by assumption)),
      Lowered.FpCanon.fp_neg_canon a b⟩
  case fpAbs =>
    prim_pre
    cases he
    exact fp_has_of (fp_fmt_of_has (by assumption)) fun a b => ⟨Lowered.FpRange.fp_abs_range a b (fp_of_has (by assumption)),
      Lowered.FpCanon.fp_abs_canon a b⟩
  case fpRound =>
    prim_pre
    cases he
    exact fp_has_of (fp_fmt_of_has (by assumption)) fun a b => ⟨Lowered.FpRange.fp_round_integral_range a b
      (fp_of_has (by assumption)), Lowered.FpCanon.fp_round_integral_canon a b⟩
  case sqrt =>
    prim_pre
    cases he
    exact fp_has_of (fp_fmt_of_has (by assumption)) fun a b => ⟨Lowered.FpRange.fp_sqrt_range a b
      (fp_of_has (by assumption)), Lowered.FpCanon.fp_sqrt_canon a b⟩
  case fpCast =>
    prim_pre
    cases he
    exact fp_has_of ⟨by assumption, by assumption⟩ fun a b => ⟨Lowered.FpRange.fp_cast_range a b
      (den_of_has (by assumption)) (by assumption),
      Lowered.FpCanon.fp_cast_canon a b (den_of_has (by assumption)) (by assumption)⟩
  case fpFromBinary =>
    prim_pre
    cases he
    simp only [PrimC.has, decide_eq_true_eq, true_and] at *
    exact fp_has_of ⟨by assumption, by assumption⟩ fun a b => ⟨Lowered.FpRange.fp_canonical_range a b (by assumption),
      Lowered.FpCanon.canon_canonical⟩
end

end Inox.Prim
