/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FMono
public import Inox.Quotient.ValueEq
public import Inox.PrimValid
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# The operators on scalars

The operators on numbers, Booleans, strings, bit-vectors and floating-point numbers read no graph,
no fuel and no environment besides their operands: with operands of the same values, they have the
same result in any two evaluations, of a kind that the kinds of the operands give (`op1_ok` to
`fma_ok`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The literals, with their kinds. -/
def litKind : Expr → Option Kind
  | .IntegerLiteral _ => some .int
  | .BooleanLiteral _ => some .bool
  | .UnitLiteral => some .unit
  | .CharLiteral c => if 0 ≤ c ∧ c < 65536 then some .char else none
  | .FractionLiteral _ _ => some .real
  | .StringLiteral _ => some .str
  | .BVLiteral s w x => if 0 ≤ x ∧ x < pow2 w then some (.bv s w) else none
  | .FPLiteral e s _ => some (.fp e s)
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => some .rm
  | _ => none

/-- A bit-vector of the same sign and another width. -/
def Kind.resize (w : Int) : Kind → Kind
  | .bv s _ => .bv s w
  | k => k

/-- A bit-vector of the same width and another sign. -/
def Kind.sign (s : Bool) : Kind → Kind
  | .bv _ w => .bv s w
  | k => k

/-- The operators on one scalar, and the kind of their results for that of the operand. -/
inductive SOp1 : (Expr → Expr) → (Kind → Kind) → Prop where
  | not : SOp1 .Not fun _ => .bool
  | neg : SOp1 .UMinus fun k => k
  | len : SOp1 .StringLength fun _ => .int
  | bvNot : SOp1 .BVNot fun k => k
  | narrow (w : Int) : SOp1 (.BVNarrowingCast · w) (.resize w)
  | widen (w : Int) : SOp1 (.BVWideningCast · w) (.resize w)
  | toSigned : SOp1 .BVUnsignedToSigned (.sign true)
  | toUnsigned : SOp1 .BVSignedToUnsigned (.sign false)
  | bvToInt : SOp1 .BVToInt fun _ => .int
  | intToBV (w : Int) (s : Bool) : SOp1 (.IntToBV w s) fun _ => .bv s w
  | fpNeg : SOp1 .FPUMinus fun k => k
  | fpAbs : SOp1 .FPAbs fun k => k
  | fromBinary (e s : Int) : SOp1 (.FPFromBinary e s) fun _ => .fp e s
  | fpToReal : SOp1 .FPToReal fun _ => .real
  | isZero : SOp1 .FPIsZero fun _ => .bool
  | isInfinite : SOp1 .FPIsInfinite fun _ => .bool
  | isNaN : SOp1 .FPIsNaN fun _ => .bool
  | isNegative : SOp1 .FPIsNegative fun _ => .bool
  | isPositive : SOp1 .FPIsPositive fun _ => .bool
  | isNormal : SOp1 .FPIsNormal fun _ => .bool
  | isSubnormal : SOp1 .FPIsSubnormal fun _ => .bool

/-- The operators on two scalars. -/
inductive SOp2 : (Expr → Expr → Expr) → (Kind → Kind → Kind) → Prop where
  | plus : SOp2 .Plus fun k _ => k
  | minus : SOp2 .Minus fun k _ => k
  | times : SOp2 .Times fun k _ => k
  | div : SOp2 .Division fun k _ => k
  | rem : SOp2 .Remainder fun k _ => k
  | mod : SOp2 .Modulo fun k _ => k
  | lt : SOp2 .LessThan fun _ _ => .bool
  | gt : SOp2 .GreaterThan fun _ _ => .bool
  | le : SOp2 .LessEquals fun _ _ => .bool
  | ge : SOp2 .GreaterEquals fun _ _ => .bool
  | concat : SOp2 .StringConcat fun _ _ => .str
  | bvAnd : SOp2 .BVAnd fun k _ => k
  | bvOr : SOp2 .BVOr fun k _ => k
  | bvXor : SOp2 .BVXor fun k _ => k
  | shl : SOp2 .BVShiftLeft fun k _ => k
  | ashr : SOp2 .BVAShiftRight fun k _ => k
  | lshr : SOp2 .BVLShiftRight fun k _ => k
  | fpEq : SOp2 .FPEquals fun _ _ => .bool
  | fpLt : SOp2 .FPLessThan fun _ _ => .bool
  | fpGt : SOp2 .FPGreaterThan fun _ _ => .bool
  | fpLe : SOp2 .FPLessEquals fun _ _ => .bool
  | fpGe : SOp2 .FPGreaterEquals fun _ _ => .bool
  | fpMax : SOp2 .FPMax fun k _ => k
  | fpMin : SOp2 .FPMin fun k _ => k
  | fpRound : SOp2 .FPRound fun _ l => l
  | sqrt : SOp2 .Sqrt fun _ l => l
  | fpCast (e s : Int) : SOp2 (.FPCast e s) fun _ _ => .fp e s
  | fpToBV (w : Int) (s : Bool) : SOp2 (.FPToBV w s) fun _ _ => .bv s w

/-- The operators on three scalars, with the kind of their results. -/
inductive SOp3 : (Expr → Expr → Expr → Expr) → (Kind → Kind → Kind → Kind) → Prop where
  | sub : SOp3 .SubString fun _ _ _ => .str
  | fpAdd : SOp3 .FPAdd fun _ l _ => l
  | fpSub : SOp3 .FPSub fun _ l _ => l
  | fpMul : SOp3 .FPMul fun _ l _ => l
  | fpDiv : SOp3 .FPDiv fun _ l _ => l

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}

/-- The bits of `bv` are in the range of its width. -/
theorem inRange_bv (s : Bool) (w x : Int) : inRange (bv s w x) = true := by
  have := KeyCount.pow2_pos w
  simp only [bv, inRange, decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ this⟩

theorem pow2_nat (w : Int) : pow2 w = 2 ^ w.toNat := by
  by_cases hw : 0 ≤ w
  · exact Inox.Prim.Valid.pow2_toNat _ w rfl hw
  · rw [show w.toNat = 0 by omega]; unfold pow2; simp [show w ≤ 0 by omega]

/-- The bitwise operators keep the range of their operands. -/
theorem inRange_bits {s : Bool} {w x y : Int} (hx : inRange (.BVV s w x) = true)
    (hy : inRange (.BVV s w y) = true) :
    inRange (.BVV s w (bit_and x y)) = true ∧ inRange (.BVV s w (bit_or x y)) = true ∧
      inRange (.BVV s w (bit_xor x y)) = true := by
  simp only [inRange, decide_eq_true_eq, Bool.and_eq_true] at hx hy ⊢
  exact ⟨Inox.Prim.Valid.bit_and_range hx, Inox.Prim.Valid.bit_or_range hx hy,
    Inox.Prim.Valid.bit_xor_range hx hy⟩

/-- So does a division by a power of two. -/
theorem inRange_div {s : Bool} {w x : Int} (k : Int) (hx : inRange (.BVV s w x) = true) :
    inRange (.BVV s w (x / pow2 k)) = true := by
  have := KeyCount.pow2_pos k
  simp only [inRange, decide_eq_true_eq, Bool.and_eq_true] at hx ⊢
  exact ⟨Int.ediv_nonneg hx.1 (by omega),
    Int.lt_of_le_of_lt (Int.ediv_le_self _ hx.1) hx.2⟩

theorem lit_ok {e : Expr} {k : Kind} (h : litKind e = some k) {v : Value}
    (hv : fevalA A G O P n env e = .Ok v) : baseKind v = some k ∧ inRange v = true ∧
      ∀ A' G' m env', fevalA A' G' O P m env' e = .Ok v := by
  cases e <;> simp only [litKind, reduceCtorEq, Option.some.injEq] at h <;>
    (try split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq] at h) <;> subst h <;>
    rw [fevalA] at hv <;>
    refine ⟨?_, ?_, fun A' G' m env' => by rw [fevalA]; exact hv⟩
  all_goals first
    | (cases hv; rfl)
    | (cases hv; simp only [inRange, decide_eq_true_eq, Bool.and_eq_true]; omega)
    | (simp only [real] at hv; split at hv <;> cases hv; rfl)

theorem op1_ok {op : Expr → Expr} {f : Kind → Kind} (h : SOp1 op f) {a : Expr} {v : Value}
    (hv : fevalA A G O P n env (op a) = .Ok v) : ∃ x, fevalA A G O P n env a = .Ok x ∧
      ∀ k, baseKind x = some k → baseKind v = some (f k) ∧ ∀ A' G' m env' a',
        fevalA A' G' O P m env' a' = .Ok x → fevalA A' G' O P m env' (op a') = .Ok v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    refine ⟨x, rfl, fun k hk => ⟨?_, fun A' G' m env' a' h' => ?_⟩⟩
    · cases h <;>
        simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx] at hv <;>
        cases x <;> simp only [baseKind, reduceCtorEq, Option.some.injEq] at hk <;>
        (try simp only [arith_neg, fp_neg, fp_abs, fp_class, bv_cast, real, reduceCtorEq] at hv) <;>
        (repeat' split at hv) <;>
        first
          | (cases hv; subst hk; first | rfl | (next e => cases e; rfl))
          | cases hv
    · cases h <;>
        simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx] at hv <;>
        simp only [fevalA, feval_boolA, feval_intA, feval_stringA, h'] <;> exact hv
  | Stuck =>
    exfalso
    cases h <;> simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx, reduceCtorEq] at hv
  | OutOfFuel =>
    exfalso
    cases h <;> simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx, reduceCtorEq] at hv

/-- The operators on one scalar keep the ranges of characters and bit-vectors. -/
theorem op1_range {op : Expr → Expr} {f : Kind → Kind} (h : SOp1 op f) {a : Expr} {x v : Value}
    (hv : fevalA A G O P n env (op a) = .Ok v) (hx : fevalA A G O P n env a = .Ok x)
    (hr : inRange x = true) : inRange v = true := by
  cases h <;>
    simp only [fevalA, feval_boolA, feval_intA, feval_stringA, hx] at hv <;>
    cases x <;>
    (try simp only [arith_neg, fp_neg, fp_abs, fp_class, bv_cast, real, reduceCtorEq] at hv) <;>
    (repeat' split at hv) <;>
    first
      | (cases hv; done)
      | (cases hv; first
          | rfl
          | exact inRange_bv _ _ _
          | (simp only [inRange, decide_eq_true_eq, Bool.and_eq_true] at hr ⊢; omega)
          | (simp_all [inRange]))

theorem real_kind {n d : Int} {v : Value} (h : real n d = .Ok v) : baseKind v = some .real := by
  simp only [real] at h; split at h <;> cases h; rfl

/-- The arithmetic operators have results of the kind of their first operand. -/
theorem arith_kind {a b v : Value} (h : arith_plus a b = .Ok v ∨ arith_minus a b = .Ok v ∨
    arith_times a b = .Ok v ∨ arith_div a b = .Ok v ∨ arith_rem a b = .Ok v ∨
    arith_mod a b = .Ok v) : baseKind v = baseKind a := by
  rcases h with h | h | h | h | h | h <;>
    cases a <;> simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
      reduceCtorEq] at h <;>
    cases b <;> simp only [reduceCtorEq] at h <;>
    (repeat' split at h) <;>
    first
      | exact real_kind h
      | (cases h; rfl)
      | cases h

theorem bv_kind {op : BitOp} {a b v : Value} (h : bv_binary op a b = .Ok v) :
    baseKind v = baseKind a := by
  simp only [bv_binary] at h
  (repeat' split at h) <;> cases h
  cases op <;> rfl

theorem fp_kind {op : FPOp} {rm : RoundingMode} {a b v : Value}
    (h : fp_binary op rm a b = .Ok v) : baseKind v = baseKind a := by
  simp only [fp_binary] at h
  (repeat' split at h) <;> cases h
  rfl

theorem rel_kind {op : FPRel} {a b v : Value} (h : fp_rel op a b = .Ok v) :
    baseKind v = some .bool := by
  simp only [fp_rel] at h
  (repeat' split at h) <;> cases h <;> rfl

theorem real_range {n d : Int} {v : Value} (h : real n d = .Ok v) : inRange v = true := by
  simp only [real] at h; split at h <;> cases h; rfl

theorem arith_range {a b v : Value} (h : arith_plus a b = .Ok v ∨ arith_minus a b = .Ok v ∨
    arith_times a b = .Ok v ∨ arith_div a b = .Ok v ∨ arith_rem a b = .Ok v ∨
    arith_mod a b = .Ok v) (ha : inRange a = true) : inRange v = true := by
  rcases h with h | h | h | h | h | h <;>
    cases a <;> simp only [arith_plus, arith_minus, arith_times, arith_div, arith_rem, arith_mod,
      reduceCtorEq] at h <;>
    cases b <;> simp only [reduceCtorEq] at h <;>
    (repeat' split at h) <;>
    first
      | exact real_range h
      | (cases h; done)
      | (cases h; first | rfl | exact ha | exact inRange_bv _ _ _)

theorem bv_range {op : BitOp} {a b v : Value} (h : bv_binary op a b = .Ok v)
    (ha : inRange a = true) (hb : inRange b = true) : inRange v = true := by
  simp only [bv_binary] at h
  (repeat' split at h) <;> cases h
  next s w x _ t u y _ hs =>
  simp only [same_bv, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  cases op <;> simp only [bit_op]
  · exact (inRange_bits ha hb).1
  · exact (inRange_bits ha hb).2.1
  · exact (inRange_bits ha hb).2.2
  · exact inRange_bv _ _ _
  · exact inRange_bv _ _ _
  · exact inRange_div _ ha

theorem fp_range {op : FPOp} {rm : RoundingMode} {a b v : Value}
    (h : fp_binary op rm a b = .Ok v) : inRange v = true := by
  simp only [fp_binary] at h
  (repeat' split at h) <;> cases h
  rfl

theorem rel_range {op : FPRel} {a b v : Value} (h : fp_rel op a b = .Ok v) : inRange v = true := by
  simp only [fp_rel] at h
  (repeat' split at h) <;> cases h <;> rfl

/-- The operators on two scalars keep the ranges of characters and bit-vectors. -/
theorem op2_range {op : Expr → Expr → Expr} {f : Kind → Kind → Kind} (h : SOp2 op f) {a b : Expr}
    {x y v : Value} (hv : fevalA A G O P n env (op a b) = .Ok v)
    (hx : fevalA A G O P n env a = .Ok x) (hy : fevalA A G O P n env b = .Ok y)
    (hr : inRange x = true) (hr' : inRange y = true) : inRange v = true := by
  cases h <;>
    simp only [fevalA, feval_stringA, feval_rmA, hx, hy] at hv <;>
    first
      | exact arith_range (.inl hv) hr
      | exact arith_range (.inr (.inl hv)) hr
      | exact arith_range (.inr (.inr (.inl hv))) hr
      | exact arith_range (.inr (.inr (.inr (.inl hv)))) hr
      | exact arith_range (.inr (.inr (.inr (.inr (.inl hv))))) hr
      | exact arith_range (.inr (.inr (.inr (.inr (.inr hv))))) hr
      | exact bv_range hv hr hr'
      | exact fp_range hv
      | exact rel_range hv
      | ((repeat' split at hv) <;> cases hv <;> first | rfl | exact inRange_bv _ _ _)

theorem op3_range {op : Expr → Expr → Expr → Expr} {f : Kind → Kind → Kind → Kind} (h : SOp3 op f)
    {a b c : Expr} {x y z v : Value} (hv : fevalA A G O P n env (op a b c) = .Ok v)
    (hx : fevalA A G O P n env a = .Ok x) (hy : fevalA A G O P n env b = .Ok y)
    (hz : fevalA A G O P n env c = .Ok z) : inRange v = true := by
  cases h <;>
    simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz, fp_binary] at hv <;>
    (repeat' split at hv) <;> cases hv <;> rfl

theorem op2_ok {op : Expr → Expr → Expr} {f : Kind → Kind → Kind} (h : SOp2 op f) {a b : Expr}
    {v : Value} (hv : fevalA A G O P n env (op a b) = .Ok v) :
    ∃ x y, fevalA A G O P n env a = .Ok x ∧ fevalA A G O P n env b = .Ok y ∧
      ∀ k l, baseKind x = some k → baseKind y = some l → baseKind v = some (f k l) ∧
        ∀ A' G' m env' a' b', fevalA A' G' O P m env' a' = .Ok x →
          fevalA A' G' O P m env' b' = .Ok y → fevalA A' G' O P m env' (op a' b') = .Ok v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    cases hy : fevalA A G O P n env b with
    | Ok y =>
      refine ⟨x, y, rfl, rfl, fun k l hk hl => ⟨?_, fun A' G' m env' a' b' h' h'' => ?_⟩⟩
      · cases h <;>
          simp only [fevalA, feval_stringA, feval_rmA, hx, hy] at hv <;>
          first
            | exact (arith_kind (.inl hv)).trans hk
            | exact (arith_kind (.inr (.inl hv))).trans hk
            | exact (arith_kind (.inr (.inr (.inl hv)))).trans hk
            | exact (arith_kind (.inr (.inr (.inr (.inl hv))))).trans hk
            | exact (arith_kind (.inr (.inr (.inr (.inr (.inl hv)))))).trans hk
            | exact (arith_kind (.inr (.inr (.inr (.inr (.inr hv)))))).trans hk
            | exact (bv_kind hv).trans hk
            | exact (fp_kind hv).trans hk
            | exact rel_kind hv
            | ((repeat' split at hv) <;> cases hv <;> first | rfl | exact hl)
      · cases h <;>
          simp only [fevalA, feval_stringA, feval_rmA, hx, hy] at hv <;>
          simp only [fevalA, feval_stringA, feval_rmA, h', h''] <;> exact hv
    | Stuck =>
      exfalso
      cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, hy, reduceCtorEq] at hv <;>
        (repeat' split at hv) <;> cases hv
    | OutOfFuel =>
      exfalso
      cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, hy, reduceCtorEq] at hv <;>
        (repeat' split at hv) <;> cases hv
  | Stuck =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv
  | OutOfFuel =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv

theorem op3_ok {op : Expr → Expr → Expr → Expr} {f : Kind → Kind → Kind → Kind} (h : SOp3 op f) {a b c : Expr}
    {v : Value} (hv : fevalA A G O P n env (op a b c) = .Ok v) :
    ∃ x y z, fevalA A G O P n env a = .Ok x ∧ fevalA A G O P n env b = .Ok y ∧
      fevalA A G O P n env c = .Ok z ∧
        (∀ k l m, baseKind x = some k → baseKind y = some l → baseKind z = some m →
          baseKind v = some (f k l m)) ∧
        ∀ A' G' m env' a' b' c', fevalA A' G' O P m env' a' = .Ok x →
          fevalA A' G' O P m env' b' = .Ok y → fevalA A' G' O P m env' c' = .Ok z →
            fevalA A' G' O P m env' (op a' b' c') = .Ok v := by
  cases hx : fevalA A G O P n env a with
  | Ok x =>
    cases hy : fevalA A G O P n env b with
    | Ok y =>
      cases hz : fevalA A G O P n env c with
      | Ok z =>
        refine ⟨x, y, z, rfl, rfl, rfl, fun k l m hk hl hm => ?_, fun A' G' m env' a' b' c' h' h'' h3 => ?_⟩
        · cases h <;>
            simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz, fp_binary] at hv <;>
            (repeat' split at hv) <;> cases hv <;> first | rfl | exact hl
        · cases h <;>
            simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz] at hv <;>
            simp only [fevalA, feval_intA, feval_stringA, feval_rmA, h', h'', h3] <;> exact hv
      | Stuck =>
        exfalso
        cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz] at hv <;>
          (repeat' split at hv) <;> cases hv
      | OutOfFuel =>
        exfalso
        cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy, hz] at hv <;>
          (repeat' split at hv) <;> cases hv
    | Stuck =>
      exfalso
      cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy] at hv <;> (repeat' split at hv) <;> cases hv
    | OutOfFuel =>
      exfalso
      cases h <;> simp only [fevalA, feval_intA, feval_stringA, feval_rmA, hx, hy] at hv <;> (repeat' split at hv) <;> cases hv
  | Stuck =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv
  | OutOfFuel =>
    exfalso
    cases h <;> simp only [fevalA, feval_stringA, feval_rmA, hx, reduceCtorEq] at hv

theorem fma_range {r a b c : Expr} {v : Value}
    (hv : fevalA A G O P n env (.FPFMA r a b c) = .Ok v) : inRange v = true := by
  rw [fevalA] at hv
  cases hu : fevalA A G O P n env r <;> simp only [feval_rmA, hu, reduceCtorEq] at hv
  next u =>
  cases u <;> simp only [reduceCtorEq] at hv
  cases hx : fevalA A G O P n env a <;> simp only [hx, reduceCtorEq] at hv
  cases hy : fevalA A G O P n env b <;> simp only [hy, reduceCtorEq] at hv
  cases hz : fevalA A G O P n env c <;> simp only [hz, reduceCtorEq] at hv
  simp only [fp_fma] at hv
  (repeat' split at hv) <;> cases hv <;> rfl

theorem fma_ok {r a b c : Expr} {v : Value}
    (hv : fevalA A G O P n env (.FPFMA r a b c) = .Ok v) :
    ∃ u x y z, fevalA A G O P n env r = .Ok u ∧ fevalA A G O P n env a = .Ok x ∧
      fevalA A G O P n env b = .Ok y ∧ fevalA A G O P n env c = .Ok z ∧ baseKind v = baseKind x ∧
        ∀ A' G' m env' r' a' b' c', fevalA A' G' O P m env' r' = .Ok u →
          fevalA A' G' O P m env' a' = .Ok x → fevalA A' G' O P m env' b' = .Ok y →
            fevalA A' G' O P m env' c' = .Ok z →
              fevalA A' G' O P m env' (.FPFMA r' a' b' c') = .Ok v := by
  rw [fevalA] at hv
  cases hu : fevalA A G O P n env r <;> simp only [feval_rmA, hu, reduceCtorEq] at hv
  next u =>
  cases u <;> simp only [reduceCtorEq] at hv
  cases hx : fevalA A G O P n env a <;> simp only [hx, reduceCtorEq] at hv
  cases hy : fevalA A G O P n env b <;> simp only [hy, reduceCtorEq] at hv
  cases hz : fevalA A G O P n env c <;> simp only [hz, reduceCtorEq] at hv
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_, fun A' G' m env' r' a' b' c' h1 h2 h3 h4 => ?_⟩
  · simp only [fp_fma] at hv
    (repeat' split at hv) <;> cases hv <;> rfl
  · simp only [fevalA, feval_rmA, h1, h2, h3, h4]; exact hv

end

end Inox.Quotient
