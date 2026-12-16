/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Simplified

/-!
# Steps of the rule `arith`

An equality of a variable with itself is `true` where the facts say that its value is primitive
(`primRefl`), such as the parameter of a quantifier over integers: the semantics compares
primitive values by identity (`value_eq_refl`). `Simplified.reflCheck` takes the variables that
the facts type, of types without functions; this check takes those of the facts of parameters.
-/

namespace Inox.Steps.Arith

open Inox.Semantics Inox.Simplified

/-- Whether the facts say that the value of `x` is primitive. -/
def primVar (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun | .prim y => y == x | _ => false

/-- `arith` of `x = x` into `true`, where the value of `x` is primitive. -/
def primRefl (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Equals (.Variable x) (.Variable y) => x == y && primVar Fs x && isTrue t'
  | _ => false

theorem primRefl_refines {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : primRefl Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v hF hv
  unfold primRefl at h
  split at h
  · next x y =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hp⟩, ht⟩ := h
    obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hp
    cases f with
    | prim z =>
      simp only [beq_iff_eq] at hm
      subst hm
      obtain ⟨w, hw, hpw⟩ := hF _ hf
      obtain ⟨a, b, s, ha, hb, hs, rfl⟩ := eval_equals_ok hv
      simp only [fevalA, hw] at ha hb
      cases ha; cases hb
      rw [value_eq_refl hO P hpw] at hs
      cases hs
      rw [isTrue_eq ht]; simp [fevalA]
    | _ => simp at hm
  · cases h

section
open Inox.Lowered (exprEq exprEq_eq)

/-- Whether a type is `IntegerType` (possibly wrapped in refinements). -/
def isIntTy : Ty → Bool
  | .IntegerType => true
  | .RefinementType _ t _ => isIntTy t
  | _ => false

theorem ofTy_int {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {w : Value}, isIntTy T = true → OfTy cs ss T w → ∃ i : Int, w = .IntV i
  | .IntegerType, _, _, .int i => ⟨i, rfl⟩
  | .RefinementType _ _ _, _, h, .refine hw => by simp [isIntTy] at h; exact ofTy_int h hw

/-- Whether the facts guarantee that `x` has integer type. -/
def intVar (Fs : List Fact) (x : Id) : Bool :=
  Fs.any fun | .typed y T => y == x && isIntTy T | _ => false

/-- Expressions whose successful evaluations are guaranteed to be `Value.IntV`. -/
def intShaped (Fs : List Fact) : Expr → Bool
  | .IntegerLiteral _ | .BVToInt _ | .StringLength _ => true
  | .Variable x => intVar Fs x
  | .UMinus a => intShaped Fs a
  | .Plus a b | .Minus a b | .Times a b
  | .Division a b | .Remainder a b | .Modulo a b => intShaped Fs a || intShaped Fs b
  | .IfExpr _ a b => intShaped Fs a && intShaped Fs b
  | _ => false

theorem intShaped_int {O : Oracle} {P : Program} {Fs : List Fact} {fuel : Int} {env : Env}
    (hFs : ∀ f ∈ Fs, f.Holds O P fuel env) :
    ∀ {e : Expr} {v : Value}, intShaped Fs e = true →
      feval noGraph O P fuel env e = .Ok v → ∃ i : Int, v = .IntV i
  | .IntegerLiteral i, _, _, hv => by simp [fevalA] at hv; exact ⟨i, hv.symm⟩
  | .BVToInt a, _, _, hv => by
    simp only [fevalA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases va <;> simp at hv
      next s w x => exact ⟨bv_int s w x, hv.symm⟩
  | .StringLength a, _, _, hv => by
    simp only [fevalA, feval_stringA] at hv
    cases ha : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [ha] at hv; cases hv
    | OutOfFuel => rw [ha] at hv; cases hv
    | Ok va =>
      rw [ha] at hv
      cases va <;> simp at hv
      next cs => exact ⟨length cs, hv.symm⟩
  | .Variable x, v, h, hv => by
    obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp h
    cases f with
    | typed y T =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hfx
      have hyx := hfx.1; subst hyx
      obtain ⟨w, hl, ho⟩ := hFs _ hf
      simp only [fevalA] at hv
      rw [hl] at hv; cases hv
      exact ofTy_int hfx.2 ho
    | _ => simp at hfx
  | .UMinus a, v, h, hv => by
    simp only [intShaped] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      obtain ⟨i, rfl⟩ := intShaped_int hFs h hav
      simp [arith_neg] at hv; exact ⟨-i, hv.symm⟩
  | .Plus a b, v, h, hv => by
    simp only [intShaped, Bool.or_eq_true] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        rcases h with h | h
        · obtain ⟨ia, rfl⟩ := intShaped_int hFs h hav
          cases vb <;> simp [arith_plus] at hv
          next ib => exact ⟨ia + ib, hv.symm⟩
        · obtain ⟨ib, rfl⟩ := intShaped_int hFs h hbv
          cases va <;> simp [arith_plus] at hv
          next ia => exact ⟨ia + ib, hv.symm⟩
  | .Minus a b, v, h, hv => by
    simp only [intShaped, Bool.or_eq_true] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        rcases h with h | h
        · obtain ⟨ia, rfl⟩ := intShaped_int hFs h hav
          cases vb <;> simp [arith_minus] at hv
          next ib => exact ⟨ia - ib, hv.symm⟩
        · obtain ⟨ib, rfl⟩ := intShaped_int hFs h hbv
          cases va <;> simp [arith_minus] at hv
          next ia => exact ⟨ia - ib, hv.symm⟩
  | .Times a b, v, h, hv => by
    simp only [intShaped, Bool.or_eq_true] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        rcases h with h | h
        · obtain ⟨ia, rfl⟩ := intShaped_int hFs h hav
          cases vb <;> simp [arith_times] at hv
          next ib => exact ⟨ia * ib, hv.symm⟩
        · obtain ⟨ib, rfl⟩ := intShaped_int hFs h hbv
          cases va <;> simp [arith_times] at hv
          next ia => exact ⟨ia * ib, hv.symm⟩
  | .Division a b, v, h, hv => by
    simp only [intShaped, Bool.or_eq_true] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        rcases h with h | h
        · obtain ⟨ia, rfl⟩ := intShaped_int hFs h hav
          cases vb with
          | IntV ib => simp only [arith_div] at hv; split at hv <;> simp at hv; exact ⟨ia / ib, hv.symm⟩
          | _ => simp [arith_div] at hv
        · obtain ⟨ib, rfl⟩ := intShaped_int hFs h hbv
          cases va with
          | IntV ia => simp only [arith_div] at hv; split at hv <;> simp at hv; exact ⟨ia / ib, hv.symm⟩
          | _ => simp [arith_div] at hv
  | .Remainder a b, v, h, hv => by
    simp only [intShaped, Bool.or_eq_true] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        rcases h with h | h
        · obtain ⟨ia, rfl⟩ := intShaped_int hFs h hav
          cases vb with
          | IntV ib => simp only [arith_rem] at hv; split at hv <;> simp at hv; exact ⟨ia % ib, hv.symm⟩
          | _ => simp [arith_rem] at hv
        · obtain ⟨ib, rfl⟩ := intShaped_int hFs h hbv
          cases va with
          | IntV ia => simp only [arith_rem] at hv; split at hv <;> simp at hv; exact ⟨ia % ib, hv.symm⟩
          | _ => simp [arith_rem] at hv
  | .Modulo a b, v, h, hv => by
    simp only [intShaped, Bool.or_eq_true] at h
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        rcases h with h | h
        · obtain ⟨ia, rfl⟩ := intShaped_int hFs h hav
          cases vb with
          | IntV ib => simp only [arith_mod] at hv; split at hv <;> simp at hv; exact ⟨ia % ib, hv.symm⟩
          | _ => simp [arith_mod] at hv
        · obtain ⟨ib, rfl⟩ := intShaped_int hFs h hbv
          cases va with
          | IntV ia => simp only [arith_mod] at hv; split at hv <;> simp at hv; exact ⟨ia % ib, hv.symm⟩
          | _ => simp [arith_mod] at hv
  | .IfExpr c a b, v, h, hv => by
    simp only [intShaped, Bool.and_eq_true] at h
    simp only [fevalA] at hv
    split at hv
    · split at hv
      · exact intShaped_int hFs h.1 hv
      · exact intShaped_int hFs h.2 hv
    · cases hv
    · cases hv

/-- Evaluates ground integer arithmetic expressions. -/
def intConstEval : Expr → Option Int
  | .IntegerLiteral i => some i
  | .UMinus a =>
    match intConstEval a with
    | some ia => some (0 - ia)
    | none => none
  | .Plus a b =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => some (ia + ib)
    | _, _ => none
  | .Minus a b =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => some (ia - ib)
    | _, _ => none
  | .Times a b =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => some (ia * ib)
    | _, _ => none
  | .Division a b =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => if ib == 0 then none else some (ia / ib)
    | _, _ => none
  | .Remainder a b =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => if ib == 0 then none else some (ia % ib)
    | _, _ => none
  | .Modulo a b =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => if ib == 0 then none else some (ia % ib)
    | _, _ => none
  | _ => none

theorem intConstEval_eval {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {e : Expr} {i : Int}, intConstEval e = some i →
      feval noGraph O P fuel env e = .Ok (.IntV i)
  | .IntegerLiteral _, _, h => by simp [intConstEval] at h; subst h; simp [fevalA]
  | .UMinus a, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a with
    | none => simp [ha] at h
    | some ia =>
      simp only [ha, Option.some.injEq] at h; subst h
      simp only [fevalA, intConstEval_eval ha, arith_neg]
  | .Plus a b, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h
    subst h
    simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_plus]
  | .Minus a b, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h
    subst h
    simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_minus]
  | .Times a b, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h
    subst h
    simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_times]
  | .Division a b, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h
    obtain ⟨hne, rfl⟩ := h
    simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_div, hne, ↓reduceDIte]
  | .Remainder a b, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h
    obtain ⟨hne, rfl⟩ := h
    simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_rem, hne, ↓reduceDIte]
  | .Modulo a b, i, h => by
    unfold intConstEval at h
    cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h
    obtain ⟨hne, rfl⟩ := h
    simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_mod, hne, ↓reduceDIte]

/-- Constant folding for ground integer arithmetic and comparisons under `"arith"`. -/
def intFold (_ : List Fact) (t t' : Expr) : Bool :=
  (match intConstEval t, intConstEval t' with
  | some i, some j => i == j
  | _, _ => false) ||
  (match t, t' with
  | .LessThan a b, .BooleanLiteral r =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => decide (ia < ib) == r
    | _, _ => false
  | .GreaterThan a b, .BooleanLiteral r =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => decide (ib < ia) == r
    | _, _ => false
  | .LessEquals a b, .BooleanLiteral r =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => decide (ia ≤ ib) == r
    | _, _ => false
  | .GreaterEquals a b, .BooleanLiteral r =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => decide (ib ≤ ia) == r
    | _, _ => false
  | .Equals a b, .BooleanLiteral r =>
    match intConstEval a, intConstEval b with
    | some ia, some ib => decide (ia = ib) == r
    | _, _ => false
  | _, _ => false)

theorem intFold_refines {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : intFold Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v _ hv
  unfold intFold at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · cases hc : intConstEval t with
    | none => simp [hc] at h1
    | some i =>
      cases hc' : intConstEval t' with
      | none => simp [hc, hc'] at h1
      | some j =>
        simp only [hc, hc', beq_iff_eq] at h1; subst h1
        rw [intConstEval_eval hc] at hv; cases hv
        exact intConstEval_eval hc'
  · split at h2
    · next a b r =>
      cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h2
      next ia ib =>
      subst h2
      simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_lt] at hv
      cases hv; simp [fevalA]
    · next a b r =>
      cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h2
      next ia ib =>
      subst h2
      simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_lt] at hv
      cases hv; simp [fevalA]
    · next a b r =>
      cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h2
      next ia ib =>
      subst h2
      simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_le, arith_lt] at hv
      have hdec : (!decide (ib < ia)) = decide (ia ≤ ib) := by
        cases hlt : decide (ib < ia) <;> simp_all
      rw [hdec] at hv; cases hv; simp [fevalA]
    · next a b r =>
      cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h2
      next ia ib =>
      subst h2
      simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, arith_le, arith_lt] at hv
      have hdec : (!decide (ia < ib)) = decide (ib ≤ ia) := by
        cases hlt : decide (ia < ib) <;> simp_all
      rw [hdec] at hv; cases hv; simp [fevalA]
    · next a b r =>
      cases ha : intConstEval a <;> cases hb : intConstEval b <;> simp [ha, hb] at h2
      next ia ib =>
      classical
      subst h2
      simp only [fevalA, intConstEval_eval ha, intConstEval_eval hb, hO.value_eq] at hv
      have hdec : decide (Value.IntV ia = Value.IntV ib) = decide (ia = ib) := by
        by_cases he : ia = ib <;> simp [he]
      rw [hdec] at hv; cases hv; simp [fevalA]
    · cases h2

/-- Algebraic integer arithmetic identities and `intShaped` self-comparisons under `"arith"`. -/
def intArith (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Plus a b =>
    (exprEq 1000 a (.IntegerLiteral 0) && exprEq 1000 b t') ||
    (exprEq 1000 b (.IntegerLiteral 0) && exprEq 1000 a t') ||
    (match b with | .UMinus y => (intShaped Fs a || intShaped Fs y) && exprEq 1000 (.Minus a y) t' | _ => false) ||
    (match a with | .UMinus y => (intShaped Fs y || intShaped Fs b) && exprEq 1000 (.Minus b y) t' | _ => false) ||
    (match a with | .UMinus x => intShaped Fs x && exprEq 1000 x b && exprEq 1000 (.IntegerLiteral 0) t' | _ => false) ||
    (match b with | .UMinus y => intShaped Fs a && exprEq 1000 a y && exprEq 1000 (.IntegerLiteral 0) t' | _ => false) ||
    (match a with
    | .Minus x y => intShaped Fs x && intShaped Fs y && exprEq 1000 y b && exprEq 1000 x t'
    | _ => false) ||
    (match a, b with
    | .Plus x (.IntegerLiteral i), .IntegerLiteral j =>
      intShaped Fs x && exprEq 1000 (.Plus x (.IntegerLiteral (i + j))) t'
    | .Plus (.IntegerLiteral i) x, .IntegerLiteral j =>
      intShaped Fs x && exprEq 1000 (.Plus x (.IntegerLiteral (i + j))) t'
    | .Minus x (.IntegerLiteral i), .IntegerLiteral j =>
      intShaped Fs x && exprEq 1000 (.Plus x (.IntegerLiteral (j - i))) t'
    | _, _ => false)
  | .Minus a b =>
    (exprEq 1000 b (.IntegerLiteral 0) && exprEq 1000 a t') ||
    (exprEq 1000 a (.IntegerLiteral 0) && exprEq 1000 (.UMinus b) t') ||
    (intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.IntegerLiteral 0) t') ||
    (match b with | .UMinus y => (intShaped Fs a || intShaped Fs y) && exprEq 1000 (.Plus a y) t' | _ => false) ||
    (match a with
    | .Plus x y =>
      intShaped Fs x && intShaped Fs y &&
      ((exprEq 1000 y b && exprEq 1000 x t') || (exprEq 1000 x b && exprEq 1000 y t'))
    | _ => false) ||
    (match a, b with
    | .Plus x (.IntegerLiteral i), .IntegerLiteral j =>
      intShaped Fs x && exprEq 1000 (.Plus x (.IntegerLiteral (i - j))) t'
    | .Plus (.IntegerLiteral i) x, .IntegerLiteral j =>
      intShaped Fs x && exprEq 1000 (.Plus x (.IntegerLiteral (i - j))) t'
    | .Minus x (.IntegerLiteral i), .IntegerLiteral j =>
      intShaped Fs x && exprEq 1000 (.Minus x (.IntegerLiteral (i + j))) t'
    | _, _ => false)
  | .Times a b =>
    (exprEq 1000 a (.IntegerLiteral 0) && exprEq 1000 (.IntegerLiteral 0) t') ||
    (exprEq 1000 b (.IntegerLiteral 0) && exprEq 1000 (.IntegerLiteral 0) t') ||
    (exprEq 1000 a (.IntegerLiteral 1) && exprEq 1000 b t') ||
    (exprEq 1000 b (.IntegerLiteral 1) && exprEq 1000 a t') ||
    (exprEq 1000 a (.IntegerLiteral (-1)) && exprEq 1000 (.UMinus b) t') ||
    (exprEq 1000 b (.IntegerLiteral (-1)) && exprEq 1000 (.UMinus a) t')
  | .Division a b =>
    (exprEq 1000 b (.IntegerLiteral 1) && exprEq 1000 a t') ||
    (exprEq 1000 a (.IntegerLiteral 0) && exprEq 1000 (.IntegerLiteral 0) t') ||
    (intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.IntegerLiteral 1) t')
  | .Remainder a b =>
    (exprEq 1000 b (.IntegerLiteral 1) && exprEq 1000 (.IntegerLiteral 0) t') ||
    (exprEq 1000 a (.IntegerLiteral 0) && exprEq 1000 (.IntegerLiteral 0) t')
  | .Modulo a b =>
    (exprEq 1000 b (.IntegerLiteral 1) && exprEq 1000 (.IntegerLiteral 0) t') ||
    (exprEq 1000 a (.IntegerLiteral 0) && exprEq 1000 (.IntegerLiteral 0) t')
  | .UMinus a =>
    (match a with | .UMinus x => intShaped Fs x && exprEq 1000 x t' | _ => false)
  | .LessThan a b => intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.BooleanLiteral false) t'
  | .GreaterThan a b => intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.BooleanLiteral false) t'
  | .LessEquals a b => intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.BooleanLiteral true) t'
  | .GreaterEquals a b => intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.BooleanLiteral true) t'
  | .Equals a b => intShaped Fs a && exprEq 1000 a b && exprEq 1000 (.BooleanLiteral true) t'
  | _ => false

theorem intArith_refines {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : intArith Fs t t' = true) : Refines O P Fs t t' := by
  intro fuel env v hFs hv
  unfold intArith at h
  split at h
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((((⟨ha, hb⟩ | ⟨hb, ha⟩) | hnegR) | hnegL) | hcanL) | hcanR) | hmc) | hassoc)
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ hb]
      simp only [fevalA] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_plus] at hv; subst hv; rfl
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ha]
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_plus] at hv; subst hv; rfl
    · split at hnegR
      · next y =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hnegR
        rw [← exprEq_eq _ _ _ hnegR.2]
        simp only [fevalA] at hv ⊢
        cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
        | Stuck => rw [hav] at hv; cases hv
        | OutOfFuel => rw [hav] at hv; cases hv
        | Ok va =>
          rw [hav] at hv
          cases hyv : fevalA (asmC noGraph O P) noGraph O P fuel env y with
          | Stuck => rw [hyv] at hv; simp at hv
          | OutOfFuel => rw [hyv] at hv; simp at hv
          | Ok vy =>
            rw [hyv] at hv
            rcases hnegR.1 with hs | hs
            · obtain ⟨ia, rfl⟩ := intShaped_int hFs hs hav
              cases vy <;> simp [arith_neg, arith_plus, bv] at hv
              next iy => cases hv; simp [arith_minus]; omega
            · obtain ⟨iy, rfl⟩ := intShaped_int hFs hs hyv
              cases va <;> simp [arith_neg, arith_plus] at hv
              next ia => cases hv; simp [arith_minus]; omega
      · cases hnegR
    · split at hnegL
      · next y =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hnegL
        rw [← exprEq_eq _ _ _ hnegL.2]
        simp only [fevalA] at hv ⊢
        cases hyv : fevalA (asmC noGraph O P) noGraph O P fuel env y with
        | Stuck => rw [hyv] at hv; cases hv
        | OutOfFuel => rw [hyv] at hv; cases hv
        | Ok vy =>
          rw [hyv] at hv
          cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
          | Stuck => rw [hbv] at hv; cases vy <;> simp [arith_neg, bv] at hv
          | OutOfFuel => rw [hbv] at hv; cases vy <;> simp [arith_neg, bv] at hv
          | Ok vb =>
            rw [hbv] at hv
            rcases hnegL.1 with hs | hs
            · obtain ⟨iy, rfl⟩ := intShaped_int hFs hs hyv
              cases vb <;> simp [arith_neg, arith_plus, bv] at hv
              next ib => cases hv; simp [arith_minus]; omega
            · obtain ⟨ib, rfl⟩ := intShaped_int hFs hs hbv
              cases vy <;> simp [arith_neg, arith_plus, bv] at hv
              next iy => cases hv; simp [arith_minus]; omega
      · cases hnegL
    · split at hcanL
      · next x =>
        simp only [Bool.and_eq_true] at hcanL
        have hxb := exprEq_eq _ _ _ hcanL.1.2; subst hxb
        rw [← exprEq_eq _ _ _ hcanL.2]
        simp only [fevalA] at hv
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hcanL.1.1 hxv
          simp [arith_neg, arith_plus] at hv
          cases hv; simp [fevalA]; omega
      · cases hcanL
    · split at hcanR
      · next y =>
        simp only [Bool.and_eq_true] at hcanR
        have hay := exprEq_eq _ _ _ hcanR.1.2; subst hay
        rw [← exprEq_eq _ _ _ hcanR.2]
        simp only [fevalA] at hv
        cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
        | Stuck => rw [hav] at hv; cases hv
        | OutOfFuel => rw [hav] at hv; cases hv
        | Ok va =>
          rw [hav] at hv
          obtain ⟨ia, rfl⟩ := intShaped_int hFs hcanR.1.1 hav
          simp [arith_neg, arith_plus] at hv
          cases hv; simp [fevalA]; omega
      · cases hcanR
    · split at hmc
      · next x y =>
        simp only [Bool.and_eq_true] at hmc
        have hyb := exprEq_eq _ _ _ hmc.1.2; subst hyb
        rw [← exprEq_eq _ _ _ hmc.2]
        simp only [fevalA] at hv
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          cases hyv : fevalA (asmC noGraph O P) noGraph O P fuel env y with
          | Stuck => rw [hyv] at hv; simp at hv
          | OutOfFuel => rw [hyv] at hv; simp at hv
          | Ok vy =>
            rw [hyv] at hv
            obtain ⟨ix, rfl⟩ := intShaped_int hFs hmc.1.1.1 hxv
            obtain ⟨iy, rfl⟩ := intShaped_int hFs hmc.1.1.2 hyv
            simp [arith_minus, arith_plus] at hv
            subst hv; rfl
      · cases hmc
    · split at hassoc
      · next x i j =>
        simp only [Bool.and_eq_true] at hassoc
        rw [← exprEq_eq _ _ _ hassoc.2]
        simp only [fevalA] at hv ⊢
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hassoc.1 hxv
          simp [arith_plus] at hv ⊢; cases hv; simp; omega
      · next x i j =>
        simp only [Bool.and_eq_true] at hassoc
        rw [← exprEq_eq _ _ _ hassoc.2]
        simp only [fevalA] at hv ⊢
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hassoc.1 hxv
          simp [arith_plus] at hv ⊢; cases hv; simp; omega
      · next x i j =>
        simp only [Bool.and_eq_true] at hassoc
        rw [← exprEq_eq _ _ _ hassoc.2]
        simp only [fevalA] at hv ⊢
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hassoc.1 hxv
          simp [arith_minus, arith_plus] at hv ⊢; cases hv; simp; omega
      · cases hassoc
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((⟨hb, ha⟩ | ⟨ha, hb⟩) | ⟨⟨hs, hab⟩, ht'⟩) | hneg) | hpc) | hassoc)
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ha]
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_minus] at hv; subst hv; rfl
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ hb]
      simp only [fevalA] at hv ⊢
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_minus, arith_neg] at hv ⊢ <;> exact hv
    · have hab' := exprEq_eq _ _ _ hab; subst hab'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        obtain ⟨ia, rfl⟩ := intShaped_int hFs hs hav
        simp [arith_minus] at hv; subst hv; simp [fevalA]
    · split at hneg
      · next y =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hneg
        rw [← exprEq_eq _ _ _ hneg.2]
        simp only [fevalA] at hv ⊢
        cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
        | Stuck => rw [hav] at hv; cases hv
        | OutOfFuel => rw [hav] at hv; cases hv
        | Ok va =>
          rw [hav] at hv
          cases hyv : fevalA (asmC noGraph O P) noGraph O P fuel env y with
          | Stuck => rw [hyv] at hv; simp at hv
          | OutOfFuel => rw [hyv] at hv; simp at hv
          | Ok vy =>
            rw [hyv] at hv
            rcases hneg.1 with hs | hs
            · obtain ⟨ia, rfl⟩ := intShaped_int hFs hs hav
              cases vy <;> simp [arith_neg, arith_minus, bv] at hv
              next iy => cases hv; simp [arith_plus]
            · obtain ⟨iy, rfl⟩ := intShaped_int hFs hs hyv
              cases va <;> simp [arith_neg, arith_minus, bv] at hv
              next ia => cases hv; simp [arith_plus]
      · cases hneg
    · split at hpc
      · next x y =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hpc
        rcases hpc with ⟨⟨hx, hy⟩, ⟨hyb, hxt'⟩ | ⟨hxb, hyt'⟩⟩
        · have hyb' := exprEq_eq _ _ _ hyb; subst hyb'
          rw [← exprEq_eq _ _ _ hxt']
          simp only [fevalA] at hv
          cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
          | Stuck => rw [hxv] at hv; cases hv
          | OutOfFuel => rw [hxv] at hv; cases hv
          | Ok vx =>
            rw [hxv] at hv
            cases hyv : fevalA (asmC noGraph O P) noGraph O P fuel env y with
            | Stuck => rw [hyv] at hv; simp at hv
            | OutOfFuel => rw [hyv] at hv; simp at hv
            | Ok vy =>
              rw [hyv] at hv
              obtain ⟨ix, rfl⟩ := intShaped_int hFs hx hxv
              obtain ⟨iy, rfl⟩ := intShaped_int hFs hy hyv
              simp [arith_plus, arith_minus] at hv
              subst hv; rfl
        · have hxb' := exprEq_eq _ _ _ hxb; subst hxb'
          rw [← exprEq_eq _ _ _ hyt']
          simp only [fevalA] at hv
          cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
          | Stuck => rw [hxv] at hv; cases hv
          | OutOfFuel => rw [hxv] at hv; cases hv
          | Ok vx =>
            rw [hxv] at hv
            cases hyv : fevalA (asmC noGraph O P) noGraph O P fuel env y with
            | Stuck => rw [hyv] at hv; simp at hv
            | OutOfFuel => rw [hyv] at hv; simp at hv
            | Ok vy =>
              rw [hyv] at hv
              obtain ⟨ix, rfl⟩ := intShaped_int hFs hx hxv
              obtain ⟨iy, rfl⟩ := intShaped_int hFs hy hyv
              simp [arith_plus, arith_minus] at hv
              cases hv; simp; omega
      · cases hpc
    · split at hassoc
      · next x i j =>
        simp only [Bool.and_eq_true] at hassoc
        rw [← exprEq_eq _ _ _ hassoc.2]
        simp only [fevalA] at hv ⊢
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hassoc.1 hxv
          simp [arith_plus, arith_minus] at hv ⊢; cases hv; simp; omega
      · next x i j =>
        simp only [Bool.and_eq_true] at hassoc
        rw [← exprEq_eq _ _ _ hassoc.2]
        simp only [fevalA] at hv ⊢
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hassoc.1 hxv
          simp [arith_plus, arith_minus] at hv ⊢; cases hv; simp; omega
      · next x i j =>
        simp only [Bool.and_eq_true] at hassoc
        rw [← exprEq_eq _ _ _ hassoc.2]
        simp only [fevalA] at hv ⊢
        cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
        | Stuck => rw [hxv] at hv; cases hv
        | OutOfFuel => rw [hxv] at hv; cases hv
        | Ok vx =>
          rw [hxv] at hv
          obtain ⟨ix, rfl⟩ := intShaped_int hFs hassoc.1 hxv
          simp [arith_minus] at hv ⊢; cases hv; simp; omega
      · cases hassoc
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((⟨ha, ht'⟩ | ⟨hb, ht'⟩) | ⟨ha, hb⟩) | ⟨hb, ha⟩) | ⟨ha, hb⟩) | ⟨hb, ha⟩)
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_times] at hv; subst hv; simp [fevalA]
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_times] at hv; subst hv; simp [fevalA]
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ hb]
      simp only [fevalA] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_times] at hv; subst hv; rfl
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ha]
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_times] at hv; subst hv; rfl
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ hb]
      simp only [fevalA] at hv ⊢
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_times, arith_neg] at hv ⊢
        next ib => cases hv; simp
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ha]
      simp only [fevalA] at hv ⊢
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_times, arith_neg] at hv ⊢
        next ia => cases hv; simp
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨hb, ha⟩ | ⟨ha, ht'⟩) | ⟨⟨hs, hab⟩, ht'⟩
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ha]
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_div] at hv; subst hv; rfl
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_div] at hv
        next ib => split at hv <;> simp at hv; cases hv; simp [fevalA]
    · have hab' := exprEq_eq _ _ _ hab; subst hab'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        obtain ⟨ia, rfl⟩ := intShaped_int hFs hs hav
        simp [arith_div] at hv
        split at hv
        · cases hv
        · next hne =>
          simp only [Result.Ok.injEq] at hv; subst hv
          rw [Int.ediv_self hne]; simp [fevalA]
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hb, ht'⟩ | ⟨ha, ht'⟩
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_rem] at hv
        subst hv; simp [fevalA]
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_rem] at hv
        next ib => split at hv <;> simp at hv; cases hv; simp [fevalA]
  · next a b =>
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hb, ht'⟩ | ⟨ha, ht'⟩
    · have hb' := exprEq_eq _ _ _ hb; subst hb'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
      | Stuck => rw [hav] at hv; cases hv
      | OutOfFuel => rw [hav] at hv; cases hv
      | Ok va =>
        rw [hav] at hv
        cases va <;> simp [arith_mod] at hv
        subst hv; simp [fevalA]
    · have ha' := exprEq_eq _ _ _ ha; subst ha'
      rw [← exprEq_eq _ _ _ ht']
      simp only [fevalA] at hv
      cases hbv : fevalA (asmC noGraph O P) noGraph O P fuel env b with
      | Stuck => rw [hbv] at hv; cases hv
      | OutOfFuel => rw [hbv] at hv; cases hv
      | Ok vb =>
        rw [hbv] at hv
        cases vb <;> simp [arith_mod] at hv
        next ib => split at hv <;> simp at hv; cases hv; simp [fevalA]
  · next a =>
    split at h
    · next x =>
      simp only [Bool.and_eq_true] at h
      rw [← exprEq_eq _ _ _ h.2]
      simp only [fevalA] at hv
      cases hxv : fevalA (asmC noGraph O P) noGraph O P fuel env x with
      | Stuck => rw [hxv] at hv; cases hv
      | OutOfFuel => rw [hxv] at hv; cases hv
      | Ok vx =>
        rw [hxv] at hv
        obtain ⟨ix, rfl⟩ := intShaped_int hFs h.1 hxv
        simp [arith_neg] at hv
        subst hv; rfl
    · cases h
  · next a b =>
    simp only [Bool.and_eq_true] at h
    have hab := exprEq_eq _ _ _ h.1.2; subst hab
    rw [← exprEq_eq _ _ _ h.2]
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      obtain ⟨ia, rfl⟩ := intShaped_int hFs h.1.1 hav
      have hlt : ¬ ia < ia := by omega
      simp [arith_lt, hlt] at hv; subst hv; simp [fevalA]
  · next a b =>
    simp only [Bool.and_eq_true] at h
    have hab := exprEq_eq _ _ _ h.1.2; subst hab
    rw [← exprEq_eq _ _ _ h.2]
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      obtain ⟨ia, rfl⟩ := intShaped_int hFs h.1.1 hav
      have hlt : ¬ ia < ia := by omega
      simp [arith_lt, hlt] at hv; subst hv; simp [fevalA]
  · next a b =>
    simp only [Bool.and_eq_true] at h
    have hab := exprEq_eq _ _ _ h.1.2; subst hab
    rw [← exprEq_eq _ _ _ h.2]
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      obtain ⟨ia, rfl⟩ := intShaped_int hFs h.1.1 hav
      have hlt : ¬ ia < ia := by omega
      simp [arith_le, arith_lt, hlt] at hv; subst hv; simp [fevalA]
  · next a b =>
    simp only [Bool.and_eq_true] at h
    have hab := exprEq_eq _ _ _ h.1.2; subst hab
    rw [← exprEq_eq _ _ _ h.2]
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      obtain ⟨ia, rfl⟩ := intShaped_int hFs h.1.1 hav
      have hlt : ¬ ia < ia := by omega
      simp [arith_le, arith_lt, hlt] at hv; subst hv; simp [fevalA]
  · next a b =>
    classical
    simp only [Bool.and_eq_true] at h
    have hab := exprEq_eq _ _ _ h.1.2; subst hab
    rw [← exprEq_eq _ _ _ h.2]
    simp only [fevalA] at hv
    cases hav : fevalA (asmC noGraph O P) noGraph O P fuel env a with
    | Stuck => rw [hav] at hv; cases hv
    | OutOfFuel => rw [hav] at hv; cases hv
    | Ok va =>
      rw [hav] at hv
      obtain ⟨ia, rfl⟩ := intShaped_int hFs h.1.1 hav
      simp [hO.value_eq] at hv; subst hv; simp [fevalA]
  · cases h

end

end Inox.Steps.Arith
