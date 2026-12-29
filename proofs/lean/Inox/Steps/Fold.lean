/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# Steps of the rule `fold`

Inox's simplifier records as `fold` what the constructors of equalities and arithmetic make of
terms that are not integers, where `arith` records what they make of integers. An equality of two
literals of a primitive type is `true` where they are the same and `false` otherwise (`foldEq`):
the equality of the semantics compares the values of these types by identity, and a literal of a
real has the value of its fraction in lowest terms, as `1.0` and `2/2` both do.
-/

namespace Inox.Steps.Fold

open Inox.Semantics Inox.Simplified Inox.Lowered

def rmEq : RoundingMode → RoundingMode → Bool
  | .RNE, .RNE | .RNA, .RNA | .RTP, .RTP | .RTN, .RTN | .RTZ, .RTZ => true
  | _, _ => false

theorem rmEq_eq : ∀ {a b : RoundingMode}, rmEq a b = true → a = b
  | .RNE, .RNE, _ | .RNA, .RNA, _ | .RTP, .RTP, _ | .RTN, .RTN, _ | .RTZ, .RTZ, _ => rfl

theorem rmEq_iff {a b : RoundingMode} : rmEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [rmEq]

/-- Whether two values of a primitive type are the same, as the equality of the semantics compares
them, or `none` for other values. -/
def primEq : Value → Value → Option Bool
  | .IntV a, .IntV b => some (a == b)
  | .BoolV a, .BoolV b => some (a == b)
  | .CharV a, .CharV b => some (a == b)
  | .StringV a, .StringV b => some (a == b)
  | .RealV a b, .RealV c d => some (a == c && b == d)
  | .BVV s w x, .BVV t v y => some (s == t && w == v && x == y)
  | .FPV e s x, .FPV e' s' x' => some (e == e' && s == s' && x == x')
  | .UnitV, .UnitV => some true
  | .RoundingModeV a, .RoundingModeV b => some (rmEq a b)
  | _, _ => none

/-- The value of a literal, which it has in every environment. -/
def litVal (e : Expr) : Option Value :=
  match e with
  | .CharLiteral c => some (.CharV c)
  | .FractionLiteral n d => okOf (real n d)
  | e => geval 100 e

theorem litVal_fp (e s x : Int) :
    litVal (.FPLiteral e s x) = some (.FPV e s (fp_canonical e s x)) := rfl

theorem litVal_unit : litVal .UnitLiteral = some .UnitV := rfl

theorem litVal_rm_rne : litVal .RoundNearestTiesToEven = some (.RoundingModeV .RNE) := rfl
theorem litVal_rm_rna : litVal .RoundNearestTiesToAway = some (.RoundingModeV .RNA) := rfl
theorem litVal_rm_rtp : litVal .RoundTowardPositive = some (.RoundingModeV .RTP) := rfl
theorem litVal_rm_rtn : litVal .RoundTowardNegative = some (.RoundingModeV .RTN) := rfl
theorem litVal_rm_rtz : litVal .RoundTowardZero = some (.RoundingModeV .RTZ) := rfl

theorem fp_canonical_nan {e s x : Int} (h : fp_nan e s x = true) :
    fp_canonical e s x = fp_nan_bits e s := by
  simp [fp_canonical, h]

theorem fp_canonical_not_nan {e s x : Int} (h : fp_nan e s x = false) :
    fp_canonical e s x = x := by
  simp [fp_canonical, h]

theorem fp_nan_eq {e s x y : Int} (hx : fp_nan e s x = true) (hy : fp_nan e s y = true) :
    fp_canonical e s x = fp_canonical e s y := by
  rw [fp_canonical_nan hx, fp_canonical_nan hy]

/-- `fold` of an equality of literals: its value. -/
def foldEq (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Equals a b, .BooleanLiteral r =>
    match litVal a, litVal b with
    | some va, some vb => primEq va vb == some r
    | _, _ => false
  | _, _ => false

theorem primEq_spec : ∀ {a b : Value} {r : Bool}, primEq a b = some r → (r = true ↔ a = b) := by
  intro a b r h
  cases a <;> cases b <;> simp only [primEq, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [and_assoc, rmEq_iff]

open Classical in
theorem primEq_value_eq {O : Oracle} (hO : O.Sound) (P : Program) (fuel : Int) {a b : Value}
    {r : Bool} (h : primEq a b = some r) : O.value_eq P fuel a b = .Ok r := by
  have hs := primEq_spec h
  have hr : decide (a = b) = r := by
    cases r
    · exact decide_eq_false fun e => by simpa using hs.2 e
    · exact decide_eq_true (hs.1 rfl)
  rw [hO.value_eq, ← hr]
  cases a <;> cases b <;> simp only [primEq, reduceCtorEq] at h <;> rfl

theorem litVal_eval {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound) {fuel : Int} {env : Env}
    {e : Expr} {v : Value} (h : litVal e = some v) : fevalA As noGraph O P fuel env e = .Ok v := by
  unfold litVal at h
  split at h
  · cases h; simp only [fevalA]
  · next n d =>
    simp only [fevalA]
    cases hr : real n d <;> simp_all [okOf]
  · exact geval_eval hO 100 _ h

theorem foldEq_refines {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : foldEq Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold foldEq at h
  split at h
  · next a b r =>
    split at h
    · next va vb ha hb =>
      have hr : primEq va vb = some r := by simpa using h
      simp only [fevalA, litVal_eval hO ha, litVal_eval hO hb, primEq_value_eq hO P fuel hr,
        Result.Ok.injEq] at hv
      subst hv
      simp only [fevalA]
    · cases h
  · cases h

def okRes {α : Type} : Result α → Option α
  | .Ok x => some x
  | _ => none

private theorem okRes_eq {α : Type} {r : Result α} {x : α} (h : okRes r = some x) : r = .Ok x := by
  cases r <;> simp [okRes] at h ⊢; exact h

/-- Computable equality check on literal values used by constant folding. -/
def foldLitEq : Value → Value → Bool
  | .IntV a, .IntV b => a == b
  | .BoolV a, .BoolV b => a == b
  | .CharV a, .CharV b => a == b
  | .StringV a, .StringV b => a == b
  | .RealV a b, .RealV a' b' => a == a' && b == b'
  | .BVV s w x, .BVV s' w' x' => s == s' && w == w' && x == x'
  | .FPV e s x, .FPV e' s' x' => e == e' && s == s' && x == x'
  | .UnitV, .UnitV => true
  | .RoundingModeV a, .RoundingModeV b => rmEq a b
  | _, _ => false

theorem foldLitEq_eq {v w : Value} (h : foldLitEq v w = true) : v = w := by
  unfold foldLitEq at h
  split at h
  · simp at h; rw [h]
  · simp at h; rw [h]
  · simp at h; rw [h]
  · simp at h; rw [h]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · rfl
  · rw [rmEq_eq h]
  · cases h

mutual
/-- Ground evaluator for `"fold"`, extending `geval` with `CharLiteral`, `UnitLiteral`, `UMinus`,
division/remainder/modulo, `StringLength`, `BVToInt`, `And`, `Or`, `Implies`, and comparisons. -/
def foldEval : Nat → Expr → Option Value
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .CharLiteral c => some (.CharV c)
    | .UnitLiteral => some .UnitV
    | .Plus a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => okRes (arith_plus va vb)
      | _, _ => none
    | .Minus a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => okRes (arith_minus va vb)
      | _, _ => none
    | .Times a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => okRes (arith_times va vb)
      | _, _ => none
    | .Division a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => okRes (arith_div va vb)
      | _, _ => none
    | .Remainder a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => okRes (arith_rem va vb)
      | _, _ => none
    | .Modulo a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => okRes (arith_mod va vb)
      | _, _ => none
    | .UMinus a =>
      match foldEval n a with
      | some va => okRes (arith_neg va)
      | none => none
    | .LessThan a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => (okRes (arith_lt va vb)).map .BoolV
      | _, _ => none
    | .GreaterThan a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => (okRes (arith_lt vb va)).map .BoolV
      | _, _ => none
    | .LessEquals a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => (okRes (arith_le va vb)).map .BoolV
      | _, _ => none
    | .GreaterEquals a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => (okRes (arith_le vb va)).map .BoolV
      | _, _ => none
    | .Not a =>
      match foldEval n a with
      | some (.BoolV b) => some (.BoolV (!b))
      | _ => none
    | .And es =>
      match foldAnd n es with
      | some b => some (.BoolV b)
      | none => none
    | .Or es =>
      match foldOr n es with
      | some b => some (.BoolV b)
      | none => none
    | .Implies a b =>
      match foldEval n a with
      | some (.BoolV false) => some (.BoolV true)
      | some (.BoolV true) =>
        match foldEval n b with
        | some (.BoolV r) => some (.BoolV r)
        | _ => none
      | _ => none
    | .Equals a b =>
      match foldEval n a, foldEval n b with
      | some va, some vb => (primEq va vb).map .BoolV
      | _, _ => none
    | .StringLength a =>
      match foldEval n a with
      | some (.StringV cs) => some (.IntV (length cs))
      | _ => none
    | .BVToInt a =>
      match foldEval n a with
      | some (.BVV s w x) => some (.IntV (bv_int s w x))
      | _ => none
    | .IfExpr c a b =>
      match foldEval n c with
      | some (.BoolV true) => foldEval n a
      | some (.BoolV false) => foldEval n b
      | _ => none
    | _ => geval 100 e

def foldAnd (n : Nat) : List Expr → Option Bool
  | [] => some true
  | e :: es =>
    match foldEval n e with
    | some (.BoolV false) => some false
    | some (.BoolV true) => foldAnd n es
    | _ => none

def foldOr (n : Nat) : List Expr → Option Bool
  | [] => some false
  | e :: es =>
    match foldEval n e with
    | some (.BoolV true) => some true
    | some (.BoolV false) => foldOr n es
    | _ => none
end

mutual
theorem foldEval_eval {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound) {fuel : Int} {env : Env} :
    ∀ n e {v : Value}, foldEval n e = some v → fevalA As noGraph O P fuel env e = .Ok v
  | 0, _, _, h => by simp [foldEval] at h
  | n + 1, e, v, h => by
    unfold foldEval at h
    split at h
    · cases h; simp [fevalA]
    · cases h; simp [fevalA]
    · next a b =>
      cases ha : foldEval n a <;> cases hb : foldEval n b <;> simp [ha, hb] at h
      simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq h]
    · next a b =>
      cases ha : foldEval n a <;> cases hb : foldEval n b <;> simp [ha, hb] at h
      simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq h]
    · next a b =>
      cases ha : foldEval n a <;> cases hb : foldEval n b <;> simp [ha, hb] at h
      simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq h]
    · next a b =>
      cases ha : foldEval n a <;> cases hb : foldEval n b <;> simp [ha, hb] at h
      simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq h]
    · next a b =>
      cases ha : foldEval n a <;> cases hb : foldEval n b <;> simp [ha, hb] at h
      simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq h]
    · next a b =>
      cases ha : foldEval n a <;> cases hb : foldEval n b <;> simp [ha, hb] at h
      simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq h]
    · next a =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        simp only [ha] at h
        simp only [fevalA, foldEval_eval hO n a ha, okRes_eq h]
    · next a b =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases hb : foldEval n b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          cases hr : okRes (arith_lt va vb) with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
            simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq hr]
    · next a b =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases hb : foldEval n b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          cases hr : okRes (arith_lt vb va) with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
            simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq hr]
    · next a b =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases hb : foldEval n b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          cases hr : okRes (arith_le va vb) with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
            simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq hr]
    · next a b =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases hb : foldEval n b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          cases hr : okRes (arith_le vb va) with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
            simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb, okRes_eq hr]
    · next a =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases va <;> simp [ha] at h
        next b =>
        rcases h with rfl
        simp only [fevalA, feval_boolA, foldEval_eval hO n a ha]
    · next es =>
      cases hb : foldAnd n es with
      | none => simp [hb] at h
      | some b =>
        simp only [hb, Option.some.injEq] at h; rcases h with rfl
        simp only [fevalA]
        exact foldAnd_eval hO n es hb
    · next es =>
      cases hb : foldOr n es with
      | none => simp [hb] at h
      | some b =>
        simp only [hb, Option.some.injEq] at h; rcases h with rfl
        simp only [fevalA]
        exact foldOr_eval hO n es hb
    · next a b =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases va <;> simp [ha] at h
        next ba =>
        cases ba
        · simp only [Option.some.injEq] at h; rcases h with rfl
          simp only [fevalA, feval_boolA, foldEval_eval hO n a ha, Bool.false_eq_true, ↓reduceDIte]
        · cases hb : foldEval n b with
          | none => simp [hb] at h
          | some vb =>
            cases vb <;> simp [hb] at h
            next bb =>
            rcases h with rfl
            simp only [fevalA, feval_boolA, foldEval_eval hO n a ha, ↓reduceDIte,
              foldEval_eval hO n b hb]
    · next a b =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases hb : foldEval n b with
        | none => simp [ha, hb] at h
        | some vb =>
          simp only [ha, hb] at h
          cases hr : primEq va vb with
          | none => simp [hr] at h
          | some r =>
            simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
            simp only [fevalA, foldEval_eval hO n a ha, foldEval_eval hO n b hb,
              primEq_value_eq hO P fuel hr]
    · next a =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases va <;> simp [ha] at h
        rcases h with rfl
        simp only [fevalA, feval_stringA, foldEval_eval hO n a ha]
    · next a =>
      cases ha : foldEval n a with
      | none => simp [ha] at h
      | some va =>
        cases va <;> simp [ha] at h
        rcases h with rfl
        simp only [fevalA, foldEval_eval hO n a ha]
    · next c a b =>
      cases hc : foldEval n c with
      | none => simp [hc] at h
      | some vc =>
        cases vc <;> simp [hc] at h
        next bc =>
        cases bc
        · simp only [fevalA, feval_boolA, foldEval_eval hO n c hc, Bool.false_eq_true, ↓reduceDIte]
          exact foldEval_eval hO n b h
        · simp only [fevalA, feval_boolA, foldEval_eval hO n c hc, ↓reduceDIte]
          exact foldEval_eval hO n a h
    · exact geval_eval hO 100 _ h

theorem foldAnd_eval {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound) {fuel : Int} {env : Env} :
    ∀ n es {b : Bool}, foldAnd n es = some b →
      feval_andA As noGraph O P fuel env es = .Ok (.BoolV b)
  | _, [], _, h => by simp [foldAnd] at h; subst h; simp [feval_andA]
  | n, e :: es, b, h => by
    unfold foldAnd at h
    cases he : foldEval n e with
    | none => simp [he] at h
    | some ve =>
      cases ve <;> simp [he] at h
      next be =>
      have hev := foldEval_eval (As := As) hO (P := P) (fuel := fuel) (env := env) n e he
      cases be
      · simp at h; subst h; simp [feval_andA, feval_boolA, hev]
      · simp only [feval_andA, feval_boolA, hev, ↓reduceDIte]
        exact foldAnd_eval hO n es h

theorem foldOr_eval {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound) {fuel : Int} {env : Env} :
    ∀ n es {b : Bool}, foldOr n es = some b →
      feval_orA As noGraph O P fuel env es = .Ok (.BoolV b)
  | _, [], _, h => by simp [foldOr] at h; subst h; simp [feval_orA]
  | n, e :: es, b, h => by
    unfold foldOr at h
    cases he : foldEval n e with
    | none => simp [he] at h
    | some ve =>
      cases ve <;> simp [he] at h
      next be =>
      have hev := foldEval_eval (As := As) hO (P := P) (fuel := fuel) (env := env) n e he
      cases be
      · simp only [feval_orA, feval_boolA, hev, Bool.false_eq_true, ↓reduceDIte]
        exact foldOr_eval hO n es h
      · simp at h; subst h; simp [feval_orA, feval_boolA, hev]
end

/-- `fold` of ground expressions (including comparisons, Boolean connectives, Real/BV/FP ops,
integer/real arithmetic, `CharLiteral`, `UnitLiteral`, `StringLength`, `BVToInt`) into a
matching constant literal. -/
def foldConst (_ : List Fact) (t t' : Expr) : Bool :=
  match foldEval 100 t, foldEval 100 t' with
  | some v, some w => foldLitEq v w
  | _, _ => false

theorem foldConst_refines {As : Asm} {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : foldConst Fs t t' = true) : Refines (A := As) O P Fs t t' := by
  intro fuel env v _ hv
  unfold foldConst at h
  cases ht : foldEval 100 t with
  | none => simp [ht] at h
  | some va =>
    cases ht' : foldEval 100 t' with
    | none => simp [ht, ht'] at h
    | some vb =>
      simp only [ht, ht'] at h
      rw [foldEval_eval hO 100 t ht] at hv; cases hv
      rw [foldLitEq_eq h]
      exact foldEval_eval hO 100 t' ht'

end Inox.Steps.Fold
