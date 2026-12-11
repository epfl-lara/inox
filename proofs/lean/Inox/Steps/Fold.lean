/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Simplified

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

/-- Whether two values of a primitive type are the same, as the equality of the semantics compares
them, or `none` for other values. -/
def primEq : Value → Value → Option Bool
  | .IntV a, .IntV b => some (a == b)
  | .BoolV a, .BoolV b => some (a == b)
  | .CharV a, .CharV b => some (a == b)
  | .StringV a, .StringV b => some (a == b)
  | .RealV a b, .RealV c d => some (a == c && b == d)
  | .BVV s w x, .BVV t v y => some (s == t && w == v && x == y)
  | _, _ => none

/-- The value of a literal, which it has in every environment. -/
def litVal (e : Expr) : Option Value :=
  match e with
  | .CharLiteral c => some (.CharV c)
  | e => geval 100 e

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
    simp [and_assoc]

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

theorem litVal_eval {O : Oracle} {P : Program} (hO : O.Sound) {fuel : Int} {env : Env}
    {e : Expr} {v : Value} (h : litVal e = some v) : feval noGraph O P fuel env e = .Ok v := by
  unfold litVal at h
  split at h
  · cases h; simp only [fevalA]
  · exact geval_eval hO 100 _ h

theorem foldEq_refines {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact} {t t' : Expr}
    (h : foldEq Fs t t' = true) : Refines O P Fs t t' := by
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

end Inox.Steps.Fold
