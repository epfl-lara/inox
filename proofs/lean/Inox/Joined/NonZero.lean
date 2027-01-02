/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Known
public import Inox.PrimValid
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The numbers that aren't zero

The inequalities that are known to hold (`Known.ineqs`) give bounds of the numbers that expressions are the values of
(`lowB`): where `c > 0`, those of `c + 1` and `2 * c` are positive. A number isn't zero where such a bound says so, in
each case of a disjunction that is known to hold (`Known.nonzero`), and a product isn't where its factors aren't
(`Known.nzNum`). All of it is for the integers (`R` is false) and for the real numbers (`R` is true).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The inequalities `s, x, y` of the comparison `e` where it has the value `b`: `x < y` where `s`, and `x ≤ y` otherwise. -/
def ineqsOf (b : Bool) : Expr → List (Bool × Expr × Expr)
  | .LessThan x y => if b then [(true, x, y)] else [(false, y, x)]
  | .GreaterThan x y => if b then [(true, y, x)] else [(false, x, y)]
  | .LessEquals x y => if b then [(false, x, y)] else [(true, y, x)]
  | .GreaterEquals x y => if b then [(false, y, x)] else [(true, x, y)]
  | .Equals x y => if b then [(false, x, y), (false, y, x)] else []
  | _ => []

/-- The inequalities that `K` knows, of expressions of `D`. -/
def Known.ineqs (D : Expr → Bool) (K : Known) : List (Bool × Expr × Expr) :=
  (K.trues.flatMap fun p => ineqsOf p.1 p.2).filter fun q => D q.2.1 && D q.2.2

/-- A lower bound of a number, and whether the number is larger than it. -/
abbrev NumBound := ℚ × Bool

/-- The number `q` respects the bound `b`. -/
def NumBound.Holds (b : NumBound) (q : ℚ) : Prop := b.1 ≤ q ∧ (b.2 = true → b.1 < q)

/-- The larger of two bounds, if there are any. -/
def boundMax : Option NumBound → Option NumBound → Option NumBound
  | some a, some b => if a.1 < b.1 || a.1 == b.1 && b.2 then some b else some a
  | some a, none => some a
  | none, o => o

/-- The sum of two bounds. -/
def boundAdd : Option NumBound → Option NumBound → Option NumBound
  | some a, some b => some (a.1 + b.1, a.2 || b.2)
  | _, _ => none

/-- The largest of the bounds that `f` gives for the inequalities `I`. -/
def boundFrom (I : List (Bool × Expr × Expr)) (f : Bool → Expr → Expr → Option NumBound) : Option NumBound :=
  I.foldr (fun q acc => boundMax (f q.1 q.2.1 q.2.2) acc) none

/-- The number `q`, or `-q` where `g`. -/
def signed (g : Bool) (q : ℚ) : ℚ := if g then -q else q

/-- The bound of a number that is at least one of the bound `b`, or larger than it where `s`. -/
def stepB (R s : Bool) (b : NumBound) : NumBound := if R then (b.1, b.2 || s) else (b.1 + if s then 1 else 0, b.2)

/-- The number of a literal. -/
def litQ (R : Bool) : Expr → Option ℚ
  | .IntegerLiteral i => if R then none else some i
  | .FractionLiteral n d => if R then some (n / d) else none
  | _ => none

/-- The bound of `k * a`, where `k` is the literal `e`, by the bound `l` of `a` and that of `-a`, `h`. -/
def scaledB (R : Bool) (l h : Option NumBound) (e : Expr) : Option NumBound :=
  (litQ R e).bind fun k =>
    if 0 ≤ k then l.map fun b => (k * b.1, b.2 && decide (0 < k)) else h.map fun b => (-k * b.1, b.2)

/-- The bound of a product of two numbers that aren't negative. -/
def prodB : Option NumBound → Option NumBound → Option NumBound
  | some a, some b =>
    if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (a.1 * b.1, a.2 && (b.2 || decide (0 < b.1)) || b.2 && decide (0 < a.1)) else none
  | _, _ => none

/-- The bound of a quotient of two numbers that aren't negative. -/
def quotB : Option NumBound → Option NumBound → Option NumBound
  | some a, some b => if 0 ≤ a.1 ∧ 0 ≤ b.1 then some (0, a.2 || decide (0 < a.1)) else none
  | _, _ => none

/-- A bound of the number that `e` is the value of, or of its negation where `g`, by the inequalities `I`, as found
within `n` steps. -/
def lowB (R : Bool) (D : Expr → Bool) (I : List (Bool × Expr × Expr)) : Nat → Bool → Expr → Option NumBound
  | 0, _, _ => none
  | n + 1, g, e =>
    let known := boundFrom I fun s x y =>
      if g then if exprBeq x e then (lowB R D I n true y).map (stepB R s) else none
      else if exprBeq y e then (lowB R D I n false x).map (stepB R s) else none
    boundMax known <| match e with
      | .Plus a b => if D a && D b then boundAdd (lowB R D I n g a) (lowB R D I n g b) else none
      | .Minus a b => if D a && D b then boundMax (boundAdd (lowB R D I n g a) (lowB R D I n (!g) b)) <|
          boundFrom I fun s x y =>
            if exprBeq x (if g then a else b) && exprBeq y (if g then b else a) then some (stepB R s (0, false)) else none
        else none
      | .UMinus a => if D a then lowB R D I n (!g) a else none
      | .Times a b => if D a && D b then
          boundMax (scaledB R (lowB R D I n g a) (lowB R D I n (!g) a) b) <|
          boundMax (scaledB R (lowB R D I n g b) (lowB R D I n (!g) b) a) <|
          if g then none else prodB (lowB R D I n false a) (lowB R D I n false b)
        else none
      | .Division a b => if R && !g && D a && D b then quotB (lowB R D I n false a) (lowB R D I n false b) else none
      | e => (litQ R e).map fun q => (signed g q, false)

/-- A bound says that a number isn't zero. -/
def NumBound.pos (b : NumBound) : Bool := decide (0 < b.1) || decide (b.1 = 0) && b.2

/-- The number that `e` is the value of isn't zero: a bound says so, in each case of the disjunctions that `K` knows, `n`
deep. -/
def Known.nonzero (R : Bool) (D : Expr → Bool) : Nat → Known → Expr → Bool
  | 0, K, e => let I := K.ineqs D
    (lowB R D I 8 false e).any NumBound.pos || (lowB R D I 8 true e).any NumBound.pos
  | n + 1, K, e => Known.nonzero R D 0 K e || K.trues.any fun
    | (true, .Or es) => es.all fun d => Known.nonzero R D n (K.assume true d) e
    | (false, .And es) => es.all fun d => Known.nonzero R D n (K.assume false d) e
    | _ => false

/-- The zero of the integers, or of the real numbers. -/
def zeroV (R : Bool) : Value := if R then .RealV 0 1 else .IntV 0

/-- The number that `e` is the value of isn't zero, as the factors of a product and the one that is negated aren't. -/
def Known.nzNum (R : Bool) (D : Expr → Bool) (K : Known) : Expr → Bool
  | .Times a b => K.isnt (zeroV R) (.Times a b) || K.nonzero R D 2 (.Times a b) ||
      D a && D b && K.nzNum R D a && K.nzNum R D b
  | .UMinus a => K.isnt (zeroV R) (.UMinus a) || K.nonzero R D 2 (.UMinus a) || D a && K.nzNum R D a
  | e => K.isnt (zeroV R) e || K.nonzero R D 2 e

/-- The value of `e`, if it is a real number, is a fraction in lowest terms: an operation gives it, or `e` is a variable of this
type. -/
def lowestTerms (Γ : List (Id × Ty)) : Expr → Bool
  | .Variable x => (ibVarTy Γ x).any (ebeq .RealType)
  | .FractionLiteral _ _ | .Plus _ _ | .Minus _ _ | .Times _ _ | .Division _ _ => true
  | .UMinus a => lowestTerms Γ a
  | _ => false

variable {A : Ask} {O : Oracle} {P : Program} {R : Bool} {D : Expr → Bool}

/-- The number that a value is. -/
def numQ (R : Bool) : Value → Option ℚ
  | .IntV i => if R then none else some i
  | .RealV n d => if R ∧ 0 < d then some (n / d) else none
  | _ => none

/-- The value, if it is a real number, is a fraction in lowest terms. -/
def InRange (R : Bool) (v : Value) : Prop := R = true → ∀ n d, v = .RealV n d → 0 < d ∧ gcd (Inox.Semantics.abs n) d = 1

theorem numQ_cases {v : Value} {q : ℚ} (h : numQ R v = some q) :
    (R = false ∧ ∃ i : Int, v = .IntV i ∧ q = i) ∨ (R = true ∧ ∃ n d : Int, v = .RealV n d ∧ 0 < d ∧ q = n / d) := by
  cases v <;> simp only [numQ, reduceCtorEq] at h
  · next i => cases R <;> simp at h; exact .inl ⟨rfl, i, rfl, h.symm⟩
  · next n d =>
    split at h <;> simp at h
    next hc => exact .inr ⟨hc.1, n, d, rfl, hc.2, h.symm⟩

theorem numQ_int (i : Int) : numQ false (.IntV i) = some (i : ℚ) := rfl

theorem numQ_real {n d : Int} (h : 0 < d) : numQ true (.RealV n d) = some ((n : ℚ) / d) := by simp [numQ, h]

/-- `real` keeps the number, and gives a fraction in lowest terms. -/
theorem real_num {n d : Int} {v : Value} (h : real n d = .Ok v) :
    d ≠ 0 ∧ ∃ a b, v = .RealV a b ∧ 0 < b ∧ gcd (Inox.Semantics.abs a) b = 1 ∧ (a : ℚ) / b = n / d := by
  obtain ⟨a, b, rfl, hb, hg⟩ := Inox.Prim.Valid.real_valid h
  unfold real at h
  split at h
  · cases h
  next hd =>
  refine ⟨hd, a, b, rfl, hb, hg, ?_⟩
  have hn : gcd (Inox.Semantics.abs n) (Inox.Semantics.abs d) = (Nat.gcd n.natAbs d.natAbs : Int) := by
    rw [Inox.Prim.Valid.abs_nat, Inox.Prim.Valid.abs_nat, Inox.Prim.Valid.gcd_nat]
  simp only [hn, Result.Ok.injEq, Value.RealV.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hg0 : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ≠ 0 := by
    simp [Nat.gcd_eq_zero_iff, hd]
  have h1 : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have h2 : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ d := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  generalize ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) = g at *
  obtain ⟨n', rfl⟩ := h1
  obtain ⟨d', rfl⟩ := h2
  rw [Int.mul_ediv_cancel_left _ hg0, Int.mul_ediv_cancel_left _ hg0]
  have hd' : (d' : ℚ) ≠ 0 := by
    intro h; apply hd; rw [Int.cast_eq_zero.mp h, mul_zero]
  have hg' : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg0
  split <;> push_cast <;> field_simp

/-- The number of the value of an arithmetic operation is that of the numbers of its operands. -/
theorem op_num {op : Value → Value → Result Value} {f : ℚ → ℚ → ℚ}
    (hi : ∀ i j v, R = false → op (.IntV i) (.IntV j) = .Ok v → ∃ k : Int, v = .IntV k ∧ (k : ℚ) = f i j)
    (hr : ∀ n d m e v, R = true → 0 < d → 0 < e → op (.RealV n d) (.RealV m e) = .Ok v →
      ∃ a b : Int, v = .RealV a b ∧ 0 < b ∧ (a : ℚ) / b = f (n / d) (m / e))
    (hs : ∀ v w r, op v w = .Ok r → (∃ q, numQ R r = some q) →
      (∃ i j, v = .IntV i ∧ w = .IntV j) ∨ ∃ n d m e, v = .RealV n d ∧ w = .RealV m e)
    (hx : ∀ i j v, R = true → op (.IntV i) (.IntV j) = .Ok v → numQ R v = none)
    (hy : ∀ n d m e v, R = false → op (.RealV n d) (.RealV m e) = .Ok v → numQ R v = none)
    {v w r : Value} {q : ℚ} (h : op v w = .Ok r) (hq : numQ R r = some q) (hv : InRange R v) (hw : InRange R w) :
    ∃ p s, numQ R v = some p ∧ numQ R w = some s ∧ q = f p s := by
  rcases hs v w r h ⟨q, hq⟩ with ⟨i, j, rfl, rfl⟩ | ⟨n, d, m, e, rfl, rfl⟩
  · cases hR : R
    · obtain ⟨k, rfl, hk⟩ := hi i j r hR h
      subst hR
      cases hq
      exact ⟨i, j, rfl, rfl, hk⟩
    · rw [hx i j r hR h] at hq; cases hq
  · cases hR : R
    · rw [hy n d m e r hR h] at hq; cases hq
    · obtain ⟨hd, -⟩ := hv hR n d rfl
      obtain ⟨he, -⟩ := hw hR m e rfl
      obtain ⟨a, b, rfl, hb, hk⟩ := hr n d m e r hR hd he h
      subst hR
      rw [numQ_real hb] at hq
      cases hq
      exact ⟨_, _, numQ_real hd, numQ_real he, hk⟩

theorem bv_numQ {s : Bool} {w x : Int} : numQ R (bv s w x) = none := by
  unfold bv; rfl

theorem plus_num {v w r : Value} {q : ℚ} (h : arith_plus v w = .Ok r) (hq : numQ R r = some q) (hv : InRange R v)
    (hw : InRange R w) : ∃ p s, numQ R v = some p ∧ numQ R w = some s ∧ q = p + s := by
  refine op_num (op := arith_plus) (f := (· + ·)) ?_ ?_ ?_ ?_ ?_ h hq hv hw
  · rintro i j v - h; cases h; exact ⟨_, rfl, by push_cast; rfl⟩
  · rintro n d m e v - hd he h
    obtain ⟨-, a, b, rfl, hb, -, hk⟩ := real_num h
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    refine ⟨a, b, rfl, hb, hk.trans ?_⟩
    push_cast; field_simp
  · rintro v w r h ⟨q, hq⟩
    cases v <;> cases w <;> simp only [arith_plus, reduceCtorEq] at h
    all_goals first
      | exact .inl ⟨_, _, rfl, rfl⟩
      | exact .inr ⟨_, _, _, _, rfl, rfl⟩
      | (split at h <;> cases h; rw [bv_numQ] at hq; cases hq)
  · rintro i j v rfl h; cases h; rfl
  · rintro n d m e v rfl h
    obtain ⟨-, a, b, rfl, -⟩ := real_num h
    simp [numQ]

theorem minus_num {v w r : Value} {q : ℚ} (h : arith_minus v w = .Ok r) (hq : numQ R r = some q) (hv : InRange R v)
    (hw : InRange R w) : ∃ p s, numQ R v = some p ∧ numQ R w = some s ∧ q = p - s := by
  refine op_num (op := arith_minus) (f := (· - ·)) ?_ ?_ ?_ ?_ ?_ h hq hv hw
  · rintro i j v - h; cases h; exact ⟨_, rfl, by push_cast; rfl⟩
  · rintro n d m e v - hd he h
    obtain ⟨-, a, b, rfl, hb, -, hk⟩ := real_num h
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    refine ⟨a, b, rfl, hb, hk.trans ?_⟩
    push_cast; field_simp
  · rintro v w r h ⟨q, hq⟩
    cases v <;> cases w <;> simp only [arith_minus, reduceCtorEq] at h
    all_goals first
      | exact .inl ⟨_, _, rfl, rfl⟩
      | exact .inr ⟨_, _, _, _, rfl, rfl⟩
      | (split at h <;> cases h; rw [bv_numQ] at hq; cases hq)
  · rintro i j v rfl h; cases h; rfl
  · rintro n d m e v rfl h
    obtain ⟨-, a, b, rfl, -⟩ := real_num h
    simp [numQ]

theorem times_num {v w r : Value} {q : ℚ} (h : arith_times v w = .Ok r) (hq : numQ R r = some q) (hv : InRange R v)
    (hw : InRange R w) : ∃ p s, numQ R v = some p ∧ numQ R w = some s ∧ q = p * s := by
  refine op_num (op := arith_times) (f := (· * ·)) ?_ ?_ ?_ ?_ ?_ h hq hv hw
  · rintro i j v - h; cases h; exact ⟨_, rfl, by push_cast; rfl⟩
  · rintro n d m e v - hd he h
    obtain ⟨-, a, b, rfl, hb, -, hk⟩ := real_num h
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    refine ⟨a, b, rfl, hb, hk.trans ?_⟩
    push_cast; field_simp
  · rintro v w r h ⟨q, hq⟩
    cases v <;> cases w <;> simp only [arith_times, reduceCtorEq] at h
    all_goals first
      | exact .inl ⟨_, _, rfl, rfl⟩
      | exact .inr ⟨_, _, _, _, rfl, rfl⟩
      | (split at h <;> cases h; rw [bv_numQ] at hq; cases hq)
  · rintro i j v rfl h; cases h; rfl
  · rintro n d m e v rfl h
    obtain ⟨-, a, b, rfl, -⟩ := real_num h
    simp [numQ]

theorem neg_num {v r : Value} {q : ℚ} (h : arith_neg v = .Ok r) (hq : numQ R r = some q) :
    ∃ p, numQ R v = some p ∧ q = -p := by
  cases v <;> simp only [arith_neg, reduceCtorEq, Result.Ok.injEq] at h <;> subst h
  · rcases numQ_cases hq with ⟨rfl, i, he, rfl⟩ | ⟨-, n, d, he, -⟩ <;> cases he
    exact ⟨_, rfl, by push_cast; ring⟩
  · rcases numQ_cases hq with ⟨-, i, he, -⟩ | ⟨rfl, n, d, he, hd, rfl⟩ <;> cases he
    exact ⟨_, numQ_real hd, by push_cast; ring⟩
  · rw [bv_numQ] at hq; cases hq

/-- The quotient of two real numbers. -/
theorem div_num {v w r : Value} {q : ℚ} (h : arith_div v w = .Ok r) (hq : numQ true r = some q) (hv : InRange true v)
    (hw : InRange true w) : ∃ p s, numQ true v = some p ∧ numQ true w = some s ∧ s ≠ 0 ∧ q = p / s := by
  rcases numQ_cases hq with ⟨h, -⟩ | ⟨-, a, b, rfl, -⟩
  · cases h
  cases v <;> cases w <;> simp only [arith_div, reduceCtorEq] at h
  · split at h <;> cases h
  next n d m e =>
    split at h
    · cases h
    next hm =>
    obtain ⟨-, a', b', he', hb, -, hk⟩ := real_num h
    cases he'
    obtain ⟨hd, -⟩ := hv rfl n d rfl
    obtain ⟨he, -⟩ := hw rfl m e rfl
    rw [numQ_real hb] at hq
    cases hq
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    refine ⟨_, _, numQ_real hd, numQ_real he, by positivity, hk.trans ?_⟩
    push_cast; field_simp
  next =>
    split at h
    rotate_left
    · cases h
    repeat' split at h
    all_goals simp [bv] at h

/-- The sides of a comparison of numbers are both numbers, or neither is. -/
theorem lt_num {v w : Value} {c : Bool} (h : arith_lt v w = .Ok c) (hv : InRange R v) (hw : InRange R w) :
    (∀ p, numQ R v = some p → ∃ q, numQ R w = some q ∧ c = decide (p < q)) ∧
      ∀ q, numQ R w = some q → ∃ p, numQ R v = some p ∧ c = decide (p < q) := by
  have real {n d m e : Int} (hd : 0 < d) (he : 0 < e) : ((n : ℚ) / d < m / e) ↔ n * e < m * d := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast he)]
    exact_mod_cast Iff.rfl
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rcases numQ_cases hp with ⟨rfl, i, rfl, rfl⟩ | ⟨rfl, n, d, rfl, hd, rfl⟩ <;> cases w <;>
      simp only [arith_lt, reduceCtorEq, Result.Ok.injEq] at h <;> subst h
    · exact ⟨_, rfl, by simp⟩
    · next m e =>
      obtain ⟨he, -⟩ := hw rfl m e rfl
      exact ⟨_, numQ_real he, by simp only [real hd he]⟩
  · rcases numQ_cases hq with ⟨rfl, i, rfl, rfl⟩ | ⟨rfl, m, e, rfl, he, rfl⟩ <;> cases v <;>
      simp only [arith_lt, reduceCtorEq, Result.Ok.injEq] at h <;> subst h
    · exact ⟨_, rfl, by simp⟩
    · next n d =>
      obtain ⟨hd, -⟩ := hv rfl n d rfl
      exact ⟨_, numQ_real hd, by simp only [real hd he]⟩

theorem eval_same (hO : EvalOk O P) {env : Env} {e : Expr} {m m' : Int} {v w : Value}
    (h : eval O P true m env e = .Ok v) (h' : eval O P true m' env e = .Ok w) : v = w := by
  have h1 := (hO.eval (le_max_left m m') _ _).ok h
  rw [(hO.eval (le_max_right m m') _ _).ok h'] at h1
  cases h1; rfl

/-- The values of the expressions of `D`, if they are real numbers, are fractions in lowest terms. -/
def RangeOk (R : Bool) (D : Expr → Bool) (O : Oracle) (P : Program) (env : Env) : Prop :=
  ∀ e, D e = true → ∀ m v, eval O P true m env e = .Ok v → InRange R v

/-- An inequality of two numbers. -/
def ltS (s : Bool) (p q : ℚ) : Prop := if s then p < q else p ≤ q

/-- An inequality holds of the values of its sides, if these are numbers. -/
def IneqV (R : Bool) (O : Oracle) (P : Program) (env : Env) (q : Bool × Expr × Expr) : Prop :=
  ∀ m v p, numQ R v = some p →
    (eval O P true m env q.2.1 = .Ok v → ∃ w r m', eval O P true m' env q.2.2 = .Ok w ∧ numQ R w = some r ∧ ltS q.1 p r) ∧
    (eval O P true m env q.2.2 = .Ok v → ∃ w r m', eval O P true m' env q.2.1 = .Ok w ∧ numQ R w = some r ∧ ltS q.1 r p)

/-- A value that is equal to a number is this number. -/
theorem eq_num (hO : O.SoundRest) {m : Int} {v w : Value} (h : O.value_eq P m v w = .Ok true) {p : ℚ} :
    (numQ R v = some p → w = v) ∧ (numQ R w = some p → v = w) := by
  rw [hO.value_eq] at h
  constructor <;> intro hp <;> rcases numQ_cases hp with ⟨-, i, rfl, -⟩ | ⟨-, n, d, rfl, -⟩
  · cases w <;> simp at h ⊢
    exact h.symm
  · cases w <;> simp at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩
  · cases v <;> simp at h ⊢
    exact h
  · cases v <;> simp at h ⊢
    exact h

theorem le_lt {v w : Value} {c : Bool} (h : arith_le v w = .Ok c) : arith_lt w v = .Ok (!c) := by
  rw [arith_le] at h
  split at h <;> cases h
  next hl => rw [hl, Bool.not_not]

/-- The inequalities of a comparison hold where it has its value. -/
theorem ineqsOf_ok (hO : EvalOk O P) {env : Env} (hD : RangeOk R D O P env) {b : Bool} {e : Expr} {m : Int}
    (h : eval O P true m env e = .Ok (.BoolV b)) :
    ∀ q ∈ ineqsOf b e, D q.2.1 = true → D q.2.2 = true → IneqV R O P env q := by
  -- it is enough to know the two values
  have key : ∀ {s : Bool} {x y : Expr} {v w : Value}, eval O P true m env x = .Ok v → eval O P true m env y = .Ok w →
      (∀ p, numQ R v = some p → ∃ q, numQ R w = some q ∧ ltS s p q) →
      (∀ q, numQ R w = some q → ∃ p, numQ R v = some p ∧ ltS s p q) → IneqV R O P env (s, x, y) := by
    intro s x y v w hv hw h1 h2 m' u p hp
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain rfl := eval_same hO hv hi
      obtain ⟨q, hq, hl⟩ := h1 p hp
      exact ⟨w, q, m, hw, hq, hl⟩
    · obtain rfl := eval_same hO hw hi
      obtain ⟨q, hq, hl⟩ := h2 p hp
      exact ⟨v, q, m, hv, hq, hl⟩
  -- of a comparison whose value is that of `<`, and of one whose value is the other one
  have lt : ∀ {x y : Expr} {v w : Value} {c : Bool}, eval O P true m env x = .Ok v → eval O P true m env y = .Ok w →
      arith_lt v w = .Ok c → ∀ q ∈ (if c then [(true, x, y)] else [(false, y, x)]), D q.2.1 = true → D q.2.2 = true →
        IneqV R O P env q := by
    intro x y v w c hv hw hc q hq h1 h2
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_singleton] at hq <;> subst hq
    · obtain ⟨h3, h4⟩ := lt_num hc (hD _ h2 _ _ hv) (hD _ h1 _ _ hw)
      refine key hw hv (fun p hp => ?_) fun q hq => ?_
      · obtain ⟨q, hq, hl⟩ := h4 p hp
        exact ⟨q, hq, by simpa [ltS] using hl⟩
      · obtain ⟨p, hp, hl⟩ := h3 q hq
        exact ⟨p, hp, by simpa [ltS] using hl⟩
    · obtain ⟨h3, h4⟩ := lt_num hc (hD _ h1 _ _ hv) (hD _ h2 _ _ hw)
      refine key hv hw (fun p hp => ?_) fun q hq => ?_
      · obtain ⟨q, hq, hl⟩ := h3 p hp
        exact ⟨q, hq, by simpa [ltS] using hl⟩
      · obtain ⟨p, hp, hl⟩ := h4 q hq
        exact ⟨p, hp, by simpa [ltS] using hl⟩
  intro q hq
  cases e <;> simp only [ineqsOf, List.not_mem_nil] at hq <;> rw [eval] at h <;> split at h <;> try cases h
  all_goals
    next v hv =>
    split at h <;> try cases h
    next w hw =>
    split at h <;> cases h
    next hc =>
    first
      | (split at hq
         rotate_left
         · cases hq
         next hb =>
         subst hb
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
         intro _ _
         rcases hq with rfl | rfl
         · exact key hv hw (fun p h => ⟨p, by rw [(eq_num hO.rest hc).1 h]; exact h, by simp [ltS]⟩)
             fun p h => ⟨p, by rw [(eq_num hO.rest hc).2 h]; exact h, by simp [ltS]⟩
         · exact key hw hv (fun p h => ⟨p, by rw [(eq_num hO.rest hc).2 h]; exact h, by simp [ltS]⟩)
             fun p h => ⟨p, by rw [(eq_num hO.rest hc).1 h]; exact h, by simp [ltS]⟩)
      | exact lt hv hw hc q hq
      | exact lt hw hv hc q hq
      | (have h1 := le_lt hc; cases b <;> exact lt hw hv h1 q hq)
      | (have h1 := le_lt hc; cases b <;> exact lt hv hw h1 q hq)

theorem boundMax_cases {a b : Option NumBound} {l : NumBound} (h : boundMax a b = some l) : a = some l ∨ b = some l := by
  cases a with
  | none => exact .inr (by cases b <;> simp only [boundMax, reduceCtorEq] at h; exact h)
  | some i => cases b with
    | none => exact .inl (by simp only [boundMax] at h; exact h)
    | some j =>
      rw [boundMax] at h
      split at h
      · exact .inr h
      · exact .inl h

theorem boundFrom_mem {f : Bool → Expr → Expr → Option NumBound} {l : NumBound} : ∀ {I : List (Bool × Expr × Expr)},
    boundFrom I f = some l → ∃ q ∈ I, f q.1 q.2.1 q.2.2 = some l
  | [], h => by cases h
  | q :: I, h => by
    rcases boundMax_cases (show boundMax (f q.1 q.2.1 q.2.2) (boundFrom I f) = some l from h) with h | h
    · exact ⟨q, .head _, h⟩
    · obtain ⟨q', hq, h⟩ := boundFrom_mem h
      exact ⟨q', .tail _ hq, h⟩

theorem boundAdd_holds {a b : Option NumBound} {l : NumBound} (h : boundAdd a b = some l) {p q : ℚ}
    (ha : ∀ l, a = some l → l.Holds p) (hb : ∀ l, b = some l → l.Holds q) : l.Holds (p + q) := by
  cases a <;> cases b <;> simp only [boundAdd, Option.some.injEq, reduceCtorEq] at h
  next a b =>
  subst h
  have h1 := ha _ rfl
  have h2 := hb _ rfl
  refine ⟨add_le_add h1.1 h2.1, fun hs => ?_⟩
  rcases Bool.or_eq_true _ _ ▸ hs with h | h
  · exact add_lt_add_of_lt_of_le (h1.2 h) h2.1
  · exact add_lt_add_of_le_of_lt h1.1 (h2.2 h)

/-- The bound of a number that another one is at most, or smaller than. -/
theorem stepB_holds {b : NumBound} {s : Bool} {p q : ℚ} (h : b.Holds p) (hl : ltS s p q)
    (hi : R = false → ∃ i j : Int, p = i ∧ q = j) : (stepB R s b).Holds q := by
  cases R
  · obtain ⟨i, j, rfl, rfl⟩ := hi rfl
    have hij : (i : ℚ) + (if s then 1 else 0) ≤ j := by
      cases s <;> simp only [ltS, Bool.false_eq_true, ite_false, ite_true] at hl ⊢
      · simpa using hl
      · exact_mod_cast hl
    exact ⟨le_trans (add_le_add_left h.1 _) hij, fun hs => lt_of_lt_of_le (add_lt_add_left (h.2 hs) _) hij⟩
  · have hle : p ≤ q := by
      cases s <;> simp only [ltS, Bool.false_eq_true, ite_false, ite_true] at hl
      exacts [hl, hl.le]
    refine ⟨le_trans h.1 hle, fun hs => ?_⟩
    rcases Bool.or_eq_true _ _ ▸ hs with h' | h'
    · exact lt_of_lt_of_le (h.2 h') hle
    · subst h'
      exact lt_of_le_of_lt h.1 (by simpa [ltS] using hl)

theorem litQ_ok {e : Expr} {k : ℚ} (h : litQ R e = some k) {m : Int} {env : Env} {v : Value} {q : ℚ}
    (he : eval O P true m env e = .Ok v) (hq : numQ R v = some q) : q = k := by
  cases e <;> simp only [litQ, reduceCtorEq] at h
  · rw [eval] at he; cases he
    cases R <;> simp at h
    cases hq; exact h
  · rw [eval] at he
    cases R <;> simp at h
    obtain ⟨-, a, b, rfl, hb, -, hk⟩ := real_num he
    rw [numQ_real hb] at hq
    cases hq
    exact hk.trans h

theorem scaledB_holds {l h : Option NumBound} {e : Expr} {b : NumBound} (hb : scaledB R l h e = some b) {m : Int} {env : Env}
    {g : Bool} {v : Value} {k p : ℚ} (he : eval O P true m env e = .Ok v) (hk : numQ R v = some k)
    (hl : ∀ b, l = some b → b.Holds (signed g p)) (hh : ∀ b, h = some b → b.Holds (signed (!g) p)) :
    b.Holds (signed g (k * p)) := by
  obtain ⟨k', hk', hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain rfl := litQ_ok hk' he hk
  split at hb
  · next h0 =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
    have h1 := hl c hc
    have hs : signed g (k * p) = k * signed g p := by cases g <;> simp [signed]
    rw [hs]
    refine ⟨mul_le_mul_of_nonneg_left h1.1 h0, fun h => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact mul_lt_mul_of_pos_left (h1.2 h.1) h.2
  · next h0 =>
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
    have h1 := hh c hc
    have h0 : 0 < -k := by linarith
    have hs : signed g (k * p) = -k * signed (!g) p := by cases g <;> simp [signed]
    rw [hs]
    exact ⟨mul_le_mul_of_nonneg_left h1.1 h0.le, fun h => mul_lt_mul_of_pos_left (h1.2 h) h0⟩

theorem prodB_holds {a b : Option NumBound} {l : NumBound} (h : prodB a b = some l) {p q : ℚ}
    (ha : ∀ l, a = some l → l.Holds p) (hb : ∀ l, b = some l → l.Holds q) : l.Holds (p * q) := by
  cases a <;> cases b <;> simp only [prodB, reduceCtorEq] at h
  next a b =>
  split at h <;> cases h
  next h0 =>
  have h1 := ha _ rfl
  have h2 := hb _ rfl
  have hp := le_trans h0.1 h1.1
  have hq := le_trans h0.2 h2.1
  refine ⟨mul_le_mul h1.1 h2.1 h0.2 hp, fun hs => ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  show a.1 * b.1 < p * q
  rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hq : 0 < q := h4.elim (fun h => lt_of_le_of_lt h0.2 (h2.2 h)) fun h => lt_of_lt_of_le h h2.1
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2.1 h0.1) (mul_lt_mul_of_pos_right (h1.2 h3) hq)
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (h2.2 h3) h4) (mul_le_mul_of_nonneg_right h1.1 hq)

theorem quotB_holds {a b : Option NumBound} {l : NumBound} (h : quotB a b = some l) {p q : ℚ} (hq0 : q ≠ 0)
    (ha : ∀ l, a = some l → l.Holds p) (hb : ∀ l, b = some l → l.Holds q) : l.Holds (p / q) := by
  cases a <;> cases b <;> simp only [quotB, reduceCtorEq] at h
  next a b =>
  split at h <;> cases h
  next h0 =>
  have h1 := ha _ rfl
  have h2 := hb _ rfl
  have hp := le_trans h0.1 h1.1
  have hq := lt_of_le_of_ne (le_trans h0.2 h2.1) hq0.symm
  refine ⟨div_nonneg hp hq.le, fun hs => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
  exact div_pos (hs.elim (fun h => lt_of_le_of_lt h0.1 (h1.2 h)) fun h => lt_of_lt_of_le h h1.1) hq

theorem numQ_int_of {v : Value} {q : ℚ} (h : numQ R v = some q) (hR : R = false) : ∃ i : Int, q = i := by
  rcases numQ_cases h with ⟨-, i, -, h⟩ | ⟨h, -⟩
  · exact ⟨i, h⟩
  · rw [hR] at h; cases h

theorem signed_int {q : ℚ} (h : ∃ i : Int, q = i) (g : Bool) : ∃ i : Int, signed g q = i := by
  obtain ⟨i, rfl⟩ := h
  cases g
  · exact ⟨i, rfl⟩
  · exact ⟨-i, by simp [signed]⟩

/-- The value of a binary operation is that of the values of its operands. -/
theorem eval_bin {m : Int} {env : Env} {a b e : Expr} {op : Value → Value → Result Value}
    (h : eval O P true m env e = match eval O P true m env a with
      | .Ok v => (match eval O P true m env b with | .Ok w => op v w | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) {r : Value} (hr : eval O P true m env e = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ op v w = .Ok r := by
  rw [h] at hr
  split at hr <;> try cases hr
  next v hv =>
  split at hr <;> try cases hr
  next w hw =>
  exact ⟨v, w, hv, hw, hr⟩

/-- The bounds of `lowB` hold. -/
theorem lowB_ok (hO : EvalOk O P) {env : Env} (hD : RangeOk R D O P env) {I : List (Bool × Expr × Expr)}
    (hI : ∀ q ∈ I, IneqV R O P env q) :
    ∀ (n : Nat) (g : Bool) (e : Expr) {l : NumBound}, lowB R D I n g e = some l →
      ∀ {m : Int} {v : Value} {q : ℚ}, eval O P true m env e = .Ok v → numQ R v = some q → l.Holds (signed g q)
  | 0, _, _, _, h, _, _, _, _, _ => by cases h
  | n + 1, g, e, l, h, m, v, q, he, hq => by
    have IH := lowB_ok hO hD hI n
    unfold lowB at h
    dsimp only at h
    replace h := boundMax_cases h
    rcases h with h | h
    · obtain ⟨⟨s, x, y⟩, hm, hb⟩ := boundFrom_mem h
      obtain ⟨h1, h2⟩ := hI _ hm m v q hq
      clear h
      dsimp only at hb h1 h2
      cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hb <;>
        obtain ⟨hx, hb'⟩ := Option.ite_none_right_eq_some.mp hb <;> clear hb <;> obtain rfl := exprBeq_eq _ _ hx <;>
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb'
      · obtain ⟨w, r, m', hw, hr, hl⟩ := h2 he
        have hint := fun hR => numQ_int_of hq hR
        have hint' := fun hR => numQ_int_of hr hR
        exact stepB_holds (IH false x hc hw hr) hl fun hR => by
          obtain ⟨i, hi⟩ := hint' hR; obtain ⟨j, hj⟩ := hint hR; exact ⟨i, j, hi, hj⟩
      · obtain ⟨w, r, m', hw, hr, hl⟩ := h1 he
        have hint := fun hR => signed_int (numQ_int_of hq hR) true
        have hint' := fun hR => signed_int (numQ_int_of hr hR) true
        refine stepB_holds (IH true y hc hw hr) (q := signed true q) ?_ fun hR => by
          obtain ⟨i, hi⟩ := hint' hR; obtain ⟨j, hj⟩ := hint hR; exact ⟨i, j, hi, hj⟩
        cases s <;> simpa [ltS, signed] using hl
    split at h
    · next a b =>
      obtain ⟨hab, h⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true] at hab
      obtain ⟨u, w, hu, hw, hr⟩ := eval_bin (a := a) (b := b) (op := arith_plus) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
      obtain ⟨p, r, hp, hr, rfl⟩ := plus_num hr hq (hD _ hab.1 _ _ hu) (hD _ hab.2 _ _ hw)
      have hs : signed g (p + r) = signed g p + signed g r := by cases g <;> simp [signed]; ring
      rw [hs]
      exact boundAdd_holds h (fun _ h => IH g a h hu hp) fun _ h => IH g b h hw hr
    · next a b =>
      obtain ⟨hab, h⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true] at hab
      obtain ⟨u, w, hu, hw, hr⟩ := eval_bin (a := a) (b := b) (op := arith_minus) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
      obtain ⟨p, r, hp, hr, rfl⟩ := minus_num hr hq (hD _ hab.1 _ _ hu) (hD _ hab.2 _ _ hw)
      replace h := boundMax_cases h
      rcases h with h | h
      · have hs : signed g (p - r) = signed g p + signed (!g) r := by cases g <;> simp [signed] <;> ring
        rw [hs]
        exact boundAdd_holds h (fun _ h => IH g a h hu hp) fun _ h => IH (!g) b h hw hr
      · obtain ⟨⟨s, x, y⟩, hm, h⟩ := boundFrom_mem h
        obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
        cases h
        simp only [Bool.and_eq_true] at hc
        have hx := exprBeq_eq _ _ hc.1
        have hy := exprBeq_eq _ _ hc.2
        have key : ∀ {p r : ℚ}, ltS s r p → (R = false → ∃ i j : Int, r = i ∧ p = j) →
            (stepB R s (0, false)).Holds (p - r) := fun {p r} hl hi => by
          refine stepB_holds (b := (0, false)) (p := 0) ⟨le_rfl, fun h => by cases h⟩ ?_ fun hR => ?_
          · cases s <;> simpa [ltS] using hl
          · obtain ⟨i, j, rfl, rfl⟩ := hi hR
            exact ⟨0, j - i, by simp, by push_cast; rfl⟩
        cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx hy <;> subst hx <;> subst hy
        · obtain ⟨w', r', m', hw', hr', hl⟩ := (hI _ hm m w r hr).1 hw
          cases eval_same hO hu hw'
          cases hp.symm.trans hr'
          exact key hl fun hR => by
            obtain ⟨i, hi⟩ := numQ_int_of hr hR; obtain ⟨j, hj⟩ := numQ_int_of hp hR; exact ⟨i, j, hi, hj⟩
        · obtain ⟨w', r', m', hw', hr', hl⟩ := (hI _ hm m u p hp).1 hu
          cases eval_same hO hw hw'
          cases hr.symm.trans hr'
          have hs : signed true (p - r) = r - p := by simp [signed]
          rw [hs]
          exact key hl fun hR => by
            obtain ⟨i, hi⟩ := numQ_int_of hp hR; obtain ⟨j, hj⟩ := numQ_int_of hr hR; exact ⟨i, j, hi, hj⟩
    · next a =>
      obtain ⟨ha, h⟩ := Option.ite_none_right_eq_some.mp h
      rw [eval] at he
      split at he <;> try cases he
      next u hu =>
      obtain ⟨p, hp, rfl⟩ := neg_num he hq
      have := IH (!g) a h hu hp
      cases g <;> simpa [signed] using this
    · next a b =>
      obtain ⟨hab, h⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Bool.and_eq_true] at hab
      obtain ⟨u, w, hu, hw, hr⟩ := eval_bin (a := a) (b := b) (op := arith_times) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
      obtain ⟨p, r, hp, hr, rfl⟩ := times_num hr hq (hD _ hab.1 _ _ hu) (hD _ hab.2 _ _ hw)
      replace h := boundMax_cases h
      rcases h with h | h
      · rw [mul_comm]
        exact scaledB_holds h hw hr (fun _ h => IH _ a h hu hp) fun _ h => IH _ a h hu hp
      replace h := boundMax_cases h
      rcases h with h | h
      · exact scaledB_holds h hu hp (fun _ h => IH _ b h hw hr) fun _ h => IH _ b h hw hr
      obtain ⟨hg, h⟩ := Option.ite_none_left_eq_some.mp h
      obtain rfl := Bool.eq_false_iff.mpr hg
      exact prodB_holds h (fun _ h => IH false a h hu hp) fun _ h => IH false b h hw hr
    · next a b =>
      obtain ⟨hab, h'⟩ := Option.ite_none_right_eq_some.mp h
      clear h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
      obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := hab
      obtain ⟨u, w, hu, hw, hr⟩ := eval_bin (a := a) (b := b) (op := arith_div) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
      obtain ⟨p, r, hp, hr, h0, rfl⟩ := div_num hr hq (hD _ ha _ _ hu) (hD _ hb _ _ hw)
      exact quotB_holds h' h0 (fun _ h => IH false a h hu hp) fun _ h => IH false b h hw hr
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain rfl := litQ_ok hk he hq
      exact ⟨le_rfl, fun h => by cases h⟩

theorem NumBound.pos_ok {b : NumBound} (h : b.pos = true) {q : ℚ} (hq : b.Holds q) : 0 < q := by
  simp only [NumBound.pos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h, hs⟩
  · exact lt_of_lt_of_le h hq.1
  · exact h ▸ hq.2 hs

/-- One of the conditions of a disjunction that holds holds. -/
theorem eval_or_some {m : Int} {env : Env} : ∀ {es : List Expr},
    eval_or O P true m env es = .Ok (.BoolV true) → ∃ e ∈ es, eval O P true m env e = .Ok (.BoolV true)
  | [], h => by rw [eval_or] at h; cases h
  | e :: es, h => by
    rw [eval_or] at h
    split at h
    · next c hc =>
      cases c
      · obtain ⟨d, hd, h⟩ := eval_or_some (by simpa using h)
        exact ⟨d, .tail _ hd, h⟩
      · exact ⟨e, .head _, of_eval_bool hc⟩
    · cases h
    · cases h

/-- One of the conditions of a conjunction that doesn't hold doesn't. -/
theorem eval_and_some {m : Int} {env : Env} : ∀ {es : List Expr},
    eval_and O P true m env es = .Ok (.BoolV false) → ∃ e ∈ es, eval O P true m env e = .Ok (.BoolV false)
  | [], h => by rw [eval_and] at h; cases h
  | e :: es, h => by
    rw [eval_and] at h
    split at h
    · next c hc =>
      cases c
      · exact ⟨e, .head _, of_eval_bool hc⟩
      · obtain ⟨d, hd, h⟩ := eval_and_some (by simpa using h)
        exact ⟨d, .tail _ hd, h⟩
    · cases h
    · cases h

/-- A number of `Known.nonzero` isn't zero. -/
theorem Known.nonzero_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} (hD : RangeOk R D O P (.Env tys vs))
    {e : Expr} {m : Int} {v : Value} {q : ℚ} (he : eval O P true m (.Env tys vs) e = .Ok v) (hq : numQ R v = some q) :
    ∀ (n : Nat) {K : Known}, KnownV A O P tys K vs → Known.nonzero R D n K e = true → q ≠ 0
  | 0, K, hK, h => by
    have hI : ∀ q ∈ K.ineqs D, IneqV R O P (.Env tys vs) q := by
      intro q hq
      obtain ⟨hq, hd⟩ := List.mem_filter.mp hq
      obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨m, hm⟩ := hK.trues p hp
      simp only [Bool.and_eq_true] at hd
      exact ineqsOf_ok hO hD hm q hq hd.1 hd.2
    rintro rfl
    rw [Known.nonzero] at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h <;> obtain ⟨l, hl, h0⟩ := (Option.any_eq_true _ _).mp h <;>
      have := NumBound.pos_ok h0 (lowB_ok hO hD hI _ _ _ hl he hq) <;> simp [signed] at this
  | n + 1, K, hK, h => by
    rw [Known.nonzero] at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact Known.nonzero_ok hO hD he hq 0 hK h
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    obtain ⟨m', hm⟩ := hK.trues p hp
    split at h
    · obtain ⟨d, hd, hv⟩ := eval_or_some (by simpa only [eval] using hm)
      exact Known.nonzero_ok hO hD he hq n (knownV_assume hK hv) (List.all_eq_true.mp h d hd)
    · obtain ⟨d, hd, hv⟩ := eval_and_some (by simpa only [eval] using hm)
      exact Known.nonzero_ok hO hD he hq n (knownV_assume hK hv) (List.all_eq_true.mp h d hd)
    · cases h

/-- The zero of the numbers, in lowest terms. -/
theorem zeroV_of {v : Value} (hq : numQ R v = some 0) (hr : InRange R v) : v = zeroV R := by
  rcases numQ_cases hq with ⟨rfl, i, rfl, h⟩ | ⟨rfl, n, d, rfl, hd, h⟩
  · rw [Int.cast_eq_zero.mp h.symm]; rfl
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hn : n = 0 := by
      have := (div_eq_zero_iff.mp h.symm).resolve_right hd'
      exact_mod_cast this
    subst hn
    have h1 := (hr rfl _ d rfl).2
    unfold gcd at h1
    split at h1
    · omega
    · simp [Inox.Semantics.abs, gcd] at h1
      rw [h1]; rfl

theorem Known.nzNum_ok (hO : EvalOk O P) {K : Known} {tys : List TypeBinding} {vs : List Binding} (hK : KnownV A O P tys K vs)
    (hD : RangeOk R D O P (.Env tys vs)) : ∀ (e : Expr) {m : Int} {v : Value} {q : ℚ}, K.nzNum R D e = true →
      eval O P true m (.Env tys vs) e = .Ok v → numQ R v = some q → InRange R v → q ≠ 0 := by
  have leaf : ∀ {e : Expr} {m : Int} {v : Value} {q : ℚ}, (K.isnt (zeroV R) e || K.nonzero R D 2 e) = true →
      eval O P true m (.Env tys vs) e = .Ok v → numQ R v = some q → InRange R v → q ≠ 0 := by
    intro e m v q h he hq hr
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · rintro rfl
      exact Known.isnt_ok hO hK h he (zeroV_of hq hr)
    · exact Known.nonzero_ok hO hD he hq 2 hK h
  intro e
  induction e using Known.nzNum.induct with
  | case1 a b iha ihb =>
    intro m v q h he hq hr
    rw [Known.nzNum] at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact leaf h he hq hr
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
    obtain ⟨u, w, hu, hw, ho⟩ := eval_bin (a := a) (b := b) (op := arith_times) (by
        rw [eval]
        rcases eval O P true m (.Env tys vs) a with _ | _ | _ <;> [rcases eval O P true m (.Env tys vs) b with _ | _ | _; rfl; rfl] <;> rfl) he
    obtain ⟨p, r, hp, hs, rfl⟩ := times_num ho hq (hD _ ha _ _ hu) (hD _ hb _ _ hw)
    exact mul_ne_zero (iha h1 hu hp (hD _ ha _ _ hu)) (ihb h2 hw hs (hD _ hb _ _ hw))
  | case2 a iha =>
    intro m v q h he hq hr
    rw [Known.nzNum] at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact leaf h he hq hr
    simp only [Bool.and_eq_true] at h
    rw [eval] at he
    split at he <;> try cases he
    next u hu =>
    obtain ⟨p, hp, rfl⟩ := neg_num he hq
    exact neg_ne_zero.mpr (iha h.2 hu hp (hD _ h.1 _ _ hu))
  | case3 e h1 h2 =>
    intro m v q h he
    refine leaf ?_ he
    cases e <;> first | exact h | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-- The values of the expressions of `lowestTerms` are in lowest terms, where those of the variables are of their types. -/
theorem lowestTerms_ok {Γ : List (Id × Ty)} {env : Env}
    (hV : ∀ x, ibVarTy Γ x = some .RealType → ∀ n d, lookup_var (env_vars env) x = .Ok (.RealV n d) →
      0 < d ∧ gcd (Inox.Semantics.abs n) d = 1) : RangeOk R (lowestTerms Γ) O P env := by
  intro e
  induction e using lowestTerms.induct with
  | case1 x =>
    rintro h m v he - n d rfl
    rw [lowestTerms] at h
    obtain ⟨T, hT, h⟩ := (Option.any_eq_true _ _).mp h
    obtain rfl := ebeq_sound h
    exact hV x hT n d (by simpa only [eval] using he)
  | case2 n d =>
    rintro - m v he - n' d' rfl
    rw [eval] at he
    obtain ⟨-, a, b, h, hb, hg, -⟩ := real_num he
    cases h; exact ⟨hb, hg⟩
  | case3 a b =>
    rintro - m v he - n d rfl
    obtain ⟨u, w, -, -, h⟩ := eval_bin (a := a) (b := b) (op := arith_plus) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
    cases u <;> cases w <;> simp only [arith_plus, reduceCtorEq] at h
    all_goals first
      | (obtain ⟨-, a, b, e, hb, hg, -⟩ := real_num h; cases e; exact ⟨hb, hg⟩)
      | cases h
      | (split at h <;> simp [bv] at h)
  | case4 a b =>
    rintro - m v he - n d rfl
    obtain ⟨u, w, -, -, h⟩ := eval_bin (a := a) (b := b) (op := arith_minus) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
    cases u <;> cases w <;> simp only [arith_minus, reduceCtorEq] at h
    all_goals first
      | (obtain ⟨-, a, b, e, hb, hg, -⟩ := real_num h; cases e; exact ⟨hb, hg⟩)
      | cases h
      | (split at h <;> simp [bv] at h)
  | case5 a b =>
    rintro - m v he - n d rfl
    obtain ⟨u, w, -, -, h⟩ := eval_bin (a := a) (b := b) (op := arith_times) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
    cases u <;> cases w <;> simp only [arith_times, reduceCtorEq] at h
    all_goals first
      | (obtain ⟨-, a, b, e, hb, hg, -⟩ := real_num h; cases e; exact ⟨hb, hg⟩)
      | cases h
      | (split at h <;> simp [bv] at h)
  | case6 a b =>
    rintro - m v he - n d rfl
    obtain ⟨u, w, -, -, h⟩ := eval_bin (a := a) (b := b) (op := arith_div) (by
        rw [eval]
        rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he
    cases u <;> cases w <;> simp only [arith_div, reduceCtorEq] at h
    all_goals
      repeat' split at h
      all_goals first
        | (obtain ⟨-, a, b, e, hb, hg, -⟩ := real_num h; cases e; exact ⟨hb, hg⟩)
        | simp [bv] at h
  | case7 a ih =>
    rintro h m v he hR n d rfl
    rw [eval] at he
    split at he <;> try cases he
    next u hu =>
    cases u <;> simp only [arith_neg, bv, reduceCtorEq, Result.Ok.injEq, Value.RealV.injEq] at he
    next n' d' =>
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, h2⟩ := ih h m _ hu hR n' d' rfl
    refine ⟨h1, ?_⟩
    rw [← h2, Inox.Prim.Valid.abs_nat, Inox.Prim.Valid.abs_nat]
    congr 2
    omega
  | case8 e => 
    intro h
    exact absurd h (by simp [lowestTerms])

end Inox.Joined
