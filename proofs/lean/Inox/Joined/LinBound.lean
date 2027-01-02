/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NonZero
import all Inox.Semantics

@[expose] public section

/-!
# Lower bounds of linear forms over integers

`lowB` of `NonZero.lean` bounds an expression by intervals, term by term, so that `a - (a - b)` has no bound unless `a`
has one on both sides. Here an integer expression is read as a linear form (`linOf`): a constant and terms, each a
rational coefficient times an atom, which is an expression that isn't a sum, a difference, a negation or a product by
a numeral, or the absolute value of an expression. The terms of the same atom are added up (`LinF.norm`), which cancels
`a` in `a - (a - b)`.

A linear form is at least zero (`nonneg`) where a bound says that it is larger than `-1` and its coefficients are
integers. The bound (`lbound`) subtracts from the form positive multiples of facts, linear forms that are at least zero,
each chosen to take away one of its terms, a few deep, and bounds what remains by intervals (`ibound`, with `lowB` for
each atom, and `Known.nzNum` for an absolute value at least one). The facts are those of the comparisons that are known
to hold (`kFacts`, where one of their sides is an integer by its form, `isInt`), and those that the atoms give
(`atomFacts`): the remainder `x % y` is at least zero and below `|y|`, the quotient `x / d` by a numeral is within `d` of
`x / d`, and `|e|` is at least `e` and `-e`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The integer that an expression has as value, or its absolute value where the flag is set. -/
abbrev Atom := Bool × Expr

/-- A linear form: a constant, and coefficients of atoms. -/
abbrev LinF := ℚ × List (ℚ × Atom)

def LinF.const (c : ℚ) : LinF := (c, [])
def LinF.atom (a : Atom) : LinF := (0, [(1, a)])
def LinF.add (a b : LinF) : LinF := (a.1 + b.1, a.2 ++ b.2)
def LinF.scale (k : ℚ) (a : LinF) : LinF := (k * a.1, a.2.map fun t => (k * t.1, t.2))
def LinF.sub (a b : LinF) : LinF := a.add (b.scale (-1))

/-- The same atom. -/
def atomBeq (a b : Atom) : Bool := a.1 == b.1 && exprBeq a.2 b.2

/-- A term added to others, with those of the same atom. -/
def insTerm (t : ℚ × Atom) : List (ℚ × Atom) → List (ℚ × Atom)
  | [] => [t]
  | u :: us => if atomBeq u.2 t.2 then (u.1 + t.1, u.2) :: us else u :: insTerm t us

/-- The form with one term for each atom, of a coefficient other than zero. -/
def LinF.norm (a : LinF) : LinF := (a.1, (a.2.foldr insTerm []).filter fun t => t.1 != 0)

/-- The coefficient of an atom. -/
def LinF.coef (a : LinF) (x : Atom) : ℚ := ((a.2.find? fun t => atomBeq t.2 x).map (·.1)).getD 0

/-- The constant and the coefficients are integers. -/
def LinF.integral (a : LinF) : Bool := a.1.den == 1 && a.2.all fun t => t.1.den == 1

/-- The linear form of an integer expression. -/
def linOf : Expr → LinF
  | .IntegerLiteral i => LinF.const i
  | .Plus a b => (linOf a).add (linOf b)
  | .Minus a b => (linOf a).sub (linOf b)
  | .UMinus a => (linOf a).scale (-1)
  | .Times (.IntegerLiteral k) a => (linOf a).scale k
  | .Times a (.IntegerLiteral k) => (linOf a).scale k
  | e => LinF.atom (false, e)

/-- The value of the expression, if it has one, is an integer: by its form, and the types of its variables in `Γ`. -/
def isInt (Γ : List (Id × Ty)) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable x => (ibVarTy Γ x).any (ebeq .IntegerType)
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b => isInt Γ a || isInt Γ b
  | .UMinus a => isInt Γ a
  | _ => false

/-- The fact of an inequality `s, x, y` of `ineqsOf`: `y - x` is at least zero, or one where `s`. It needs one of the
sides to be an integer. -/
def ineqFact (Γ : List (Id × Ty)) (q : Bool × Expr × Expr) : Option LinF :=
  if isInt Γ q.2.1 || isInt Γ q.2.2 then
    some (((linOf q.2.2).sub (linOf q.2.1)).add (LinF.const (if q.1 then -1 else 0)))
  else none

/-- The facts of the comparisons that `K` knows. -/
def kFacts (Γ : List (Id × Ty)) (K : Known) : List LinF :=
  K.trues.flatMap fun p => (ineqsOf p.1 p.2).filterMap (ineqFact Γ)

/-- The facts that an atom gives. -/
def atomFacts : Atom → List LinF
  | (false, e) => match e with
    | .Remainder _ y | .Modulo _ y => [LinF.atom (false, e), (-1, [(1, (true, y)), (-1, (false, e))])]
    | .Division x (.IntegerLiteral d) =>
      [(linOf x).sub ((LinF.atom (false, e)).scale d),
        (((LinF.atom (false, e)).scale d).sub (linOf x)).add (LinF.const (|d| - 1))]
    | _ => []
  | (true, e) => [(LinF.atom (true, e)).sub (linOf e), (LinF.atom (true, e)).add (linOf e)] ++ match e with
    | .Remainder _ _ | .Modulo _ _ => [(LinF.atom (false, e)).sub (LinF.atom (true, e))]
    | _ => []

/-- A lower bound of an integer expression, or of its negation where `g`. -/
def lowI (K : Known) (g : Bool) (e : Expr) : Option ℚ :=
  (lowB false (fun _ => true) (K.ineqs fun _ => true) 8 g e).map (·.1)

/-- A lower bound of the absolute value of an integer expression. -/
def absLow (K : Known) (e : Expr) : ℚ :=
  max (if K.nzNum false (fun _ => true) e then 1 else 0) (max ((lowI K false e).getD 0) ((lowI K true e).getD 0))

/-- A lower bound of a term. -/
def termLow (K : Known) (t : ℚ × Atom) : Option ℚ :=
  if t.2.1 then (if 0 ≤ t.1 then some (t.1 * absLow K t.2.2) else none)
  else if 0 ≤ t.1 then (lowI K false t.2.2).map (t.1 * ·)
  else (lowI K true t.2.2).map (-t.1 * ·)

/-- A lower bound of a sum of terms. -/
def tsLow (K : Known) : List (ℚ × Atom) → Option ℚ
  | [] => some 0
  | t :: ts => match termLow K t, tsLow K ts with
    | some a, some b => some (a + b)
    | _, _ => none

/-- A lower bound of a linear form, by intervals. -/
def ibound (K : Known) (L : LinF) : Option ℚ := (tsLow K L.2).map (L.1 + ·)

/-- The larger of two bounds. -/
def omax : Option ℚ → Option ℚ → Option ℚ
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, o => o

/-- A lower bound of a linear form, by subtracting positive multiples of the facts `Fs` that take away one of its terms,
`n` deep. -/
def lbound (K : Known) (Fs : List LinF) : Nat → LinF → Option ℚ
  | 0, T => ibound K T
  | n + 1, T => (Fs.flatMap fun F => T.2.map fun t => (F, t.1 / F.coef t.2)).foldr
      (fun c acc => if 0 < c.2 then omax (lbound K Fs n (T.sub (c.1.scale c.2)).norm) acc else acc) (ibound K T)

/-- The linear form, of integer coefficients, is at least zero, by the facts `Fs`. -/
def nonneg (K : Known) (Fs : List LinF) (T : LinF) : Bool :=
  T.integral && (lbound K Fs 2 T.norm).any fun b => decide (-1 < b)

/-- The facts of the disequalities of integers that `K` knows: where a side is at least the other by the facts `Fs`, it is
so by one. -/
def neFacts (Γ : List (Id × Ty)) (K : Known) (Fs : List LinF) : List LinF :=
  K.trues.flatMap fun p => match p with
    | (false, .Equals x y) =>
      if isInt Γ x && isInt Γ y then
        [(linOf x).sub (linOf y), (linOf y).sub (linOf x)].filterMap fun L =>
          if (lbound K Fs 1 L.norm).any fun b => decide (-1 < b) then some (L.add (LinF.const (-1))) else none
      else []
    | _ => []

/-- The facts of the comparisons and disequalities that `K` knows. -/
def cFacts (Γ : List (Id × Ty)) (K : Known) : List LinF :=
  kFacts Γ K ++ neFacts Γ K (kFacts Γ K)

/-- The facts that an absolute value is its argument, or its negation, where the facts of `K` bound these below by zero. -/
def signFacts (Γ : List (Id × Ty)) (K : Known) : Atom → List LinF
  | (true, e) =>
    let Fs := cFacts Γ K
    let L := linOf e
    (if ((lbound K Fs 1 L.norm).any fun b => decide (0 ≤ b)) then [L.sub (LinF.atom (true, e))] else []) ++
    (if ((lbound K Fs 1 (L.scale (-1)).norm).any fun b => decide (0 ≤ b)) then [(L.scale (-1)).sub (LinF.atom (true, e))]
      else [])
  | _ => []

/-- The atoms of linear forms. -/
def atomsOf (Ls : List LinF) : List Atom := Ls.flatMap fun L => L.2.map (·.2)

/-- The facts about the forms `Ts`: those of `K`, and those of their atoms and of the atoms of these. -/
def allFacts (Γ : List (Id × Ty)) (K : Known) (Ts : List LinF) : List LinF :=
  let F1 := (atomsOf Ts).flatMap atomFacts
  cFacts Γ K ++ F1 ++ (atomsOf F1).flatMap atomFacts ++ (atomsOf Ts).flatMap (signFacts Γ K)

section
variable {A : Ask} {O : Oracle} {P : Program}

/-- The expression has an integer as value. -/
def IntVal (O : Oracle) (P : Program) (env : Env) (e : Expr) : Prop := ∃ n : Int, ∃ m, eval O P true m env e = .Ok (.IntV n)

/-- The integer value of an expression. -/
noncomputable def ival (O : Oracle) (P : Program) (env : Env) (e : Expr) : Int :=
  haveI := Classical.propDecidable (IntVal O P env e)
  if h : IntVal O P env e then h.choose else 0

noncomputable def atomV (O : Oracle) (P : Program) (env : Env) (a : Atom) : ℚ :=
  if a.1 then |((ival O P env a.2 : Int) : ℚ)| else ((ival O P env a.2 : Int) : ℚ)

noncomputable def termsV (O : Oracle) (P : Program) (env : Env) : List (ℚ × Atom) → ℚ
  | [] => 0
  | t :: ts => t.1 * atomV O P env t.2 + termsV O P env ts

/-- The value of a linear form. -/
noncomputable def linV (O : Oracle) (P : Program) (env : Env) (a : LinF) : ℚ := a.1 + termsV O P env a.2

/-- The atoms of the form have integer values. -/
def AtomsOk (O : Oracle) (P : Program) (env : Env) (a : LinF) : Prop := ∀ t ∈ a.2, IntVal O P env t.2.2

/-- A fact holds: its atoms have values, and it is at least zero. -/
def FactOk (O : Oracle) (P : Program) (env : Env) (F : LinF) : Prop := AtomsOk O P env F ∧ 0 ≤ linV O P env F

theorem ival_eq (hO : EvalOk O P) {env : Env} {e : Expr} {m : Int} {n : Int}
    (h : eval O P true m env e = .Ok (.IntV n)) : ival O P env e = n := by
  have hx : IntVal O P env e := ⟨n, m, h⟩
  unfold ival
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  obtain ⟨m', h'⟩ := hx.choose_spec
  have := eval_same hO h' h
  cases this
  rfl

theorem atomV_abs {env : Env} {e : Expr} : atomV O P env (true, e) = |((ival O P env e : Int) : ℚ)| := rfl
theorem atomV_plain {env : Env} {e : Expr} : atomV O P env (false, e) = ((ival O P env e : Int) : ℚ) := rfl

theorem termsV_append {env : Env} : ∀ (a b : List (ℚ × Atom)), termsV O P env (a ++ b) = termsV O P env a + termsV O P env b
  | [], b => by simp [termsV]
  | t :: a, b => by simp only [List.cons_append, termsV, termsV_append a b]; ring

theorem termsV_scale {env : Env} (k : ℚ) : ∀ (a : List (ℚ × Atom)),
    termsV O P env (a.map fun t => (k * t.1, t.2)) = k * termsV O P env a
  | [] => by simp [termsV]
  | t :: a => by simp only [List.map_cons, termsV, termsV_scale k a]; ring

theorem linV_const {env : Env} (c : ℚ) : linV O P env (LinF.const c) = c := by simp [linV, LinF.const, termsV]
theorem linV_atom {env : Env} (a : Atom) : linV O P env (LinF.atom a) = atomV O P env a := by
  simp [linV, LinF.atom, termsV]
theorem linV_add {env : Env} (a b : LinF) : linV O P env (a.add b) = linV O P env a + linV O P env b := by
  simp only [linV, LinF.add, termsV_append]; ring
theorem linV_scale {env : Env} (k : ℚ) (a : LinF) : linV O P env (a.scale k) = k * linV O P env a := by
  simp only [linV, LinF.scale, termsV_scale]; ring
theorem linV_sub {env : Env} (a b : LinF) : linV O P env (a.sub b) = linV O P env a - linV O P env b := by
  simp only [LinF.sub, linV_add, linV_scale]; ring

theorem atomBeq_eq {a b : Atom} (h : atomBeq a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [atomBeq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, exprBeq_eq _ _ h.2]

theorem termsV_insTerm {env : Env} (t : ℚ × Atom) : ∀ (us : List (ℚ × Atom)),
    termsV O P env (insTerm t us) = t.1 * atomV O P env t.2 + termsV O P env us
  | [] => by simp [insTerm, termsV]
  | u :: us => by
    unfold insTerm
    split
    · next h =>
      rw [← atomBeq_eq h]
      simp only [termsV]; ring
    · simp only [termsV, termsV_insTerm t us]; ring

theorem termsV_foldr {env : Env} : ∀ (ts : List (ℚ × Atom)), termsV O P env (ts.foldr insTerm []) = termsV O P env ts
  | [] => rfl
  | t :: ts => by simp only [List.foldr_cons, termsV_insTerm, termsV_foldr ts, termsV]

theorem termsV_filter {env : Env} : ∀ (ts : List (ℚ × Atom)),
    termsV O P env (ts.filter fun t => t.1 != 0) = termsV O P env ts
  | [] => rfl
  | t :: ts => by
    by_cases h : t.1 = 0
    · simp [h, termsV, termsV_filter ts]
    · simp [h, termsV, termsV_filter ts]

theorem linV_norm {env : Env} (a : LinF) : linV O P env a.norm = linV O P env a := by
  simp only [linV, LinF.norm, termsV_filter, termsV_foldr]

theorem mem_insTerm {t t' : ℚ × Atom} : ∀ {us : List (ℚ × Atom)}, t' ∈ insTerm t us → t'.2 = t.2 ∨ ∃ u ∈ us, u.2 = t'.2
  | [], h => by simp [insTerm] at h; exact .inl (by rw [h])
  | u :: us, h => by
    unfold insTerm at h
    split at h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨u, .head _, rfl⟩
      · exact .inr ⟨t', .tail _ h, rfl⟩
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨t', .head _, rfl⟩
      · rcases mem_insTerm h with h | ⟨w, hw, h⟩
        · exact .inl h
        · exact .inr ⟨w, .tail _ hw, h⟩

theorem mem_foldr_insTerm {t' : ℚ × Atom} : ∀ {ts : List (ℚ × Atom)}, t' ∈ ts.foldr insTerm [] → ∃ u ∈ ts, u.2 = t'.2
  | [], h => by simp at h
  | t :: ts, h => by
    rcases mem_insTerm h with h | ⟨u, hu, h⟩
    · exact ⟨t, .head _, h.symm⟩
    · obtain ⟨w, hw, h'⟩ := mem_foldr_insTerm hu
      exact ⟨w, .tail _ hw, h'.trans h⟩

theorem atomsOk_norm {env : Env} {a : LinF} (h : AtomsOk O P env a) : AtomsOk O P env a.norm := by
  intro t ht
  obtain ⟨u, hu, he⟩ := mem_foldr_insTerm (List.mem_filter.mp ht).1
  rw [← he]
  exact h u hu

theorem atomsOk_add {env : Env} {a b : LinF} (ha : AtomsOk O P env a) (hb : AtomsOk O P env b) :
    AtomsOk O P env (a.add b) := fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)

theorem atomsOk_scale {env : Env} {a : LinF} (k : ℚ) (ha : AtomsOk O P env a) : AtomsOk O P env (a.scale k) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact ha u hu

theorem atomsOk_sub {env : Env} {a b : LinF} (ha : AtomsOk O P env a) (hb : AtomsOk O P env b) :
    AtomsOk O P env (a.sub b) := atomsOk_add ha (atomsOk_scale _ hb)

theorem atomsOk_const {env : Env} (c : ℚ) : AtomsOk O P env (LinF.const c) := fun _ h => by simp [LinF.const] at h

theorem atomsOk_atom {env : Env} {a : Atom} (h : IntVal O P env a.2) : AtomsOk O P env (LinF.atom a) := by
  intro t ht
  simp only [LinF.atom, List.mem_singleton] at ht
  subst ht
  exact h

/-! ## Integer operations -/

theorem plus_int {u w : Value} {n : Int} (h : arith_plus u w = .Ok (.IntV n)) :
    ∃ i j, u = .IntV i ∧ w = .IntV j ∧ n = i + j := by
  cases u <;> cases w <;> simp only [arith_plus, reduceCtorEq, Result.Ok.injEq, Value.IntV.injEq] at h
  all_goals first
    | exact ⟨_, _, rfl, rfl, h.symm⟩
    | (obtain ⟨-, a, b, he, -⟩ := real_num h; cases he)
    | (split at h <;> simp [bv] at h)

theorem minus_int {u w : Value} {n : Int} (h : arith_minus u w = .Ok (.IntV n)) :
    ∃ i j, u = .IntV i ∧ w = .IntV j ∧ n = i - j := by
  cases u <;> cases w <;> simp only [arith_minus, reduceCtorEq, Result.Ok.injEq, Value.IntV.injEq] at h
  all_goals first
    | exact ⟨_, _, rfl, rfl, h.symm⟩
    | (obtain ⟨-, a, b, he, -⟩ := real_num h; cases he)
    | (split at h <;> simp [bv] at h)

theorem times_int {u w : Value} {n : Int} (h : arith_times u w = .Ok (.IntV n)) :
    ∃ i j, u = .IntV i ∧ w = .IntV j ∧ n = i * j := by
  cases u <;> cases w <;> simp only [arith_times, reduceCtorEq, Result.Ok.injEq, Value.IntV.injEq] at h
  all_goals first
    | exact ⟨_, _, rfl, rfl, h.symm⟩
    | (obtain ⟨-, a, b, he, -⟩ := real_num h; cases he)
    | (split at h <;> simp [bv] at h)

theorem neg_int {u : Value} {n : Int} (h : arith_neg u = .Ok (.IntV n)) : ∃ i, u = .IntV i ∧ n = -i := by
  cases u <;> simp [arith_neg, bv] at h
  exact ⟨_, rfl, h.symm⟩

theorem div_int {u w : Value} {n : Int} (h : arith_div u w = .Ok (.IntV n)) :
    ∃ i j, u = .IntV i ∧ w = .IntV j ∧ j ≠ 0 ∧ n = i / j := by
  cases u <;> cases w <;> simp only [arith_div, reduceCtorEq] at h
  all_goals first
    | (split at h
       · cases h
       · next hj => simp only [Result.Ok.injEq, Value.IntV.injEq] at h; exact ⟨_, _, rfl, rfl, hj, h.symm⟩)
    | (split at h
       · cases h
       · obtain ⟨-, a, b, he, -⟩ := real_num h; cases he)
    | (split at h <;> (repeat' split at h) <;> simp [bv] at h)

theorem rem_int {u w : Value} {n : Int} (h : arith_rem u w = .Ok (.IntV n)) :
    ∃ i j, u = .IntV i ∧ w = .IntV j ∧ j ≠ 0 ∧ n = i % j := by
  cases u <;> cases w <;> simp only [arith_rem, reduceCtorEq] at h
  all_goals first
    | (split at h
       · cases h
       · next hj => simp only [Result.Ok.injEq, Value.IntV.injEq] at h; exact ⟨_, _, rfl, rfl, hj, h.symm⟩)
    | (split at h <;> (repeat' split at h) <;> simp [bv] at h)

theorem mod_int {u w : Value} {n : Int} (h : arith_mod u w = .Ok (.IntV n)) :
    ∃ i j, u = .IntV i ∧ w = .IntV j ∧ j ≠ 0 ∧ n = i % j := by
  cases u <;> cases w <;> simp only [arith_mod, reduceCtorEq] at h
  all_goals first
    | (split at h
       · cases h
       · next hj => simp only [Result.Ok.injEq, Value.IntV.injEq] at h; exact ⟨_, _, rfl, rfl, hj, h.symm⟩)
    | (split at h <;> (repeat' split at h) <;> simp [bv] at h)

theorem eval_plus {m : Int} {env : Env} {a b : Expr} {r : Value} (he : eval O P true m env (.Plus a b) = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ arith_plus v w = .Ok r :=
  eval_bin (a := a) (b := b) (op := arith_plus) (by
    rw [eval]; rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he

theorem eval_minus {m : Int} {env : Env} {a b : Expr} {r : Value} (he : eval O P true m env (.Minus a b) = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ arith_minus v w = .Ok r :=
  eval_bin (a := a) (b := b) (op := arith_minus) (by
    rw [eval]; rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he

theorem eval_times {m : Int} {env : Env} {a b : Expr} {r : Value} (he : eval O P true m env (.Times a b) = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ arith_times v w = .Ok r :=
  eval_bin (a := a) (b := b) (op := arith_times) (by
    rw [eval]; rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he

theorem eval_div {m : Int} {env : Env} {a b : Expr} {r : Value} (he : eval O P true m env (.Division a b) = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ arith_div v w = .Ok r :=
  eval_bin (a := a) (b := b) (op := arith_div) (by
    rw [eval]; rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he

theorem eval_rem {m : Int} {env : Env} {a b : Expr} {r : Value} (he : eval O P true m env (.Remainder a b) = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ arith_rem v w = .Ok r :=
  eval_bin (a := a) (b := b) (op := arith_rem) (by
    rw [eval]; rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he

theorem eval_mod {m : Int} {env : Env} {a b : Expr} {r : Value} (he : eval O P true m env (.Modulo a b) = .Ok r) :
    ∃ v w, eval O P true m env a = .Ok v ∧ eval O P true m env b = .Ok w ∧ arith_mod v w = .Ok r :=
  eval_bin (a := a) (b := b) (op := arith_mod) (by
    rw [eval]; rcases eval O P true m env a with _ | _ | _ <;> [rcases eval O P true m env b with _ | _ | _; rfl; rfl] <;> rfl) he

theorem eval_neg {m : Int} {env : Env} {a : Expr} {r : Value} (he : eval O P true m env (.UMinus a) = .Ok r) :
    ∃ v, eval O P true m env a = .Ok v ∧ arith_neg v = .Ok r := by
  rw [eval] at he
  split at he <;> try cases he
  next v hv => exact ⟨v, hv, he⟩

/-- The linear form of an integer expression has its value. -/
theorem linOf_ok (hO : EvalOk O P) {env : Env} : ∀ (e : Expr) {m : Int} {n : Int},
    eval O P true m env e = .Ok (.IntV n) → AtomsOk O P env (linOf e) ∧ linV O P env (linOf e) = n := by
  intro e
  induction e using linOf.induct with
  | case1 i =>
    intro m n he
    rw [eval] at he; cases he
    exact ⟨atomsOk_const _, by rw [linOf, linV_const]⟩
  | case2 a b iha ihb =>
    intro m n he
    obtain ⟨v, w, hv, hw, h⟩ := eval_plus he
    obtain ⟨i, j, rfl, rfl, rfl⟩ := plus_int h
    obtain ⟨h1, h2⟩ := iha hv
    obtain ⟨h3, h4⟩ := ihb hw
    exact ⟨atomsOk_add h1 h3, by rw [linOf, linV_add, h2, h4]; push_cast; ring⟩
  | case3 a b iha ihb =>
    intro m n he
    obtain ⟨v, w, hv, hw, h⟩ := eval_minus he
    obtain ⟨i, j, rfl, rfl, rfl⟩ := minus_int h
    obtain ⟨h1, h2⟩ := iha hv
    obtain ⟨h3, h4⟩ := ihb hw
    exact ⟨atomsOk_sub h1 h3, by rw [linOf, linV_sub, h2, h4]; push_cast; ring⟩
  | case4 a iha =>
    intro m n he
    obtain ⟨v, hv, h⟩ := eval_neg he
    obtain ⟨i, rfl, rfl⟩ := neg_int h
    obtain ⟨h1, h2⟩ := iha hv
    exact ⟨atomsOk_scale _ h1, by rw [linOf, linV_scale, h2]; push_cast; ring⟩
  | case5 k a iha =>
    intro m n he
    obtain ⟨v, w, hv, hw, h⟩ := eval_times he
    obtain ⟨i, j, rfl, rfl, rfl⟩ := times_int h
    rw [eval] at hv; cases hv
    obtain ⟨h1, h2⟩ := iha hw
    exact ⟨atomsOk_scale _ h1, by rw [linOf, linV_scale, h2]; push_cast; ring⟩
  | case6 a k hk iha =>
    intro m n he
    obtain ⟨v, w, hv, hw, h⟩ := eval_times he
    obtain ⟨i, j, rfl, rfl, rfl⟩ := times_int h
    rw [eval] at hw; cases hw
    obtain ⟨h1, h2⟩ := iha hv
    have hl : linOf (.Times a (.IntegerLiteral k)) = (linOf a).scale k := by
      cases a <;> first | rfl | exact absurd rfl (hk _)
    rw [hl]
    exact ⟨atomsOk_scale _ h1, by rw [linV_scale, h2]; push_cast; ring⟩
  | case7 e h1 h2 h3 h4 h5 h6 =>
    intro m n he
    have : linOf e = LinF.atom (false, e) := by
      unfold linOf
      split
      all_goals first
        | rfl
        | (exfalso; first | exact h1 _ rfl | exact h2 _ _ rfl | exact h3 _ _ rfl | exact h4 _ rfl | exact h5 _ _ rfl | exact h6 _ _ rfl)
    rw [this]
    exact ⟨atomsOk_atom ⟨n, m, he⟩, by rw [linV_atom, atomV_plain, ival_eq hO he]⟩

/-- The integer variables of `Γ` have integer values. -/
def IntCtx (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x a, (ibVarTy Γ x).any (ebeq .IntegerType) = true → lookup_var vs x = .Ok a → ∃ n, a = .IntV n

theorem intCtx_of {Γ : List (Id × Ty)} {vs : List Binding} (h : CtxVA A P Γ vs) : IntCtx Γ vs := by
  intro x a hx ha
  cases hT : ibVarTy Γ x with
  | none => simp [hT] at hx
  | some T =>
  simp only [hT, Option.any_some] at hx
  obtain rfl := ebeq_sound hx
  have := h x _ a hT ha
  cases this
  next hb => cases a <;> simp_all [baseV, erase]

theorem int_l {op : Value → Value → Result Value} (hop : ∀ u w r n, op u w = .Ok r → (u = .IntV n ∨ w = .IntV n) →
    ∃ k, r = .IntV k) {u w r : Value} (h : op u w = .Ok r) (hu : (∃ n, u = .IntV n) ∨ ∃ n, w = .IntV n) :
    ∃ k, r = .IntV k := by
  rcases hu with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact hop u w r n h (.inl hn)
  · exact hop u w r n h (.inr hn)

/-- The value of an expression of `isInt` is an integer. -/
theorem isInt_ok {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} (hΓ : IntCtx Γ vs) :
    ∀ (e : Expr) {m : Int} {v : Value}, isInt Γ e = true → eval O P true m (.Env tys vs) e = .Ok v → ∃ n, v = .IntV n := by
  intro e
  induction e using isInt.induct with
  | case1 i => intro m v _ he; rw [eval] at he; cases he; exact ⟨_, rfl⟩
  | case2 x => intro m v h he; simp only [eval, env_vars] at he; exact hΓ x v h he
  | case3 a b iha ihb =>
    intro m v h he
    obtain ⟨u, w, hu, hw, ho⟩ := eval_plus he
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_plus] at ho; exact ⟨_, ho.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_plus] at ho; exact ⟨_, ho.symm⟩
  | case4 a b iha ihb =>
    intro m v h he
    obtain ⟨u, w, hu, hw, ho⟩ := eval_minus he
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_minus] at ho; exact ⟨_, ho.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_minus] at ho; exact ⟨_, ho.symm⟩
  | case5 a b iha ihb =>
    intro m v h he
    obtain ⟨u, w, hu, hw, ho⟩ := eval_times he
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_times] at ho; exact ⟨_, ho.symm⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_times] at ho; exact ⟨_, ho.symm⟩
  | case6 a b iha ihb =>
    intro m v h he
    obtain ⟨u, w, hu, hw, ho⟩ := eval_div he
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_div] at ho; split at ho <;> cases ho; exact ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_div] at ho; split at ho <;> cases ho; exact ⟨_, rfl⟩
  | case7 a b iha ihb =>
    intro m v h he
    obtain ⟨u, w, hu, hw, ho⟩ := eval_rem he
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_rem] at ho; split at ho <;> cases ho; exact ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_rem] at ho; split at ho <;> cases ho; exact ⟨_, rfl⟩
  | case8 a b iha ihb =>
    intro m v h he
    obtain ⟨u, w, hu, hw, ho⟩ := eval_mod he
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain ⟨i, rfl⟩ := iha h hu
      cases w <;> simp [arith_mod] at ho; split at ho <;> cases ho; exact ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := ihb h hw
      cases u <;> simp [arith_mod] at ho; split at ho <;> cases ho; exact ⟨_, rfl⟩
  | case9 a iha =>
    intro m v h he
    obtain ⟨u, hu, ho⟩ := eval_neg he
    obtain ⟨i, rfl⟩ := iha h hu
    simp [arith_neg] at ho; exact ⟨_, ho.symm⟩
  | case10 e h1 h2 h3 h4 h5 h6 h7 h8 h9 => intro m v h; exact absurd h (by cases e <;> simp_all [isInt])


/-! ## Facts -/

/-- The sides of the inequalities of a comparison that has a value have values. -/
theorem ineqsOf_sides {m : Int} {env : Env} {b : Bool} {c : Expr} (h : eval O P true m env c = .Ok (.BoolV b)) :
    ∀ q ∈ ineqsOf b c, (∃ v, eval O P true m env q.2.1 = .Ok v) ∧ ∃ w, eval O P true m env q.2.2 = .Ok w := by
  intro q hq
  cases c <;> simp only [ineqsOf, List.not_mem_nil] at hq <;> rw [eval] at h <;> split at h <;> try cases h
  all_goals
    next v hv =>
    split at h <;> try cases h
    next w hw =>
    revert hq
    split <;> intro hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl <;>
      first | exact ⟨⟨_, hv⟩, ⟨_, hw⟩⟩ | exact ⟨⟨_, hw⟩, ⟨_, hv⟩⟩

theorem rangeOk_int {env : Env} : RangeOk false (fun _ => true) O P env := fun _ _ _ _ _ h => by cases h

/-- The fact of an inequality of a comparison that has a value holds, where the value of one of its sides is an integer. -/
theorem cmpFact_ok (hO : EvalOk O P) {env : Env} {m : Int} {b : Bool} {c : Expr}
    (hm : eval O P true m env c = .Ok (.BoolV b)) {q : Bool × Expr × Expr} (hq : q ∈ ineqsOf b c)
    (hi : (∀ v, eval O P true m env q.2.1 = .Ok v → ∃ n, v = .IntV n) ∨
      ∀ v, eval O P true m env q.2.2 = .Ok v → ∃ n, v = .IntV n) :
    FactOk O P env (((linOf q.2.2).sub (linOf q.2.1)).add (LinF.const (if q.1 then -1 else 0))) := by
  have hI := ineqsOf_ok hO rangeOk_int hm q hq rfl rfl
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := ineqsOf_sides hm q hq
  obtain ⟨i, j, rfl, rfl, hl⟩ : ∃ i j : Int, v = .IntV i ∧ w = .IntV j ∧ ltS q.1 (i : ℚ) (j : ℚ) := by
    rcases hi with hi | hi
    · obtain ⟨i, rfl⟩ := hi _ hv
      obtain ⟨w', r, m', hw', hr, hl⟩ := (hI m _ _ (numQ_int i)).1 hv
      obtain rfl := eval_same hO hw hw'
      rcases numQ_cases hr with ⟨-, j, rfl, rfl⟩ | ⟨h, -⟩
      · exact ⟨i, j, rfl, rfl, hl⟩
      · cases h
    · obtain ⟨j, rfl⟩ := hi _ hw
      obtain ⟨v', r, m', hv', hr, hl⟩ := (hI m _ _ (numQ_int j)).2 hw
      obtain rfl := eval_same hO hv hv'
      rcases numQ_cases hr with ⟨-, i, rfl, rfl⟩ | ⟨h, -⟩
      · exact ⟨i, j, rfl, rfl, hl⟩
      · cases h
  obtain ⟨a1, a2⟩ := linOf_ok hO _ hv
  obtain ⟨a3, a4⟩ := linOf_ok hO _ hw
  refine ⟨atomsOk_add (atomsOk_sub a3 a1) (atomsOk_const _), ?_⟩
  rw [linV_add, linV_sub, a2, a4, linV_const]
  cases hs : q.1 <;> simp only [ltS, hs, Bool.false_eq_true, ite_false, ite_true] at hl ⊢
  · have : i ≤ j := by exact_mod_cast hl
    have : ((i : ℤ) : ℚ) ≤ j := by exact_mod_cast this
    linarith
  · have : i + 1 ≤ j := by exact_mod_cast hl
    have : ((i + 1 : ℤ) : ℚ) ≤ j := by exact_mod_cast this
    push_cast at this
    linarith

/-- The facts of the comparisons that are known hold. -/
theorem kFacts_ok (hO : EvalOk O P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) (hΓ : IntCtx Γ vs) : ∀ F ∈ kFacts Γ K, FactOk O P (.Env tys vs) F := by
  intro F hF
  obtain ⟨p, hp, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨q, hq, hF⟩ := List.mem_filterMap.mp hF
  obtain ⟨m, hm⟩ := hK.trues p hp
  simp only [ineqFact] at hF
  split at hF
  rotate_left
  · cases hF
  next hi =>
  cases hF
  exact cmpFact_ok hO hm hq ((Bool.or_eq_true _ _ ▸ hi).imp (fun h v => isInt_ok hΓ _ h) fun h v => isInt_ok hΓ _ h)

theorem abs_cast (i : Int) : |((i : Int) : ℚ)| = ((|i| : Int) : ℚ) := by push_cast; rfl

/-- The facts of an atom that has a value hold. -/
theorem atomFacts_ok (hO : EvalOk O P) {env : Env} (a : Atom) (ha : IntVal O P env a.2) :
    ∀ F ∈ atomFacts a, FactOk O P env F := by
  obtain ⟨n, m, he⟩ := ha
  intro F hF
  unfold atomFacts at hF
  split at hF
  · next e =>
    split at hF
    · next x y =>
      obtain ⟨u, w, hu, hw, ho⟩ := eval_rem he
      obtain ⟨i, j, rfl, rfl, hj, rfl⟩ := rem_int ho
      have h1 := Int.emod_nonneg i hj
      have h2 := Int.emod_lt i hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · refine ⟨atomsOk_atom ⟨_, m, he⟩, ?_⟩
        rw [linV_atom, atomV_plain, ival_eq hO he]; exact_mod_cast h1
      · refine ⟨fun t ht => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨_, m, hw⟩
          · exact ⟨_, m, he⟩
        · simp only [linV, termsV, atomV_abs, atomV_plain, ival_eq hO hw, ival_eq hO he, abs_cast]
          have : ((i % j + 1 : ℤ) : ℚ) ≤ ((|j| : ℤ) : ℚ) := by exact_mod_cast h2
          push_cast at this ⊢
          linarith
    · next x y =>
      obtain ⟨u, w, hu, hw, ho⟩ := eval_mod he
      obtain ⟨i, j, rfl, rfl, hj, rfl⟩ := mod_int ho
      have h1 := Int.emod_nonneg i hj
      have h2 := Int.emod_lt i hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · refine ⟨atomsOk_atom ⟨_, m, he⟩, ?_⟩
        rw [linV_atom, atomV_plain, ival_eq hO he]; exact_mod_cast h1
      · refine ⟨fun t ht => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨_, m, hw⟩
          · exact ⟨_, m, he⟩
        · simp only [linV, termsV, atomV_abs, atomV_plain, ival_eq hO hw, ival_eq hO he, abs_cast]
          have : ((i % j + 1 : ℤ) : ℚ) ≤ ((|j| : ℤ) : ℚ) := by exact_mod_cast h2
          push_cast at this ⊢
          linarith
    · next x d =>
      obtain ⟨u, w, hu, hw, ho⟩ := eval_div he
      obtain ⟨i, j, rfl, rfl, hj, rfl⟩ := div_int ho
      rw [eval] at hw; cases hw
      have h1 := Int.emod_nonneg i hj
      have h2 := Int.emod_lt i hj
      have h3 := Int.emod_def i d
      obtain ⟨a1, a2⟩ := linOf_ok hO _ hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · refine ⟨atomsOk_sub a1 (atomsOk_scale _ (atomsOk_atom ⟨_, m, he⟩)), ?_⟩
        rw [linV_sub, linV_scale, linV_atom, atomV_plain, ival_eq hO he, a2]
        have : ((i % d : ℤ) : ℚ) = i - d * ((i / d : ℤ) : ℚ) := by rw [h3]; push_cast; ring
        have h1' : (0 : ℚ) ≤ ((i % d : ℤ) : ℚ) := by exact_mod_cast h1
        linarith
      · refine ⟨atomsOk_add (atomsOk_sub (atomsOk_scale _ (atomsOk_atom ⟨_, m, he⟩)) a1) (atomsOk_const _), ?_⟩
        rw [linV_add, linV_sub, linV_scale, linV_atom, atomV_plain, ival_eq hO he, a2, linV_const]
        have : ((i % d : ℤ) : ℚ) = i - d * ((i / d : ℤ) : ℚ) := by rw [h3]; push_cast; ring
        have h2' : ((i % d + 1 : ℤ) : ℚ) ≤ ((|d| : ℤ) : ℚ) := by exact_mod_cast h2
        push_cast at h2' ⊢
        linarith
    · simp at hF
  · next e =>
    obtain ⟨a1, a2⟩ := linOf_ok hO _ he
    have hA : AtomsOk O P env (LinF.atom (true, e)) := atomsOk_atom ⟨_, m, he⟩
    have hv : atomV O P env (true, e) = |(n : ℚ)| := by rw [atomV_abs, ival_eq hO he]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with (rfl | rfl) | hF
    · refine ⟨atomsOk_sub hA a1, ?_⟩
      rw [linV_sub, linV_atom, hv, a2]
      linarith [le_abs_self (n : ℚ)]
    · refine ⟨atomsOk_add hA a1, ?_⟩
      rw [linV_add, linV_atom, hv, a2]
      linarith [neg_abs_le (n : ℚ)]
    · have h0 : 0 ≤ n → FactOk O P env ((LinF.atom (false, e)).sub (LinF.atom (true, e))) := fun h0 => by
        refine ⟨atomsOk_sub (atomsOk_atom ⟨_, m, he⟩) hA, ?_⟩
        rw [linV_sub, linV_atom, linV_atom, hv, atomV_plain, ival_eq hO he]
        rw [abs_of_nonneg (by exact_mod_cast h0)]; simp
      split at hF
      · next x y =>
        simp only [List.mem_singleton] at hF; subst hF
        obtain ⟨u, w, hu, hw, ho⟩ := eval_rem he
        obtain ⟨i, j, rfl, rfl, hj, rfl⟩ := rem_int ho
        exact h0 (Int.emod_nonneg i hj)
      · next x y =>
        simp only [List.mem_singleton] at hF; subst hF
        obtain ⟨u, w, hu, hw, ho⟩ := eval_mod he
        obtain ⟨i, j, rfl, rfl, hj, rfl⟩ := mod_int ho
        exact h0 (Int.emod_nonneg i hj)
      · simp at hF

theorem mem_atomsOf {a : Atom} {Ls : List LinF} (h : a ∈ atomsOf Ls) : ∃ L ∈ Ls, ∃ t ∈ L.2, t.2 = a := by
  obtain ⟨L, hL, h⟩ := List.mem_flatMap.mp h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  exact ⟨L, hL, t, ht, rfl⟩

theorem atomsFacts_ok (hO : EvalOk O P) {env : Env} {Ls : List LinF} (h : ∀ L ∈ Ls, AtomsOk O P env L) :
    ∀ F ∈ (atomsOf Ls).flatMap atomFacts, FactOk O P env F := by
  intro F hF
  obtain ⟨a, ha, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨L, hL, t, ht, rfl⟩ := mem_atomsOf ha
  exact atomFacts_ok hO _ (h L hL t ht) F hF

/-! ## Bounds -/

theorem ineqs_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) : ∀ q ∈ K.ineqs (fun _ => true), IneqV false O P (.Env tys vs) q := by
  intro q hq
  obtain ⟨hq, -⟩ := List.mem_filter.mp hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨m, hm⟩ := hK.trues p hp
  exact ineqsOf_ok hO rangeOk_int hm q hq rfl rfl

theorem lowI_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {g : Bool} {e : Expr} {b : ℚ} (h : lowI K g e = some b) {m : Int} {n : Int}
    (he : eval O P true m (.Env tys vs) e = .Ok (.IntV n)) : b ≤ signed g n := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (lowB_ok hO rangeOk_int (ineqs_ok hO hK) 8 g e hl he (numQ_int n)).1

theorem absLow_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {e : Expr} {m : Int} {n : Int}
    (he : eval O P true m (.Env tys vs) e = .Ok (.IntV n)) : absLow K e ≤ |(n : ℚ)| := by
  unfold absLow
  refine max_le ?_ (max_le ?_ ?_)
  · split
    · next h =>
      have := Known.nzNum_ok hO hK rangeOk_int e h he (numQ_int n) (fun h => by cases h)
      have hn : n ≠ 0 := by exact_mod_cast this
      rw [abs_cast]
      exact_mod_cast Int.one_le_abs hn
    · exact abs_nonneg _
  · cases h : lowI K false e with
    | none => exact abs_nonneg _
    | some b => exact le_trans (lowI_ok hO hK h he) (le_abs_self _)
  · cases h : lowI K true e with
    | none => exact abs_nonneg _
    | some b => exact le_trans (lowI_ok hO hK h he) (by simp only [signed, ite_true]; exact neg_le_abs _)

theorem termLow_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {t : ℚ × Atom} (ht : IntVal O P (.Env tys vs) t.2.2) {b : ℚ}
    (h : termLow K t = some b) : b ≤ t.1 * atomV O P (.Env tys vs) t.2 := by
  obtain ⟨n, m, he⟩ := ht
  obtain ⟨a, s, e⟩ := t
  simp only at he
  unfold termLow at h
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
  · rw [atomV_plain, ival_eq hO he]
    split at h
    · next ha =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact mul_le_mul_of_nonneg_left (by simpa [signed] using lowI_ok hO hK hc he) ha
    · next ha =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      have := lowI_ok hO hK hc he
      simp only [signed, ite_true] at this
      simp only
      nlinarith
  · rw [atomV_abs, ival_eq hO he]
    split at h
    · next ha => cases h; exact mul_le_mul_of_nonneg_left (absLow_ok hO hK he) ha
    · cases h

theorem tsLow_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) : ∀ {ts : List (ℚ × Atom)} {b : ℚ}, (∀ t ∈ ts, IntVal O P (.Env tys vs) t.2.2) →
      tsLow K ts = some b → b ≤ termsV O P (.Env tys vs) ts
  | [], b, _, h => by cases h; simp [termsV]
  | t :: ts, b, hts, h => by
    simp only [tsLow] at h
    split at h
    · next a c h1 h2 =>
      cases h
      simp only [termsV]
      exact add_le_add (termLow_ok hO hK (hts t (.head _)) h1) (tsLow_ok hO hK (fun u hu => hts u (.tail _ hu)) h2)
    · cases h

theorem ibound_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {L : LinF} (hL : AtomsOk O P (.Env tys vs) L) {b : ℚ} (h : ibound K L = some b) :
    b ≤ linV O P (.Env tys vs) L := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  have := tsLow_ok hO hK hL hc
  simp only [linV]
  linarith

theorem omax_cases {a b : Option ℚ} {x : ℚ} (h : omax a b = some x) : a = some x ∨ b = some x := by
  cases a <;> cases b <;> simp only [omax, Option.some.injEq, reduceCtorEq] at h
  · exact .inr (by rw [h])
  · exact .inl (by rw [h])
  · next a b =>
    rcases max_choice a b with e | e <;> rw [e] at h <;> subst h
    · exact .inl rfl
    · exact .inr rfl

/-- The bounds of `lbound` hold. -/
theorem lbound_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {Fs : List LinF} (hF : ∀ F ∈ Fs, FactOk O P (.Env tys vs) F) :
    ∀ (n : Nat) {T : LinF} {b : ℚ}, AtomsOk O P (.Env tys vs) T → lbound K Fs n T = some b →
      b ≤ linV O P (.Env tys vs) T
  | 0, T, b, hT, h => ibound_ok hO hK hT h
  | n + 1, T, b, hT, h => by
    simp only [lbound] at h
    have key : ∀ (cs' : List (LinF × ℚ)), (∀ c ∈ cs', c.1 ∈ Fs) → cs'.foldr
        (fun c acc => if 0 < c.2 then omax (lbound K Fs n (T.sub (c.1.scale c.2)).norm) acc else acc)
        (ibound K T) = some b → b ≤ linV O P (.Env tys vs) T := by
      intro cs' hcs h
      induction cs' with
      | nil => exact ibound_ok hO hK hT h
      | cons c cs' ih =>
        simp only [List.foldr_cons] at h
        split at h
        · next hc =>
          rcases omax_cases h with h | h
          · have hF' := hF c.1 (hcs c (.head _))
            have := lbound_ok hO hK hF n (atomsOk_norm (atomsOk_sub hT (atomsOk_scale _ hF'.1))) h
            rw [linV_norm, linV_sub, linV_scale] at this
            nlinarith [hF'.2]
          · exact ih (fun c hc => hcs c (.tail _ hc)) h
        · exact ih (fun c hc => hcs c (.tail _ hc)) h
    refine key _ (fun c hc => ?_) h
    obtain ⟨F, hF, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    exact hF

/-- The facts of the disequalities that are known hold. -/
theorem neFacts_ok (hO : EvalOk O P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) (hΓ : IntCtx Γ vs) {Fs : List LinF} (hF : ∀ F ∈ Fs, FactOk O P (.Env tys vs) F) :
    ∀ F ∈ neFacts Γ K Fs, FactOk O P (.Env tys vs) F := by
  intro F h
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
  split at h
  rotate_left
  · cases h
  next x y =>
  split at h
  rotate_left
  · cases h
  next hi =>
  obtain ⟨hx, hy⟩ := (Bool.and_eq_true _ _).mp hi
  obtain ⟨m, hm⟩ := hK.trues _ hp
  rw [eval] at hm
  split at hm <;> try cases hm
  next v hv =>
  split at hm <;> try cases hm
  next w hw =>
  obtain ⟨i, rfl⟩ := isInt_ok hΓ _ hx hv
  obtain ⟨j, rfl⟩ := isInt_ok hΓ _ hy hw
  have hne : i ≠ j := by
    rintro rfl
    rw [hO.rest.value_eq] at hm
    simp at hm
  obtain ⟨a1, a2⟩ := linOf_ok hO _ hv
  obtain ⟨a3, a4⟩ := linOf_ok hO _ hw
  -- a difference that isn't zero is at least one where it is above `-1`
  have key : ∀ {L : LinF} {z : ℤ}, AtomsOk O P (.Env tys vs) L → linV O P (.Env tys vs) L = z → z ≠ 0 →
      ((lbound K Fs 1 L.norm).any fun b => decide (-1 < b)) = true →
      FactOk O P (.Env tys vs) (L.add (LinF.const (-1))) := by
    intro L z hL hz h0 hb
    simp only [Option.any_eq_true, decide_eq_true_eq] at hb
    obtain ⟨b, hb, hlt⟩ := hb
    have h1 := lbound_ok hO hK hF 1 (atomsOk_norm hL) hb
    rw [linV_norm, hz] at h1
    have h2 : (-1 : ℚ) < z := lt_of_lt_of_le hlt h1
    have h2 : (-1 : ℤ) < z := by exact_mod_cast h2
    have h3 : (1 : ℤ) ≤ z := by omega
    have h3 : (1 : ℚ) ≤ z := by exact_mod_cast h3
    refine ⟨atomsOk_add hL (atomsOk_const _), ?_⟩
    rw [linV_add, hz, linV_const]
    linarith
  simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨L, hL, h⟩ := h
  split at h
  rotate_left
  · cases h
  next hb =>
  cases h
  rcases hL with rfl | rfl
  · exact key (z := i - j) (atomsOk_sub a1 a3) (by rw [linV_sub, a2, a4]; push_cast; rfl) (by omega) hb
  · exact key (z := j - i) (atomsOk_sub a3 a1) (by rw [linV_sub, a2, a4]; push_cast; rfl) (by omega) hb

theorem cFacts_ok (hO : EvalOk O P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) (hΓ : IntCtx Γ vs) : ∀ F ∈ cFacts Γ K, FactOk O P (.Env tys vs) F := by
  intro F h
  rcases List.mem_append.mp h with h | h
  · exact kFacts_ok hO hK hΓ F h
  · exact neFacts_ok hO hK hΓ (kFacts_ok hO hK hΓ) F h

theorem signFacts_ok (hO : EvalOk O P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) (hΓ : IntCtx Γ vs) (a : Atom) (ha : IntVal O P (.Env tys vs) a.2) :
    ∀ F ∈ signFacts Γ K a, FactOk O P (.Env tys vs) F := by
  obtain ⟨n, m, he⟩ := ha
  intro F hF
  unfold signFacts at hF
  split at hF
  · next e =>
    obtain ⟨a1, a2⟩ := linOf_ok hO _ he
    have hA : AtomsOk O P (.Env tys vs) (LinF.atom (true, e)) := atomsOk_atom ⟨_, m, he⟩
    have hv : linV O P (.Env tys vs) (LinF.atom (true, e)) = |(n : ℚ)| := by rw [linV_atom, atomV_abs, ival_eq hO he]
    have hk := cFacts_ok hO hK hΓ
    simp only [List.mem_append] at hF
    rcases hF with hF | hF <;> split at hF <;> simp only [List.mem_singleton, List.not_mem_nil] at hF <;> subst hF
    · next h =>
      simp only [Option.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨b, hb, h0⟩ := h
      have := lbound_ok hO hK hk 1 (atomsOk_norm a1) hb
      rw [linV_norm, a2] at this
      have h0 : (0 : ℚ) ≤ n := le_trans h0 this
      refine ⟨atomsOk_sub a1 hA, ?_⟩
      rw [linV_sub, a2, hv, abs_of_nonneg h0]; simp
    · next h =>
      simp only [Option.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨b, hb, h0⟩ := h
      have := lbound_ok hO hK hk 1 (atomsOk_norm (atomsOk_scale _ a1)) hb
      rw [linV_norm, linV_scale, a2] at this
      have h0 : (0 : ℚ) ≤ -n := by linarith
      refine ⟨atomsOk_sub (atomsOk_scale _ a1) hA, ?_⟩
      rw [linV_sub, linV_scale, a2, hv, abs_of_nonpos (by linarith)]; simp
  · simp at hF

/-- The facts of `allFacts` hold. -/
theorem allFacts_ok (hO : EvalOk O P) {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) (hΓ : IntCtx Γ vs) {Ts : List LinF} (hT : ∀ L ∈ Ts, AtomsOk O P (.Env tys vs) L) :
    ∀ F ∈ allFacts Γ K Ts, FactOk O P (.Env tys vs) F := by
  intro F hF
  have h1 := atomsFacts_ok hO hT
  simp only [allFacts, List.mem_append] at hF
  rcases hF with ((hF | hF) | hF) | hF
  · exact cFacts_ok hO hK hΓ F hF
  · exact h1 F hF
  · exact atomsFacts_ok hO (fun L hL => (h1 L hL).1) F hF
  · obtain ⟨a, ha, hF⟩ := List.mem_flatMap.mp hF
    obtain ⟨L, hL, t, ht, rfl⟩ := mem_atomsOf ha
    exact signFacts_ok hO hK hΓ _ (hT L hL t ht) F hF

theorem termsV_int {env : Env} : ∀ (ts : List (ℚ × Atom)), (ts.all fun t => t.1.den == 1) = true →
    ∃ z : ℤ, termsV O P env ts = z
  | [], _ => ⟨0, by simp [termsV]⟩
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨z, hz⟩ := termsV_int ts h.2
    have hc : ((t.1.num : ℤ) : ℚ) = t.1 := Rat.intCast_num_of_den_eq_one h.1
    obtain ⟨w, hw⟩ : ∃ w : ℤ, atomV O P env t.2 = w := by
      unfold atomV
      split
      · exact ⟨|ival O P env t.2.2|, by rw [abs_cast]⟩
      · exact ⟨_, rfl⟩
    refine ⟨t.1.num * w + z, ?_⟩
    rw [termsV, hz, hw, Int.cast_add, Int.cast_mul, hc]

/-- A linear form of `nonneg` is at least zero. -/
theorem nonneg_ok (hO : EvalOk O P) {tys : List TypeBinding} {vs : List Binding} {K : Known}
    (hK : KnownV A O P tys K vs) {Fs : List LinF} (hF : ∀ F ∈ Fs, FactOk O P (.Env tys vs) F) {T : LinF}
    (hT : AtomsOk O P (.Env tys vs) T) (h : nonneg K Fs T = true) : 0 ≤ linV O P (.Env tys vs) T := by
  simp only [nonneg, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, b, hb, hlt⟩ := h
  have h1 := lbound_ok hO hK hF 2 (atomsOk_norm hT) hb
  rw [linV_norm] at h1
  simp only [LinF.integral, Bool.and_eq_true, beq_iff_eq] at hi
  obtain ⟨z, hz⟩ := termsV_int _ hi.2
  have hc : ((T.1.num : ℤ) : ℚ) = T.1 := Rat.intCast_num_of_den_eq_one hi.1
  have : linV O P (.Env tys vs) T = ((T.1.num + z : ℤ) : ℚ) := by
    rw [linV, hz, Int.cast_add, hc]
  rw [this] at h1 ⊢
  have : (-1 : ℚ) < ((T.1.num + z : ℤ) : ℚ) := lt_of_lt_of_le hlt h1
  have : (-1 : ℤ) < T.1.num + z := by exact_mod_cast this
  have : (0 : ℤ) ≤ T.1.num + z := by omega
  exact_mod_cast this
end

end Inox.Joined
