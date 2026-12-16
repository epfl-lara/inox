/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.LamInput

/-!
# Inputs that compare two lambdas extensionally

Where functions are compared by their values, an input that two lambdas of one integer
parameter are equal, or that they differ, is read as the proposition `ExtEquals` of the two
lambdas, or its negation (`Inox.PropRead`). Where the bodies of both lambdas have outcomes
(`outOf`), the oracle's answer to `ext_equal` of their closures is determined: it is `true` where
the outcomes are the same, as the closures then fail at the same arguments and give the same
values at the others, and `false` where they differ at some integer that the check tries. Either
way, the constraint is false, and the input has no solution (`no_input_solution_lamExt`).
-/

namespace Inox.LamInput
open Inox.Semantics Inox.Bridge Inox.Joined Logos

/-- Whether the constraint `e` is that two lambdas of one integer parameter differ (`true`) or
are equal (`false`), with their parameters and bodies. -/
def extLams : Expr → Option (Bool × Id × Expr × Id × Expr)
  | .PropNot (.ExtEquals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2)) => some (true, x1, b1, x2, b2)
  | .ExtEquals (.Lambda [.Param x1 .IntegerType] b1) (.Lambda [.Param x2 .IntegerType] b2) =>
    some (false, x1, b1, x2, b2)
  | _ => none

theorem extLams_spec {e : Expr} {neg : Bool} {x1 x2 : Id} {b1 b2 : Expr}
    (h : extLams e = some (neg, x1, b1, x2, b2)) :
    (neg = true ∧ e = .PropNot (.ExtEquals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2))) ∨
    (neg = false ∧ e = .ExtEquals (.Lambda [.Param x1 .IntegerType] b1)
      (.Lambda [.Param x2 .IntegerType] b2)) := by
  unfold extLams at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl⟩
  · cases h

/-- The outcomes `D1` and `D2` differ at `i`: one gives a value and the other fails, or both
give values that differ. -/
def differAt (D1 D2 : Out) (i : Int) : Bool :=
  evalLP i D1.1 != evalLP i D2.1 ||
    (evalLP i D1.1 && evalLP i D2.1 && evalPV i D1.2 != evalPV i D2.2)

/-! ## Outcomes that agree at every integer

The comparisons of an outcome are of linear functions of the parameter: past a bound, each
holds or fails at every integer, as given by the coefficients (`infLP`), and a piecewise linear
function is one of its linear functions (`infPV`). Two outcomes that agree at the integers up to
that bound, and whose comparisons and linear functions are the same at both ends past it,
agree at every integer (`agree_spec`). -/

/-- A bound past which the comparison `p` is the same at every integer. -/
def bndLP : LP → Int
  | .lit _ => 0
  | .eq L L' | .lt L L' | .le L L' => |L.2 - L'.2|
  | .not p => bndLP p
  | .ite c a b => max (bndLP c) (max (bndLP a) (bndLP b))

/-- A bound past which the piecewise linear function `V` is one of its linear functions. -/
def bndPV : PV → Int
  | .lin _ => 0
  | .ite c a b => max (bndLP c) (max (bndPV a) (bndPV b))

/-- The value of the comparison `p` past its bound. -/
def infLP : LP → Bool
  | .lit b => b
  | .eq L L' => decide (L = L')
  | .lt L L' => decide (L.1 < L'.1 ∨ (L.1 = L'.1 ∧ L.2 < L'.2))
  | .le L L' => decide (L.1 < L'.1 ∨ (L.1 = L'.1 ∧ L.2 ≤ L'.2))
  | .not p => !infLP p
  | .ite c a b => if infLP c then infLP a else infLP b

/-- The linear function that `V` is past its bound. -/
def infPV : PV → Int × Int
  | .lin L => L
  | .ite c a b => if infLP c then infPV a else infPV b

theorem one_le_mul {d i : Int} (hd : 1 ≤ d) (hi : 0 ≤ i) : i ≤ d * i := by
  have := Int.mul_le_mul_of_nonneg_right hd hi
  simpa using this

theorem evalLP_inf : ∀ (p : LP) {i : Int}, bndLP p < i → evalLP i p = infLP p
  | .lit _, _, _ => rfl
  | .eq (a, b) (a', b'), i, h => by
    simp only [bndLP] at h
    simp only [evalLP, infLP, at_, Prod.mk.injEq]
    refine decide_eq_decide.mpr ?_
    have h0 : 0 ≤ |b - b'| := abs_nonneg _
    have hb := le_abs_self (b - b')
    have hb' := neg_abs_le (b - b')
    rcases lt_trichotomy a a' with ha | rfl | ha
    · have := one_le_mul (d := a' - a) (i := i) (by omega) (by omega)
      constructor
      · intro he; exfalso; nlinarith
      · intro ⟨he, _⟩; omega
    · constructor
      · intro he; exact ⟨rfl, by omega⟩
      · intro ⟨_, he⟩; omega
    · have := one_le_mul (d := a - a') (i := i) (by omega) (by omega)
      constructor
      · intro he; exfalso; nlinarith
      · intro ⟨he, _⟩; omega
  | .lt (a, b) (a', b'), i, h => by
    simp only [bndLP] at h
    simp only [evalLP, infLP, at_]
    refine decide_eq_decide.mpr ?_
    have h0 : 0 ≤ |b - b'| := abs_nonneg _
    have hb := le_abs_self (b - b')
    have hb' := neg_abs_le (b - b')
    rcases lt_trichotomy a a' with ha | rfl | ha
    · have := one_le_mul (d := a' - a) (i := i) (by omega) (by omega)
      constructor
      · intro _; exact .inl ha
      · intro _; nlinarith
    · constructor
      · intro he; exact .inr ⟨rfl, by omega⟩
      · rintro (he | ⟨_, he⟩) <;> omega
    · have := one_le_mul (d := a - a') (i := i) (by omega) (by omega)
      constructor
      · intro he; exfalso; nlinarith
      · rintro (he | ⟨he, _⟩) <;> omega
  | .le (a, b) (a', b'), i, h => by
    simp only [bndLP] at h
    simp only [evalLP, infLP, at_]
    refine decide_eq_decide.mpr ?_
    have h0 : 0 ≤ |b - b'| := abs_nonneg _
    have hb := le_abs_self (b - b')
    have hb' := neg_abs_le (b - b')
    rcases lt_trichotomy a a' with ha | rfl | ha
    · have := one_le_mul (d := a' - a) (i := i) (by omega) (by omega)
      constructor
      · intro _; exact .inl ha
      · intro _; nlinarith
    · constructor
      · intro he; exact .inr ⟨rfl, by omega⟩
      · rintro (he | ⟨_, he⟩) <;> omega
    · have := one_le_mul (d := a - a') (i := i) (by omega) (by omega)
      constructor
      · intro he; exfalso; nlinarith
      · rintro (he | ⟨he, _⟩) <;> omega
  | .not p, i, h => by
    simp only [bndLP] at h
    simp only [evalLP, infLP, evalLP_inf p h]
  | .ite c a b, i, h => by
    simp only [bndLP, max_lt_iff] at h
    simp only [evalLP, infLP, evalLP_inf c h.1, evalLP_inf a h.2.1, evalLP_inf b h.2.2]

theorem evalPV_inf : ∀ (V : PV) {i : Int}, bndPV V < i → evalPV i V = at_ (infPV V) i
  | .lin _, _, _ => rfl
  | .ite c a b, i, h => by
    simp only [bndPV, max_lt_iff] at h
    simp only [evalPV, infPV, evalLP_inf c h.1]
    split
    · exact evalPV_inf a h.2.1
    · exact evalPV_inf b h.2.2

/-- The comparison `p` with the parameter negated. -/
def negLP : LP → LP
  | .lit b => .lit b
  | .eq L L' => .eq (-L.1, L.2) (-L'.1, L'.2)
  | .lt L L' => .lt (-L.1, L.2) (-L'.1, L'.2)
  | .le L L' => .le (-L.1, L.2) (-L'.1, L'.2)
  | .not p => .not (negLP p)
  | .ite c a b => .ite (negLP c) (negLP a) (negLP b)

/-- The piecewise linear function `V` with the parameter negated. -/
def negPV : PV → PV
  | .lin L => .lin (-L.1, L.2)
  | .ite c a b => .ite (negLP c) (negPV a) (negPV b)

theorem at_neg (L : Int × Int) (i : Int) : at_ L (-i) = at_ (-L.1, L.2) i := by
  simp only [at_]; ring

theorem evalLP_neg : ∀ (p : LP) (i : Int), evalLP (-i) p = evalLP i (negLP p)
  | .lit _, _ => rfl
  | .eq _ _, i => by simp only [evalLP, negLP, at_neg]
  | .lt _ _, i => by simp only [evalLP, negLP, at_neg]
  | .le _ _, i => by simp only [evalLP, negLP, at_neg]
  | .not p, i => by simp only [evalLP, negLP, evalLP_neg p i]
  | .ite c a b, i => by simp only [evalLP, negLP, evalLP_neg c i, evalLP_neg a i, evalLP_neg b i]

theorem evalPV_neg : ∀ (V : PV) (i : Int), evalPV (-i) V = evalPV i (negPV V)
  | .lin _, i => by simp only [evalPV, negPV, at_neg]
  | .ite c a b, i => by
    simp only [evalPV, negPV, evalLP_neg c i, evalPV_neg a i, evalPV_neg b i]

theorem bndLP_neg : ∀ (p : LP), bndLP (negLP p) = bndLP p
  | .lit _ => rfl
  | .eq _ _ | .lt _ _ | .le _ _ => rfl
  | .not p => by simp only [negLP, bndLP, bndLP_neg p]
  | .ite c a b => by simp only [negLP, bndLP, bndLP_neg c, bndLP_neg a, bndLP_neg b]

theorem bndPV_neg : ∀ (V : PV), bndPV (negPV V) = bndPV V
  | .lin _ => rfl
  | .ite c a b => by simp only [negPV, bndPV, bndLP_neg c, bndPV_neg a, bndPV_neg b]

/-- The outcomes `D1` and `D2` agree at `i`: both fail, or both give the same value. -/
def agreeAt (D1 D2 : Out) (i : Int) : Bool :=
  evalLP i D1.1 == evalLP i D2.1 && (!evalLP i D1.1 || evalPV i D1.2 == evalPV i D2.2)

/-- The outcomes `D1` and `D2` agree past their bounds. -/
def agreeInf (D1 D2 : Out) : Bool :=
  infLP D1.1 == infLP D2.1 && (!infLP D1.1 || infPV D1.2 == infPV D2.2)

/-- The outcome `D` with the parameter negated. -/
def negOut (D : Out) : Out := (negLP D.1, negPV D.2)

/-- A bound past which the outcomes `D1` and `D2` are the same at every integer. -/
def bndOut (D1 D2 : Out) : Int :=
  max (max (bndLP D1.1) (bndPV D1.2)) (max (bndLP D2.1) (bndPV D2.2))

/-- The outcomes `D1` and `D2` agree at every integer: at those up to their bound, which is small
enough for them to be tried, and past it at both ends. -/
def agree (D1 D2 : Out) : Bool :=
  decide (bndOut D1 D2 ≤ 1000) &&
    ((List.range (2 * (bndOut D1 D2).toNat + 1)).all fun k => agreeAt D1 D2 ((k : Int) - bndOut D1 D2)) &&
    agreeInf D1 D2 && agreeInf (negOut D1) (negOut D2)

theorem agreeAt_inf {D1 D2 : Out} (h : agreeInf D1 D2 = true) {i : Int} (hi : bndOut D1 D2 < i) :
    agreeAt D1 D2 i = true := by
  simp only [bndOut, max_lt_iff] at hi
  simp only [agreeAt, agreeInf, evalLP_inf _ hi.1.1, evalLP_inf _ hi.2.1, evalPV_inf _ hi.1.2,
    evalPV_inf _ hi.2.2] at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact .inl h2
  · exact .inr (by rw [h2])

theorem agreeAt_neg (D1 D2 : Out) (i : Int) :
    agreeAt D1 D2 (-i) = agreeAt (negOut D1) (negOut D2) i := by
  simp only [agreeAt, negOut, evalLP_neg, evalPV_neg]

theorem bndOut_neg (D1 D2 : Out) : bndOut (negOut D1) (negOut D2) = bndOut D1 D2 := by
  simp only [bndOut, negOut, bndLP_neg, bndPV_neg]

theorem bndLP_nonneg : ∀ (p : LP), 0 ≤ bndLP p
  | .lit _ => le_rfl
  | .eq _ _ | .lt _ _ | .le _ _ => abs_nonneg _
  | .not p => bndLP_nonneg p
  | .ite c _ _ => le_max_of_le_left (bndLP_nonneg c)

theorem agree_spec {D1 D2 : Out} (h : agree D1 D2 = true) (i : Int) : agreeAt D1 D2 i = true := by
  simp only [agree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hN, hr⟩, hp⟩, hn⟩ := h
  have hN0 : 0 ≤ bndOut D1 D2 := le_max_of_le_left (le_max_of_le_left (bndLP_nonneg _))
  by_cases h1 : bndOut D1 D2 < i
  · exact agreeAt_inf hp h1
  by_cases h2 : i < -bndOut D1 D2
  · have := agreeAt_inf hn (i := -i) (by rw [bndOut_neg]; omega)
    rw [← agreeAt_neg, neg_neg] at this
    exact this
  · have := hr (i + bndOut D1 D2).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this

/-- The integers at which the check looks for a difference of two outcomes. -/
def points : List Int := (List.range 41).map fun k => (k : Int) - 20

/-- The piecewise linear function `1` where `p` holds and `0` elsewhere, which stands for the
truth of `p` in an outcome. -/
def boolPV (p : LP) : PV := .ite p (.lin (0, 1)) (.lin (0, 0))

/-- The outcome of the body `b` of a lambda of the integer parameter `x`, and whether it is a
truth: of an integer body, where `outOf` reads one, or the comparison of a body that is one,
which gives a value at every integer. -/
def bodyOut (funs : Id → Option Fn) (x : Id) (b : Expr) : Option (Bool × Out) :=
  match outOf funs [(x, (1, 0))] b with
  | some D => some (false, D)
  | none => (linP [(x, (1, 0))] b).map fun p => (true, (.lit true, boolPV p))

/-- The check of an input whose only constraint is that two lambdas are equal or differ, where
functions are compared by their values: the bodies have outcomes of the same kind, which agree
at every integer where the constraint is that the lambdas differ, and differ at one of `points`
where it is that they are equal. -/
def lamExtCheck (R : InputRead) : Bool :=
  R.extEq && match R.query with
  | [q] => match extLams q with
    | some (neg, x1, b1, x2, b2) =>
      match bodyOut (inFun R.funs) x1 b1, bodyOut (inFun R.funs) x2 b2 with
      | some (k1, D1), some (k2, D2) =>
        k1 == k2 && if neg then decide (D1 = D2) || agree D1 D2 else points.any (differAt D1 D2)
      | _, _ => false
    | none => false
  | _ => false

section
variable {O : Oracle}

/-- The applications of the closure of a lambda whose body has the outcome `D`, at an integer:
they give the value of the outcome where it gives one, and nothing elsewhere. -/
theorem apply_out (hO : O.Sound) {R : InputRead} {x : Id} {b : Expr} {D : Out}
    (h : outOf (inFun R.funs) [(x, (1, 0))] b = some D) (bs : List Binding) (i : Int) :
    (evalLP i D.1 = true → ∀ fuel, ¬ fuel ≤ 1 →
      apply O R.program true fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs)) [.IntV i] =
        .Ok (.IntV (evalPV i D.2))) ∧
    (∀ fuel v, apply O R.program true fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs))
        [.IntV i] = .Ok v → evalLP i D.1 = true ∧ v = .IntV (evalPV i D.2)) := by
  have hρ := lookups_param (T := []) (vars := .Binding x (.IntV i) :: bs) (x := x) (i := i)
    (by simp [lookup_var])
  have ho := eval_out (i := i) (fs := R.funs) (x1 := R.ctors) (x2 := R.sorts) (x3 := R.interps)
    (x4 := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (x5 := if R.total then .TotalFunctions else .PartialFunctions) (O := O) hO b hρ h
  refine ⟨fun hd fuel hf => ?_, fun fuel v hv => ?_⟩
  · rw [apply_lam, ite_eq_right (by omega)]
    exact ho.1 hd (fuel - 1) (by omega)
  · rw [apply_lam] at hv
    split at hv
    · cases hv
    · exact ho.2 _ v hv

/-- Integers are extensionally equal exactly where they are equal. -/
theorem det_ext_int (hO : O.Sound) {P : Program} (v w : Int) :
    O.Det (.ext_equal P (.IntV v) (.IntV w)) (decide (v = w)) :=
  Oracle.Det.leaf fun _ _ => by
    simp only [Oracle.rhsWith]
    by_cases h : v = w
    · subst h; simp only [decide_true, decide_eq_true_eq]; exact ⟨1, by rw [hO.value_eq]; simp⟩
    · simp only [h, decide_false, decide_eq_false_iff_not, not_exists]
      intro x; rw [hO.value_eq]; simp [h]

theorem ints_of_have_types (hO : O.Sound) {P : Program} {env : Env} {x : Id} {vs : List Value}
    (h : O.Det (.have_types P env vs (erase_all (param_types [.Param x .IntegerType]))) true) :
    ∃ i, vs = [.IntV i] :=
  eht_int hO (T := .IntegerType) rfl (hO.det h)

theorem have_types_det_int {P : Program} {env : Env} (x : Id) (vs : List Value) :
    ∃ β, O.Det (.have_types P env vs (erase_all (param_types [.Param x .IntegerType]))) β :=
  det_have_types_ib_any vs (by simp [param_types, erase_all, erase, intOrBool])

/-- The applications of the closure of the lambda of the parameter `x` and the body `b` at an
integer `i` give `mk a` where `g i` is `some a` and enough fuel is given, and nothing elsewhere. -/
def AppOut (O : Oracle) (P : Program) (x : Id) (b : Expr) (bs : List Binding) {α : Type}
    (mk : α → Value) (g : Int → Option α) : Prop :=
  ∀ i, (∀ a, g i = some a → ∀ fuel, ¬ fuel ≤ 1 →
      apply O P true fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs)) [.IntV i] = .Ok (mk a)) ∧
    (∀ fuel v, apply O P true fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs)) [.IntV i] =
      .Ok v → ∃ a, g i = some a ∧ v = mk a)

/-- The value of the outcome `D` at `i`, where it gives one. -/
def gOut (D : Out) (i : Int) : Option Int := if evalLP i D.1 then some (evalPV i D.2) else none

theorem appOut_int (hO : O.Sound) {R : InputRead} {x : Id} {b : Expr} {D : Out}
    (h : outOf (inFun R.funs) [(x, (1, 0))] b = some D) (bs : List Binding) :
    AppOut O R.program x b bs .IntV (gOut D) := by
  intro i
  have a := apply_out hO h bs i
  refine ⟨fun v hv fuel hf => ?_, fun fuel v hv => ?_⟩
  · unfold gOut at hv
    split at hv
    · cases hv; exact a.1 (by assumption) fuel hf
    · cases hv
  · obtain ⟨hd, rfl⟩ := a.2 fuel v hv
    exact ⟨_, by simp [gOut, hd], rfl⟩

theorem appOut_bool (hO : O.Sound) {R : InputRead} {x : Id} {b : Expr} {p : LP}
    (h : linP [(x, (1, 0))] b = some p) (bs : List Binding) :
    AppOut O R.program x b bs .BoolV (fun i => some (evalLP i p)) := by
  intro i
  have hρ := lookups_param (T := []) (vars := .Binding x (.IntV i) :: bs) (x := x) (i := i)
    (by simp [lookup_var])
  have he := fun fuel => eval_linP hO (P := R.program) (fuel := fuel) hρ b p h
  refine ⟨fun v hv fuel hf => ?_, fun fuel v hv => ?_⟩
  · cases hv
    rw [apply_lam, ite_eq_right (by omega)]
    exact he _
  · rw [apply_lam] at hv
    split at hv
    · cases hv
    · rw [he] at hv; cases hv; exact ⟨_, rfl, rfl⟩

/-- Booleans are extensionally equal exactly where they are equal. -/
theorem det_ext_bool (hO : O.Sound) {P : Program} (v w : Bool) :
    O.Det (.ext_equal P (.BoolV v) (.BoolV w)) (decide (v = w)) :=
  Oracle.Det.leaf fun _ _ => by
    simp only [Oracle.rhsWith]
    by_cases h : v = w
    · subst h; simp only [decide_true, decide_eq_true_eq]; exact ⟨1, by rw [hO.value_eq]; simp⟩
    · simp only [h, decide_false, decide_eq_false_iff_not, not_exists]
      intro x; rw [hO.value_eq]; cases v <;> cases w <;> simp_all

/-- The closures of two lambdas whose applications give the same values at every integer are
extensionally equal. -/
theorem det_ext_same (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead} (hext : R.extEq = true) {x1 x2 : Id}
    {b1 b2 : Expr} {α : Type} [DecidableEq α] (mk : α → Value)
    (hmk : ∀ a b : α, O.Det (.ext_equal R.program (mk a) (mk b)) (decide (a = b)))
    {g1 g2 : Int → Option α} (bs1 bs2 : List Binding)
    (h1 : AppOut O R.program x1 b1 bs1 mk g1) (h2 : AppOut O R.program x2 b2 bs2 mk g2)
    (hg : ∀ i, g1 i = g2 i) :
    O.ext_equal R.program (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs1))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs2)) = true := by
  change O.answer (.ext_equal _ _ _) = true
  rw [hEC]
  have hqa : O.Consistent O.answer := hO.consistent
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality
      (if R.total then .TotalFunctions else .PartialFunctions) := by simp [InputRead.program, hext]
  have hres : erase_all (O.resolve_all (env_types (.Env [] bs1))
      (param_types [.Param x1 .IntegerType])) = erase_all (param_types [.Param x1 .IntegerType]) := by
    simp only [env_types]; rw [Inox.Bridge.resolve_all_empty hO]
  rw [hP]
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  rw [← hP, hres]
  intro vs
  obtain ⟨β, hβ⟩ := have_types_det_int (O := O) (P := R.program) (env := .Env [] []) x1 vs
  cases β
  · simp [hqa _ _ hβ]
  obtain ⟨i, rfl⟩ := ints_of_have_types hO hβ
  cases hd : g1 i with
  | some a =>
    have e1 := (h1 i).1 a hd 2 (by omega)
    have e2 := (h2 i).1 a (by rw [← hg]; exact hd) 2 (by omega)
    have hq := hqa _ _ (hmk a a)
    simp only [decide_true] at hq
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true]
    refine .inr (.inr ⟨2, _, _, ⟨by rw [apply_with_answer']; exact e1,
      by rw [apply_with_answer']; exact e2⟩, hq⟩)
  | none =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
      decide_eq_false_iff_not]
    refine .inr (.inl fun fuel x => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨a, ha, -⟩ := (h1 i).2 _ _ (by rwa [apply_with_answer'] at h)
      rw [hd] at ha; cases ha
    · obtain ⟨a, ha, -⟩ := (h2 i).2 _ _ (by rwa [apply_with_answer'] at h)
      rw [← hg, hd] at ha; cases ha

/-- The closures of two lambdas whose applications differ at an integer are not extensionally
equal. -/
theorem det_ext_differ (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead} {x1 x2 : Id}
    {b1 b2 : Expr} {α : Type} [DecidableEq α] (mk : α → Value)
    (hmk : ∀ a b : α, O.Det (.ext_equal R.program (mk a) (mk b)) (decide (a = b)))
    {g1 g2 : Int → Option α} (bs1 bs2 : List Binding) (h1 : AppOut O R.program x1 b1 bs1 mk g1)
    (h2 : AppOut O R.program x2 b2 bs2 mk g2) {i : Int} (hi : g1 i ≠ g2 i) :
    O.ext_equal R.program (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs1))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs2)) = false := by
  change O.answer (.ext_equal _ _ _) = false
  rw [hEC]
  have hqa : O.Consistent O.answer := hO.consistent
  have hres : erase_all (O.resolve_all (env_types (.Env [] bs1))
      (param_types [.Param x1 .IntegerType])) = erase_all (param_types [.Param x1 .IntegerType]) := by
    simp only [env_types]; rw [Inox.Bridge.resolve_all_empty hO]
  have hht : O.Det (.have_types R.program (.Env [] []) [.IntV i]
      (erase_all (param_types [.Param x1 .IntegerType]))) true :=
    Oracle.Det.have_types_cons Oracle.Det.int Oracle.Det.have_types_nil
  unfold InputRead.program
  cases hE : R.extEq
  · rfl
  simp only [Oracle.rhsWith, ite_true, decide_eq_false_iff_not, not_forall]
  rw [hres]
  refine ⟨[.IntV i], ?_⟩
  have hq := hqa _ _ hht
  unfold InputRead.program at hq
  rw [hE] at hq
  simp only [ite_true] at hq
  simp only [hq, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, not_or,
    not_forall, not_exists, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_and, Classical.not_not]
  have hP : (.Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality
      (if R.total then .TotalFunctions else .PartialFunctions) : Program) = R.program := by simp [InputRead.program, hE]
  simp only [↓reduceIte]
  rw [hP]
  simp only [apply_with_answer']
  constructor
  · -- one of them gives a value
    cases hd1 : g1 i with
    | some a => exact ⟨2, _, fun h => absurd ((h1 i).1 a hd1 2 (by omega)) h⟩
    | none =>
      cases hd2 : g2 i with
      | none => rw [hd1, hd2] at hi; exact absurd rfl hi
      | some b => exact ⟨2, _, fun _ => (h2 i).1 b hd2 2 (by omega)⟩
  · intro fuel x y ⟨hx, hy⟩
    obtain ⟨a, ha, rfl⟩ := (h1 i).2 _ _ hx
    obtain ⟨b, hb, rfl⟩ := (h2 i).2 _ _ hy
    have hne : a ≠ b := fun e => hi (by rw [ha, hb, e])
    have := hqa _ _ (hmk a b)
    simp [hne] at this
    simp [this]

theorem bodyOut_spec {funs : Id → Option Fn} {x : Id} {b : Expr} {k : Bool} {D : Out}
    (h : bodyOut funs x b = some (k, D)) :
    (k = false ∧ outOf funs [(x, (1, 0))] b = some D) ∨
    (k = true ∧ ∃ p, linP [(x, (1, 0))] b = some p ∧ D = (.lit true, boolPV p)) := by
  unfold bodyOut at h
  split at h
  · cases h; exact .inl ⟨rfl, by assumption⟩
  · obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact .inr ⟨rfl, p, hp, rfl⟩

theorem gOut_agree {D1 D2 : Out} {i : Int} (h : agreeAt D1 D2 i = true) : gOut D1 i = gOut D2 i := by
  simp only [agreeAt, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  unfold gOut
  rw [← h1]
  cases hd : evalLP i D1.1
  · rfl
  · rcases h2 with h2 | h2
    · rw [hd] at h2; cases h2
    · simp [h2]

theorem gOut_differ {D1 D2 : Out} {i : Int} (h : differAt D1 D2 i = true) :
    gOut D1 i ≠ gOut D2 i := by
  simp only [differAt, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at h
  unfold gOut
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · cases hd1 : evalLP i D1.1 <;> cases hd2 : evalLP i D2.1 <;> simp_all
  · simp [h1, h2, h3]

theorem bool_of_agree {p1 p2 : LP} {i : Int}
    (h : agreeAt (.lit true, boolPV p1) (.lit true, boolPV p2) i = true) :
    evalLP i p1 = evalLP i p2 := by
  have := gOut_agree h
  simp only [gOut, evalLP, ite_true, boolPV, evalPV, at_, Option.some.injEq] at this
  cases h1 : evalLP i p1 <;> cases h2 : evalLP i p2 <;> simp_all

theorem bool_of_differ {p1 p2 : LP} {i : Int}
    (h : differAt (.lit true, boolPV p1) (.lit true, boolPV p2) i = true) :
    evalLP i p1 ≠ evalLP i p2 := by
  have := gOut_differ h
  simp only [gOut, evalLP, ite_true, boolPV, evalPV, at_, ne_eq, Option.some.injEq] at this
  intro he; rw [he] at this; exact this rfl

/-- The input has no solution: where `lamExtCheck` holds, the oracle's answer to the extensional
equality of the two lambdas is determined and makes the constraint false. -/
theorem no_input_solution_lamExt (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (h : lamExtCheck R = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  unfold lamExtCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hext, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i q hq
  split at h
  case h_2 => cases h
  rename_i neg x1 b1 x2 b2 he
  split at h
  case h_2 => cases h
  rename_i k1 D1 k2 D2 hD1 hD2
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨_, _, bs, _, hs⟩ := hsol
  obtain ⟨n, hn⟩ := hs q (by rw [hq]; exact List.mem_singleton_self _)
  -- the truth of the extensional equality of the lambdas is the oracle's determined answer
  have hext' : ∀ β, O.ext_equal R.program
      (.ClosureV [.Param x1 .IntegerType] b1 (capture (.Env [] bs) (.Lambda [.Param x1 .IntegerType] b1)))
      (.ClosureV [.Param x2 .IntegerType] b2 (capture (.Env [] bs) (.Lambda [.Param x2 .IntegerType] b2))) = β →
      ∀ m b, ftruth noGraph O R.program m (.Env [] bs)
        (.ExtEquals (.Lambda [.Param x1 .IntegerType] b1) (.Lambda [.Param x2 .IntegerType] b2)) =
          .Ok b → b = β := by
    intro β hβ m b hm
    rw [ftruthA] at hm
    simp only [fevalA] at hm
    split at hm
    · cases hm
      exact hβ
    · cases hm
  -- the extensional equality of the lambdas, in what each captures, is determined, as `true`
  -- where they agree and as `false` where they differ
  obtain ⟨bs1, hb1⟩ : ∃ bs1,
      sort_bindings (trim_vars (.Lambda [.Param x1 .IntegerType] b1) [] bs) = bs1 := ⟨_, rfl⟩
  obtain ⟨bs2, hb2⟩ : ∃ bs2,
      sort_bindings (trim_vars (.Lambda [.Param x2 .IntegerType] b2) [] bs) = bs2 := ⟨_, rfl⟩
  have hdet : (neg = true → O.ext_equal R.program
      (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs1))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs2)) = true) ∧
      (neg = false → O.ext_equal R.program
      (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs1))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs2)) = false) := by
    have hag : neg = true → ∀ i, agreeAt D1 D2 i = true := by
      rintro rfl i
      simp only [ite_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · simp [agreeAt]
      · exact agree_spec h i
    have hdf : neg = false → ∃ i, differAt D1 D2 i = true := by
      rintro rfl
      simp only [Bool.false_eq_true, ite_false, List.any_eq_true] at h
      obtain ⟨i, -, hi⟩ := h
      exact ⟨i, hi⟩
    rcases bodyOut_spec hD1 with ⟨rfl, h1⟩ | ⟨rfl, p1, h1, rfl⟩ <;>
      rcases bodyOut_spec hD2 with ⟨hk, h2⟩ | ⟨hk, p2, h2, rfl⟩ <;> cases hk
    · have a1 := appOut_int (O := O) hO h1 bs1
      have a2 := appOut_int (O := O) hO h2 bs2
      have hmk := fun a b => det_ext_int (P := R.program) hO a b
      refine ⟨fun hn => det_ext_same hO hEC hext .IntV hmk bs1 bs2 a1 a2 fun i => gOut_agree (hag hn i),
        fun hn => ?_⟩
      obtain ⟨i, hi⟩ := hdf hn
      exact det_ext_differ hO hEC .IntV hmk bs1 bs2 a1 a2 (gOut_differ hi)
    · have a1 := appOut_bool (O := O) (R := R) hO h1 bs1
      have a2 := appOut_bool (O := O) (R := R) hO h2 bs2
      have hmk := fun a b => det_ext_bool (P := R.program) hO a b
      refine ⟨fun hn => det_ext_same hO hEC hext .BoolV hmk bs1 bs2 a1 a2
        fun i => by rw [bool_of_agree (hag hn i)], fun hn => ?_⟩
      obtain ⟨i, hi⟩ := hdf hn
      exact det_ext_differ hO hEC .BoolV hmk bs1 bs2 a1 a2 (i := i)
        fun e => bool_of_differ hi (Option.some.inj e)
  subst hb1 hb2
  rcases extLams_spec he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hd := hdet.1 rfl
    rw [ftruthA] at hn
    split at hn
    · rename_i b hb
      have := hext' true hd n b hb
      subst this
      cases hn
    · cases hn
    · cases hn
  · cases hext' false (hdet.2 rfl) n true hn

/-! ## Inputs that apply a lambda, compared by its values -/

/-- `appInput` where functions are compared by their values: the constraint is the proposition
that `f` is extensionally the lambda, and the equality of the application. -/
def appInputX : List Expr → Option (Id × Id × Expr × Int × Int)
  | [.PropAnd [.ExtEquals (.Variable f) (.Lambda [.Param x .IntegerType] b),
      .Equals (.Application (.Variable f') [.IntegerLiteral k]) (.IntegerLiteral c)]] =>
    if f' = f then some (f, x, b, k, c) else none
  | _ => none

theorem appInputX_spec {qs : List Expr} {f x : Id} {b : Expr} {k c : Int}
    (h : appInputX qs = some (f, x, b, k, c)) :
    qs = [.PropAnd [.ExtEquals (.Variable f) (.Lambda [.Param x .IntegerType] b),
      .Equals (.Application (.Variable f) [.IntegerLiteral k]) (.IntegerLiteral c)]] := by
  unfold appInputX at h
  split at h
  · split at h
    · rename_i hf
      subst hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    · cases h
  · cases h

/-- `lamAppCheck` where functions are compared by their values. -/
def lamAppXCheck (R : InputRead) : Bool :=
  R.extEq && match appInputX R.query, R.vars with
  | some (f, x, b, k, c), [(f', T)] =>
    decide (f' = f) && isIntFn (R.tyOf f' T) &&
      match outOf (inFun R.funs) [(x, (1, 0))] b with
      | some D => decide (outV D k ≠ c)
      | none => false
  | _, _ => false

theorem ftruth_all_pair {A : Asm} {G : Graph} {P : Program} {m : Int} {env : Env} {a b : Expr}
    (h : ftruth_allA A G O P m env [a, b] = .Ok true) :
    ftruthA A G O P m env a = .Ok true ∧ ftruthA A G O P m env b = .Ok true := by
  rw [ftruth_allA] at h
  split at h
  · next β hβ =>
    split at h
    · next hb =>
      subst hb
      rw [ftruth_allA] at h
      split at h
      · next γ hγ =>
        split at h
        · next hc => subst hc; exact ⟨hβ, hγ⟩
        · cases h
      · cases h
      · cases h
    · cases h
  · cases h
  · cases h

/-- The input has no solution: where `lamAppXCheck` holds, the variable has the value `c` at `k`,
so the lambda, which it is extensionally equal to, has it too, while its outcome at `k` fails or
isn't `c`. -/
theorem no_input_solution_lamAppX (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (h : lamAppXCheck R = true) : ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  unfold lamAppXCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hext, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i f x b k c f' T hin hvars
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, hT⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i D hD
  simp only [decide_eq_true_eq] at h
  have hq := appInputX_spec hin
  have hT := isIntFn_spec hT
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality
      (if R.total then .TotalFunctions else .PartialFunctions) := by simp [InputRead.program, hext]
  have hE : Inox.Bridge.IsExt R.program := by rw [hP]; rfl
  obtain ⟨hty, _, bs, hbs, hs⟩ := hsol
  rw [hvars] at hty hbs
  obtain ⟨vf, rfl, hvf⟩ : ∃ vf, vs = [vf] ∧
      FunTyped O R (.FunctionType [.IntegerType] .IntegerType) vf := by
    match vs, hty with
    | [vf], .cons h1 .nil =>
      simp only [hT] at h1
      rcases h1 with ⟨_, _, h⟩ | ⟨h, _⟩
      · simp [isFnTy] at h
      · replace h := has_type_closed hO hTW (by rfl) h
        exact ⟨vf, rfl, funTyped_of_has_type hO hTW rfl h⟩
  obtain ⟨-, ⟨ps, bf, ef, rfl, hps⟩, -⟩ := hvf
  simp only [List.map, bind_all] at hbs
  cases hbs
  obtain ⟨n, hn⟩ := hs _ (by rw [hq]; exact List.mem_singleton_self _)
  rw [ftruthA] at hn
  obtain ⟨h1, h2⟩ := ftruth_all_pair hn
  -- the application has the value `c`
  replace h2 := Inox.Truth.feval_sound_guarded hO hTW (Inox.FMono.ftruth_bool h2
    (fun _ hv => by
      rw [fevalA] at hv
      repeat' (first | (cases hv; exact ⟨_, rfl⟩) | (cases hv) | split at hv)))
  simp only [eval, eval_list, env_vars, lookup_var, dite_true] at h2
  have hc : Inox.Bridge.Has O R.program (.ClosureV ps bf ef) [.IntV k] (.IntV c) := by
    split at h2
    · next r ha =>
      split at h2
      · next same hv =>
        simp only [Result.Ok.injEq, Value.BoolV.injEq] at h2
        subst h2
        have hrc : r = .IntV c := by rw [hO.value_eq] at hv; cases r <;> simp_all
        exact ⟨n, by rw [ha, hrc]⟩
      · cases h2
      · cases h2
    · cases h2
    · cases h2
  -- the oracle's extensional equality of the variable and the lambda is `true`
  rw [ftruthA] at h1
  simp only [fevalA, env_vars, lookup_var, dite_true] at h1
  split at h1
  case isFalse => cases h1
  rename_i hd
  simp only [Result.Ok.injEq] at h1
  have hw : Inox.Bridge.ExtEqn O R.program _ _ :=
    hd.elim (fun hd => Inox.Bridge.ExtEqn.of_wf hO hd.wf) (Inox.Bridge.ExtEqn.of_wfc hO hTW)
  have hht : O.have_types R.program noEnv [.IntV k]
      (erase_all (O.resolve_all (env_types ef) (param_types ps))) = true := by
    rw [hps]
    simp only [env_types]
    rw [Inox.Bridge.resolve_all_empty hO]
    exact hO.det (Oracle.Det.have_types_cons Oracle.Det.int Oracle.Det.have_types_nil)
  rcases (Inox.Bridge.ext_equal_closure hO hE hw).1 h1 [.IntV k] hht with ⟨hno, -⟩ |
    ⟨a, c', ha, hc', he⟩
  · exact hno _ hc
  have hac := Inox.Bridge.Has.unique hO ha hc
  subst hac
  have hcc : Value.IntV c = c' := (Inox.Bridge.value_eq_base' hO (a := .IntV c) trivial c').1
    ((Inox.Bridge.ext_equal_base hO (a := .IntV c) trivial c').1 he)
  subst hcc
  obtain ⟨m, hm⟩ := hc'
  obtain ⟨hl, hv⟩ := (apply_out hO hD _ k).2 m _ hm
  simp only [Value.IntV.injEq] at hv
  exact h (by simp [outV, hl, hv])

end

end Inox.LamInput
