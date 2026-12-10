/- Copyright 2009-2026 EPFL, Lausanne -/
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

/-- The integers at which the check looks for a difference of two outcomes. -/
def points : List Int := (List.range 41).map fun k => (k : Int) - 20

/-- The check of an input whose only constraint is that two lambdas are equal or differ, where
functions are compared by their values: the bodies have outcomes, which are the same where the
constraint is that the lambdas differ, and differ at one of `points` where it is that they are
equal. -/
def lamExtCheck (R : InputRead) : Bool :=
  R.extEq && match R.query with
  | [q] => match extLams q with
    | some (neg, x1, b1, x2, b2) =>
      match outOf (inFun R.funs) [(x1, (1, 0))] b1, outOf (inFun R.funs) [(x2, (1, 0))] b2 with
      | some D1, some D2 => if neg then decide (D1 = D2) else points.any (differAt D1 D2)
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
      apply O R.program fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs)) [.IntV i] =
        .Ok (.IntV (evalPV i D.2))) ∧
    (∀ fuel v, apply O R.program fuel (.ClosureV [.Param x .IntegerType] b (.Env [] bs))
        [.IntV i] = .Ok v → evalLP i D.1 = true ∧ v = .IntV (evalPV i D.2)) := by
  have hρ := lookups_param (T := []) (vars := .Binding x (.IntV i) :: bs) (x := x) (i := i)
    (by simp [lookup_var])
  have ho := eval_out (i := i) (fs := R.funs) (x1 := R.ctors) (x2 := R.sorts) (x3 := R.interps)
    (x4 := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (x5 := .PartialFunctions) (O := O) hO b hρ h
  refine ⟨fun hd fuel hf => ?_, fun fuel v hv => ?_⟩
  · rw [apply_lam, if_neg (by omega)]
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

/-- The closures of two lambdas whose bodies have the same outcome are extensionally equal. -/
theorem det_ext_same (hO : O.Sound) {R : InputRead} (hext : R.extEq = true) {x1 x2 : Id}
    {b1 b2 : Expr} {D : Out} (h1 : outOf (inFun R.funs) [(x1, (1, 0))] b1 = some D)
    (h2 : outOf (inFun R.funs) [(x2, (1, 0))] b2 = some D) (bs : List Binding) :
    O.Det (.ext_equal R.program (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs))) true := by
  refine Oracle.Det.step fun qa hqa => ?_
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality
      .PartialFunctions := by simp [InputRead.program, hext]
  have hres : erase_all (O.resolve_all (env_types (.Env [] bs))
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
  have a1 := apply_out hO h1 bs i
  have a2 := apply_out hO h2 bs i
  by_cases hd : evalLP i D.1 = true
  · have e1 := a1.1 hd 2 (by omega)
    have e2 := a2.1 hd 2 (by omega)
    have hq := hqa _ _ (det_ext_int (P := R.program) hO (evalPV i D.2) (evalPV i D.2))
    simp only [decide_true] at hq
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true]
    refine .inr (.inr ⟨2, _, _, ⟨e1, e2⟩, hq⟩)
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
      decide_eq_false_iff_not]
    refine .inr (.inl fun fuel x => ⟨fun h => hd (a1.2 _ _ h).1, fun h => hd (a2.2 _ _ h).1⟩)

/-- The closures of two lambdas whose bodies have outcomes that differ at an integer are not
extensionally equal. -/
theorem det_ext_differ (hO : O.Sound) {R : InputRead} {x1 x2 : Id}
    {b1 b2 : Expr} {D1 D2 : Out} (h1 : outOf (inFun R.funs) [(x1, (1, 0))] b1 = some D1)
    (h2 : outOf (inFun R.funs) [(x2, (1, 0))] b2 = some D2) (bs : List Binding) {i : Int}
    (hi : differAt D1 D2 i = true) :
    O.Det (.ext_equal R.program (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs))) false := by
  refine Oracle.Det.step fun qa hqa => ?_
  have hres : erase_all (O.resolve_all (env_types (.Env [] bs))
      (param_types [.Param x1 .IntegerType])) = erase_all (param_types [.Param x1 .IntegerType]) := by
    simp only [env_types]; rw [Inox.Bridge.resolve_all_empty hO]
  have hht : O.Det (.have_types R.program (.Env [] []) [.IntV i]
      (erase_all (param_types [.Param x1 .IntegerType]))) true :=
    Oracle.Det.have_types_cons Oracle.Det.int Oracle.Det.have_types_nil
  have a1 := apply_out hO h1 bs i
  have a2 := apply_out hO h2 bs i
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
  simp only [differAt, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at hi
  have hP : (.Program R.funs R.ctors R.sorts R.interps .ExtensionalEquality .PartialFunctions :
      Program) = R.program := by simp [InputRead.program, hE]
  simp only [↓reduceIte]
  rw [hP]
  constructor
  · -- one of them gives a value
    by_cases hd1 : evalLP i D1.1 = true
    · exact ⟨2, _, fun h => absurd (a1.1 hd1 2 (by omega)) h⟩
    · have hd2 : evalLP i D2.1 = true := by
        rcases hi with hi | ⟨⟨h, -⟩, -⟩
        · revert hi hd1; cases evalLP i D1.1 <;> cases evalLP i D2.1 <;> simp
        · exact absurd h hd1
      exact ⟨2, _, fun _ => a2.1 hd2 2 (by omega)⟩
  · intro fuel x y ⟨hx, hy⟩
    obtain ⟨hx1, rfl⟩ := a1.2 _ _ hx
    obtain ⟨hy1, rfl⟩ := a2.2 _ _ hy
    have hne : evalPV i D1.2 ≠ evalPV i D2.2 := by
      rcases hi with hi | ⟨-, hi⟩
      · rw [hx1, hy1] at hi; exact absurd rfl hi
      · exact hi
    have := hqa _ _ (det_ext_int (P := R.program) hO (evalPV i D1.2) (evalPV i D2.2))
    simp [hne] at this
    simp [this]

/-- The input has no solution: where `lamExtCheck` holds, the oracle's answer to the extensional
equality of the two lambdas is determined and makes the constraint false. -/
theorem no_input_solution_lamExt (hO : O.Sound) {R : InputRead}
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
  rename_i D1 D2 hD1 hD2
  obtain ⟨_, _, bs, _, hs⟩ := hsol
  obtain ⟨n, hn⟩ := hs q (by rw [hq]; exact List.mem_singleton_self _)
  -- the truth of the extensional equality of the lambdas is the oracle's determined answer
  have hext' : ∀ β, O.Det (.ext_equal R.program
      (.ClosureV [.Param x1 .IntegerType] b1 (.Env [] bs))
      (.ClosureV [.Param x2 .IntegerType] b2 (.Env [] bs))) β →
      ∀ m b, ftruth noGraph O R.program m (.Env [] bs)
        (.ExtEquals (.Lambda [.Param x1 .IntegerType] b1) (.Lambda [.Param x2 .IntegerType] b2)) =
          .Ok b → b = β := by
    intro β hβ m b hm
    rw [ftruthA] at hm
    simp only [fevalA] at hm
    split at hm
    · cases hm
      exact hO.det hβ
    · cases hm
  rcases extLams_spec he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ite_true, decide_eq_true_eq] at h
    subst h
    have hd := det_ext_same hO hext hD1 hD2 bs
    rw [ftruthA] at hn
    split at hn
    · rename_i b hb
      have := hext' true hd n b hb
      subst this
      cases hn
    · cases hn
    · cases hn
  · simp only [Bool.false_eq_true, ite_false, List.any_eq_true] at h
    obtain ⟨i, -, hi⟩ := h
    have hd := det_ext_differ hO hD1 hD2 bs hi
    cases hext' false hd n true hn

end

end Inox.LamInput
