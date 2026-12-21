/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.SetTypings.Nested
import Inox.SetRefs
import Inox.Justified
import Inox.Reached.Theorem
import Inox.Truth
import Inox.FEquivalent

/-!
# Nested refined-set assumptions for `Inox.Certify`

This module defines the computable extractors `setNestPredsOf` / `setNestQs` for arbitrary-depth
nested sets of refined integers (`Inox.SetTypings.setTyN k`), proves `setForallN_members` by
induction on the nesting depth `k` (supporting both `Expr.Implies` and `Expr.PropImplies`), derives
`setOkN_of_input` and `setOkN_of_input_same`, and composes `Inox.Joined.input_link_model_base_nest`
with `Inox.SetTypings.factsHold_of_setJustifiedN`, `Inox.SetTypings.nHold_of_qs`,
`Inox.Justified.factsHold_of_justified`, and `Inox.Bridge.no_solutionQ_of_reachedTrAt` to obtain
unconditional `no_input_solution_setsN_linked` and `no_input_solution_setsNNoCx_linked` (with no
`NestLinked` hypothesis), alongside the legacy `NestLinked`-parameterized `no_input_solution_setsN`
and `no_input_solution_setsNNoCx`.
-/

namespace Inox.Certify

open Inox Inox.Bridge Inox.Joined Inox.Semantics Inox.SetTypings Inox.Justified
open Inox.Simplified (OfTy)

set_option linter.unusedSectionVars false

/-! ## Extracting arbitrary-depth nested-set membership constraints -/

/-- Match a `k`-nested universally-quantified set-membership constraint on `x` whose innermost
body has `pShape e = true` and free variables among `{y}`. Accepts both `.Implies` and
`.PropImplies` at every level. -/
def nestPredOfExpr (x : Id) : Expr → Option (Nat × Id × Expr)
  | .Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y') (.Variable x')) e)
  | .Forall [.Param y .IntegerType] (.PropImplies (.ElementOfSet (.Variable y') (.Variable x')) e) =>
    if y' == y && x' == x && x != y && pShape e && (pVars e).all (· == y) then
      some (0, y, e)
    else
      none
  | .Forall [.Param s (.SetType T)] (.Implies (.ElementOfSet (.Variable s') (.Variable x')) rest)
  | .Forall [.Param s (.SetType T)] (.PropImplies (.ElementOfSet (.Variable s') (.Variable x')) rest) =>
    if s' == s && x' == x && x != s then
      match nestPredOfExpr s rest with
      | some (k, y, e) => if isSetN k (some (.SetType T)) then some (k + 1, y, e) else none
      | none => none
    else
      none
  | _ => none

theorem nestPredOfExpr_isForall {x : Id} {q : Expr} {k : Nat} {y : Id} {e : Expr}
    (h : nestPredOfExpr x q = some (k, y, e)) : ∃ p b, q = .Forall [p] b := by
  cases q with
  | Forall ps b =>
    cases ps with
    | nil => simp [nestPredOfExpr] at h
    | cons p ps' =>
      cases ps' with
      | nil => exact ⟨p, b, rfl⟩
      | cons => simp [nestPredOfExpr] at h
  | _ => simp [nestPredOfExpr] at h

/-- Extract the outermost constrained set variable `x` from a candidate nested membership constraint. -/
def outerSetVar : Expr → Option Id
  | .Forall [.Param _ _] (.Implies (.ElementOfSet _ (.Variable x)) _) => some x
  | .Forall [.Param _ _] (.PropImplies (.ElementOfSet _ (.Variable x)) _) => some x
  | _ => none

/-- Extract `(x, k, y, e)` for each query constraint of `R` that constrains an input variable `x`
of type `setTyN k` by a `k`-nested membership predicate `(y, e)`. -/
def setNestPredsOf (R : InputRead) : List (Id × Nat × Id × Expr) :=
  R.query.filterMap fun q =>
    match outerSetVar q with
    | some x =>
      match nestPredOfExpr x q with
      | some (k, y, e) =>
        if isSetN k (R.vars.lookup x) then some (x, k, y, e) else none
      | none => none
    | none => none

theorem setNestPredsOf_spec {R : InputRead} {x : Id} {k : Nat} {y : Id} {e : Expr}
    (h : (x, k, y, e) ∈ setNestPredsOf R) :
    ∃ q ∈ R.query, nestPredOfExpr x q = some (k, y, e) ∧ R.vars.lookup x = some (setTyN k) := by
  rw [setNestPredsOf, List.mem_filterMap] at h
  obtain ⟨q, hq, hres⟩ := h
  cases ho : outerSetVar q with
  | none => rw [ho] at hres; simp at hres
  | some x' =>
    rw [ho] at hres
    dsimp only at hres
    cases hn : nestPredOfExpr x' q with
    | none => rw [hn] at hres; simp at hres
    | some p =>
      rcases p with ⟨k', y', e'⟩
      rw [hn] at hres
      dsimp only at hres
      split at hres
      · next hk =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨q, hq, hn, isSetN_eq hk⟩
      · simp at hres

/-- Lift nested set predicates of `R` through the variable link `L` into lowered context `Γt`,
producing tuples `(q, k, y, e)` ready for `Inox.SetTypings.nestZsOf`. -/
def setNestQs (R : InputRead) (Γt : List (Id × Ty)) (L : Link) : List (Id × Nat × Id × Expr) :=
  (setNestPredsOf R).flatMap fun (x, k, y, e) =>
    L.ρ.filterMap fun (x', q) =>
      if x' == x && L.pre q == some x && isSetN k (Γt.lookup q) then
        some (q, k, y, e)
      else
        none

theorem setNestQs_interps (R : InputRead) (Γt : List (Id × Ty)) (L : Link)
    (is : List Interpretation) :
    setNestQs { R with interps := is } Γt L = setNestQs R Γt L :=
  rfl

theorem setNestQs_spec {R : InputRead} {Γt : List (Id × Ty)} {L : Link}
    {q : Id} {k : Nat} {y : Id} {e : Expr} (h : (q, k, y, e) ∈ setNestQs R Γt L) :
    ∃ x, (x, k, y, e) ∈ setNestPredsOf R ∧ (x, q) ∈ L.ρ ∧ L.pre q = some x ∧
      Γt.lookup q = some (setTyN k) := by
  rw [setNestQs, List.mem_flatMap] at h
  obtain ⟨⟨x, k', y', e'⟩, hx, hq⟩ := h
  rw [List.mem_filterMap] at hq
  obtain ⟨⟨x', q'⟩, hρ, hres⟩ := hq
  dsimp only at hres
  split at hres
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨rfl, hpre⟩, hk⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨x', hx, hρ, hpre, isSetN_eq hk⟩
  · cases hres

theorem setNestQs_Γ {R : InputRead} {Γt : List (Id × Ty)} {L : Link}
    {q : Id} {k : Nat} {y : Id} {e : Expr} (h : (q, k, y, e) ∈ setNestQs R Γt L) :
    Γt.lookup q = some (setTyN k) :=
  let ⟨_, _, _, _, hΓ⟩ := setNestQs_spec h
  hΓ

/-! ## Value equality and oracle typing on `setTyN k` -/

theorem ofTy_setTyN_zero {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : OfTy cs ss (setTyN 0) v) :
    ∃ A ws, v = .SetV A ws ∧ ∀ w ∈ ws, ∃ i, w = .IntV i := by
  cases h with
  | set hmem =>
    exact ⟨_, _, rfl, fun w hw => by cases hmem w hw; exact ⟨_, rfl⟩⟩

theorem ofTy_setTyN_succ {cs : List Constructor} {ss : List ADTSort} {k : Nat} {v : Value}
    (h : OfTy cs ss (setTyN (k + 1)) v) :
    ∃ A ws, v = .SetV A ws ∧ ∀ w ∈ ws, OfTy cs ss (setTyN k) w := by
  cases h with
  | set hmem => exact ⟨_, _, rfl, hmem⟩


theorem typedVarsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typedVarsX { R with interps := is } r L = typedVarsX R r L := rfl

open Classical in
theorem subset_ok_of_value_eq {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} :
    ∀ {xs ys : List Value}, (∀ y ∈ ys, ∀ x ∈ xs, ∃ b, O.value_eq P fuel y x = .Ok b) →
      ∃ b, O.subset P fuel xs ys = .Ok b
  | [], _, _ => by rw [hO.subset]; exact ⟨true, rfl⟩
  | x :: xs, ys, h => by
    obtain ⟨b2, hb2⟩ := subset_ok_of_value_eq hO (xs := xs) (ys := ys) (fun y hy x' hx' => h y hy x' (.tail _ hx'))
    rw [hO.subset]
    dsimp only
    rw [Inox.Lowered.contains_ok hO (fun y hy => h y hy x (.head _))]
    dsimp only
    split
    · exact ⟨b2, hb2⟩
    · exact ⟨false, rfl⟩

theorem value_eq_setTyN {O : Oracle} (hO : O.Sound) (cs : List Constructor) (ss : List ADTSort)
    (P : Program) (fuel : Int) :
    ∀ k {a b : Value}, OfTy cs ss (setTyN k) a → OfTy cs ss (setTyN k) b →
      ∃ r, O.value_eq P fuel a b = .Ok r
  | 0, a, b, ha, hb => by
    obtain ⟨A, xs, rfl, hxs⟩ := ofTy_setTyN_zero ha
    obtain ⟨B, ys, rfl, hys⟩ := ofTy_setTyN_zero hb
    have hxy : ∀ y ∈ ys, ∀ x ∈ xs, ∃ r, O.value_eq P fuel y x = .Ok r := fun y hy x hx => by
      obtain ⟨i, rfl⟩ := hxs x hx
      obtain ⟨j, rfl⟩ := hys y hy
      rw [hO.value_eq]
      exact ⟨_, rfl⟩
    have hyx : ∀ x ∈ xs, ∀ y ∈ ys, ∃ r, O.value_eq P fuel x y = .Ok r := fun x hx y hy => by
      obtain ⟨i, rfl⟩ := hxs x hx
      obtain ⟨j, rfl⟩ := hys y hy
      rw [hO.value_eq]
      exact ⟨_, rfl⟩
    obtain ⟨b1, hb1⟩ := subset_ok_of_value_eq hO hxy
    obtain ⟨b2, hb2⟩ := subset_ok_of_value_eq hO hyx
    rw [hO.value_eq]
    dsimp only
    rw [hb1]
    cases b1
    · exact ⟨false, rfl⟩
    · exact ⟨b2, by simp [hb2]⟩
  | k + 1, a, b, ha, hb => by
    obtain ⟨A, xs, rfl, hxs⟩ := ofTy_setTyN_succ ha
    obtain ⟨B, ys, rfl, hys⟩ := ofTy_setTyN_succ hb
    have hxy : ∀ y ∈ ys, ∀ x ∈ xs, ∃ r, O.value_eq P fuel y x = .Ok r :=
      fun y hy x hx => value_eq_setTyN hO cs ss P fuel k (hys y hy) (hxs x hx)
    have hyx : ∀ x ∈ xs, ∀ y ∈ ys, ∃ r, O.value_eq P fuel x y = .Ok r :=
      fun x hx y hy => value_eq_setTyN hO cs ss P fuel k (hxs x hx) (hys y hy)
    obtain ⟨b1, hb1⟩ := subset_ok_of_value_eq hO hxy
    obtain ⟨b2, hb2⟩ := subset_ok_of_value_eq hO hyx
    rw [hO.value_eq]
    dsimp only
    rw [hb1]
    cases b1
    · exact ⟨false, rfl⟩
    · exact ⟨b2, by simp [hb2]⟩

open Classical in
theorem subset_refl_of_value_eq {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {xs : List Value} (hrefl : ∀ x ∈ xs, O.value_eq P fuel x x = .Ok true)
    (htot : ∀ x ∈ xs, ∀ y ∈ xs, ∃ b, O.value_eq P fuel x y = .Ok b) :
    ∀ {zs : List Value}, (∀ z ∈ zs, z ∈ xs) → O.subset P fuel zs xs = .Ok true
  | [], _ => by rw [hO.subset]
  | z :: zs, hz => by
    have hzmem : z ∈ xs := hz z (.head _)
    have hcon : O.set_contains P fuel xs z = .Ok true := by
      rw [Inox.Lowered.contains_ok hO (fun y hy => htot y hy z hzmem)]
      rw [decide_eq_true ⟨z, hzmem, hrefl z hzmem⟩]
    rw [hO.subset]
    dsimp only
    rw [hcon]
    exact subset_refl_of_value_eq hO hrefl htot (fun w hw => hz w (.tail _ hw))

open Classical in
theorem value_eq_refl_setTyN {O : Oracle} (hO : O.Sound) (cs : List Constructor) (ss : List ADTSort)
    (P : Program) (fuel : Int) :
    ∀ k {a : Value}, OfTy cs ss (setTyN k) a → O.value_eq P fuel a a = .Ok true
  | 0, a, ha => by
    obtain ⟨A, xs, rfl, hxs⟩ := ofTy_setTyN_zero ha
    have hrefl : ∀ x ∈ xs, O.value_eq P fuel x x = .Ok true := fun x hx => by
      obtain ⟨i, rfl⟩ := hxs x hx
      rw [hO.value_eq]
      simp
    have htot : ∀ x ∈ xs, ∀ y ∈ xs, ∃ b, O.value_eq P fuel x y = .Ok b := fun x hx y hy => by
      obtain ⟨i, rfl⟩ := hxs x hx
      obtain ⟨j, rfl⟩ := hxs y hy
      rw [hO.value_eq]
      exact ⟨_, rfl⟩
    have hsub := subset_refl_of_value_eq hO hrefl htot (fun _ h => h)
    rw [hO.value_eq]
    dsimp only
    rw [hsub]
    rfl
  | k + 1, a, ha => by
    obtain ⟨A, xs, rfl, hxs⟩ := ofTy_setTyN_succ ha
    have hrefl : ∀ x ∈ xs, O.value_eq P fuel x x = .Ok true :=
      fun x hx => value_eq_refl_setTyN hO cs ss P fuel k (hxs x hx)
    have htot : ∀ x ∈ xs, ∀ y ∈ xs, ∃ b, O.value_eq P fuel x y = .Ok b :=
      fun x hx y hy => value_eq_setTyN hO cs ss P fuel k (hxs x hx) (hxs y hy)
    have hsub := subset_refl_of_value_eq hO hrefl htot (fun _ h => h)
    rw [hO.value_eq]
    dsimp only
    rw [hsub]
    rfl

open Classical in
theorem set_contains_refl_setTyN {O : Oracle} (hO : O.Sound) {cs : List Constructor}
    {ss : List ADTSort} {P : Program} {fuel : Int} {k : Nat} {xs : List Value} {v : Value}
    (hxs : ∀ w ∈ xs, OfTy cs ss (setTyN k) w) (hv : OfTy cs ss (setTyN k) v) (hmem : v ∈ xs) :
    O.set_contains P fuel xs v = .Ok true := by
  rw [Inox.Lowered.contains_ok hO (fun w hw => value_eq_setTyN hO cs ss P fuel k (hxs w hw) hv)]
  rw [decide_eq_true ⟨v, hmem, value_eq_refl_setTyN hO cs ss P fuel k hv⟩]

theorem all_have_type_mem {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {env : Env} {T : Ty} :
    ∀ {xs : List Value}, O.all_have_type P env xs T = true → ∀ x ∈ xs, O.has_type P env x T = true
  | [], _, x, hx => by cases hx
  | y :: xs, h, x, hx => by
    have hw := hTW.wf (q := .all_have_type P env (y :: xs) T) h (by simp [Question.IsExt])
    rw [(hTW.so hO).all_have_type _ _ _ _ hw, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ hx' => exact all_have_type_mem hO hTW h.2 x hx'

theorem has_type_int_any {O : Oracle} {PW : Program} (hTW : O.TypingWF PW)
    (P : Program) (env : Env) (i : Int) :
    O.has_type P env (.IntV i) .IntegerType = true :=
  hTW.answer_of_step (q := .has_type P env (.IntV i) .IntegerType) fun _ _ => by
    simp [Oracle.rhsWith, Inox.Semantics.prim_has_type]

theorem params_have_types_one {O : Oracle} {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {env : Env} {v : Value} {x : Id} {T : Ty}
    (hv : O.has_type P env v T = true) :
    O.params_have_types P env [v] [.Param x T] = true := by
  have hd : O.DetC QEquiv.SQ (.has_type P env v T) true :=
    hTW.true_detC (.has_type P env v T) (by simp [Question.IsExt]) hv
  have ht : O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) [] []) true :=
    hTW.step (q := .params_have_types P (env_bind env x v) [] []) fun _ _ => by simp [Oracle.rhsWith]
  exact hTW.answer_of_step (q := .params_have_types P env [v] [.Param x T]) fun qa hqa => by
    simp only [Oracle.rhsWith, hqa.2 _ _ hd, hqa.2 _ _ ht, Bool.and_self]

theorem has_type_setTyN_mem {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {env : Env} {k : Nat} {A : Ty} {xs : List Value}
    (h : O.has_type P env (.SetV A xs) (setTyN (k + 1)) = true) :
    ∀ x ∈ xs, O.has_type P env x (setTyN k) = true := by
  have hw := hTW.wf (q := .has_type P env (.SetV A xs) (setTyN (k + 1))) h (by simp [Question.IsExt])
  change O.has_type P env (.SetV A xs) (.SetType (setTyN k)) = true at h
  change O.WFC (.has_type P env (.SetV A xs) (.SetType (setTyN k))) at hw
  rw [(hTW.so hO).has_type _ _ _ _ hw] at h
  simp only [Bool.and_eq_true] at h
  exact all_have_type_mem hO hTW h.2.1

theorem all_have_type_detC {O : Oracle} {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {env : Env} {T : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.has_type P env x T = true) →
      O.DetC QEquiv.SQ (.all_have_type P env xs T) true
  | [], _ => hTW.step (q := .all_have_type P env [] T) fun _ _ => by simp [Oracle.rhsWith]
  | x :: xs, h =>
    have hx := hTW.true_detC (.has_type P env x T) (by simp [Question.IsExt]) (h x (.head _))
    have hxs := all_have_type_detC hTW (fun y hy => h y (.tail _ hy))
    hTW.step (q := .all_have_type P env (x :: xs) T) fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ hx, hqa.2 _ _ hxs, Bool.and_self]

theorem has_type_setTyN_env {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} :
    ∀ k {vars₁ vars₂ : List Binding} {v : Value},
      O.has_type P (.Env [] vars₁) v (setTyN k) = true →
      O.has_type P (.Env [] vars₂) v (setTyN k) = true
  | 0, vars₁, vars₂, v, h => by
    have hw := hTW.wf (q := .has_type P (.Env [] vars₁) v (.SetType .IntegerType)) h (by simp [Question.IsExt])
    change O.has_type P (.Env [] vars₁) v (.SetType .IntegerType) = true at h
    rw [(hTW.so hO).has_type _ _ _ _ hw] at h
    cases v with
    | SetV base xs =>
      simp only [env_types, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨herase, hall, hfuel, hdist⟩ := h
      have hmem : ∀ x ∈ xs, O.has_type P (.Env [] vars₂) x .IntegerType = true := fun x hx => by
        have hx1 := all_have_type_mem hO hTW hall x hx
        have hwx := hTW.wf (q := .has_type P (.Env [] vars₁) x .IntegerType) hx1 (by simp [Question.IsExt])
        rw [(hTW.so hO).has_type _ _ _ _ hwx] at hx1
        cases x with
        | IntV i => exact has_type_int_any hTW P (.Env [] vars₂) i
        | _ => simp [Inox.Semantics.prim_has_type] at hx1
      have hdet := all_have_type_detC hTW hmem
      exact hTW.answer_of_step (q := .has_type P (.Env [] vars₂) (.SetV base xs) (.SetType .IntegerType))
        fun qa hqa => by
          simp only [Oracle.rhsWith, env_types, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨herase, hqa.2 _ _ hdet, hfuel, hdist⟩
    | _ => simp at h
  | k + 1, vars₁, vars₂, v, h => by
    have hw := hTW.wf (q := .has_type P (.Env [] vars₁) v (.SetType (setTyN k))) h (by simp [Question.IsExt])
    change O.has_type P (.Env [] vars₁) v (.SetType (setTyN k)) = true at h
    rw [(hTW.so hO).has_type _ _ _ _ hw] at h
    cases v with
    | SetV base xs =>
      simp only [env_types, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨herase, hall, hfuel, hdist⟩ := h
      have hmem : ∀ x ∈ xs, O.has_type P (.Env [] vars₂) x (setTyN k) = true := fun x hx =>
        has_type_setTyN_env hO hTW k (all_have_type_mem hO hTW hall x hx)
      have hdet := all_have_type_detC hTW hmem
      exact hTW.answer_of_step (q := .has_type P (.Env [] vars₂) (.SetV base xs) (.SetType (setTyN k)))
        fun qa hqa => by
          simp only [Oracle.rhsWith, env_types, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨herase, hqa.2 _ _ hdet, hfuel, hdist⟩
    | _ => simp at h

theorem mem_of_lookup_some {α : Type} {x : Id} {v : α} :
    ∀ {xs : List (Id × α)}, xs.lookup x = some v → (x, v) ∈ xs
  | [], h => by simp at h
  | (y, u) :: xs, h => by
    by_cases hy : (x == y) = true
    · have hxy : x = y := beq_iff_eq.mp hy
      subst hxy
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact .head _
    · have hy' : (x == y) = false := by cases hq : (x == y) <;> simp_all
      simp only [List.lookup, hy'] at h
      exact .tail _ (mem_of_lookup_some h)

theorem lookup_cons_ne {α : Type} {x y : Id} (hne : x ≠ y) (u : α) (xs : List (Id × α)) :
    ((y, u) :: xs).lookup x = xs.lookup x := by
  have hy : (x == y) = false := by
    cases hq : (x == y)
    · rfl
    · exact absurd (beq_iff_eq.mp hq) hne
  simp only [List.lookup, hy]

theorem tyOf_setTyN {R : InputRead} (hft : R.funTysOk = true) {x : Id} {k : Nat}
    (hx : R.vars.lookup x = some (setTyN k)) :
    R.tyOf x (setTyN k) = setTyN k := by
  unfold InputRead.tyOf
  have hmem : (x, setTyN k) ∈ R.vars := mem_of_lookup_some hx
  simp only [InputRead.funTysOk, Bool.and_eq_true, List.all_eq_true] at hft
  have hf := hft.1.1 (x, setTyN k) hmem
  dsimp only at hf
  cases hlu : R.funTys.lookup x with
  | none => rfl
  | some T' =>
    rw [hlu] at hf
    have heq : plainTy T' = setTyN k := Inox.Lowered.tyEq_eq 100 (plainTy T') (setTyN k) hf
    cases T' <;> simp only [plainTy] at heq <;> (first | exact heq | (cases k <;> cases heq))

/-! ## Nested set membership soundness (`setForallN_members`) -/

theorem pShape_propForm_false : ∀ {e : Expr}, pShape e = true → Inox.FMono.propForm e = false
  | .IntegerLiteral _, _ | .BooleanLiteral _, _ | .Variable _, _ => rfl
  | .LessThan _ _, _ | .GreaterThan _ _, _ | .LessEquals _ _, _ | .GreaterEquals _ _, _
  | .Not _, _ => rfl

theorem fevalA_elemOfSet_true {O : Oracle} (hO : O.Sound) {cs : List Constructor}
    {ss : List ADTSort} {A : Asm} {P : Program} {n : Int} {bs : List Binding}
    {s x : Id} (hne : x ≠ s) {k : Nat} {S : Ty} {xs : List Value} {w : Value}
    (hlook : lookup_var bs x = .Ok (.SetV S xs))
    (hxs : ∀ u ∈ xs, OfTy cs ss (setTyN k) u) (hw : OfTy cs ss (setTyN k) w) (hmem : w ∈ xs) :
    fevalA A noGraph O P n (.Env [] (.Binding s w :: bs)) ((Expr.Variable s).ElementOfSet (Expr.Variable x)) =
      .Ok (.BoolV true) := by
  have hs : fevalA A noGraph O P n (.Env [] (.Binding s w :: bs)) (.Variable s) = .Ok w := by
    rw [fevalA]; simp [env_vars, lookup_var]
  have hx : feval_setA A noGraph O P n (.Env [] (.Binding s w :: bs)) (.Variable x) = .Ok (.SetV S xs) := by
    rw [feval_setA, fevalA]
    have hvars : lookup_var (.Binding s w :: bs) x = lookup_var bs x := by
      simp only [lookup_var, hne, ↓reduceDIte]
    simp [env_vars, hvars, hlook]
  rw [fevalA, hs, hx]
  dsimp only [set_elems]
  rw [set_contains_refl_setTyN hO hxs hw hmem]

open Classical in
theorem fevalA_elemOfSet_int_true {O : Oracle} (hO : O.Sound) {A : Asm} {P : Program} {n : Int}
    {bs : List Binding} {y x : Id} (hne : x ≠ y) {S : Ty} {xs : List Value}
    (hlook : lookup_var bs x = .Ok (.SetV S xs))
    (hxs : ∀ u ∈ xs, ∃ i, u = .IntV i) {j : Int} (hmem : Value.IntV j ∈ xs) :
    fevalA A noGraph O P n (.Env [] (.Binding y (.IntV j) :: bs)) ((Expr.Variable y).ElementOfSet (Expr.Variable x)) =
      .Ok (.BoolV true) := by
  have hy : fevalA A noGraph O P n (.Env [] (.Binding y (.IntV j) :: bs)) (.Variable y) = .Ok (.IntV j) := by
    rw [fevalA]; simp [env_vars, lookup_var]
  have hx : feval_setA A noGraph O P n (.Env [] (.Binding y (.IntV j) :: bs)) (.Variable x) = .Ok (.SetV S xs) := by
    rw [feval_setA, fevalA]
    have hvars : lookup_var (.Binding y (.IntV j) :: bs) x = lookup_var bs x := by
      simp only [lookup_var, hne, ↓reduceDIte]
    simp [env_vars, hvars, hlook]
  have hcon : O.set_contains P n xs (.IntV j) = .Ok true := by
    rw [Inox.Lowered.contains_ok hO (fun u hu => by
      obtain ⟨i, rfl⟩ := hxs u hu
      rw [hO.value_eq]
      exact ⟨_, rfl⟩)]
    rw [decide_eq_true ⟨.IntV j, hmem, by rw [hO.value_eq]; simp⟩]
  rw [fevalA, hy, hx]
  dsimp only [set_elems]
  rw [hcon]

theorem ftruthA_elemOfSet_true {O : Oracle} (hO : O.Sound) {cs : List Constructor}
    {ss : List ADTSort} {A : Asm} {P : Program} {n : Int} {bs : List Binding}
    {s x : Id} (hne : x ≠ s) {k : Nat} {S : Ty} {xs : List Value} {w : Value}
    (hlook : lookup_var bs x = .Ok (.SetV S xs))
    (hxs : ∀ u ∈ xs, OfTy cs ss (setTyN k) u) (hw : OfTy cs ss (setTyN k) w) (hmem : w ∈ xs) :
    ∀ {r : Bool},
      ftruthA A noGraph O P n (.Env [] (.Binding s w :: bs)) ((Expr.Variable s).ElementOfSet (Expr.Variable x)) = .Ok r →
      r = true := by
  intro r hr
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, Inox.FMono.leafT.eq_def,
    fevalA_elemOfSet_true hO hne hlook hxs hw hmem] at hr
  cases hr
  rfl

theorem ftruthA_elemOfSet_int_true {O : Oracle} (hO : O.Sound) {A : Asm} {P : Program} {n : Int}
    {bs : List Binding} {y x : Id} (hne : x ≠ y) {S : Ty} {xs : List Value}
    (hlook : lookup_var bs x = .Ok (.SetV S xs))
    (hxs : ∀ u ∈ xs, ∃ i, u = .IntV i) {j : Int} (hmem : Value.IntV j ∈ xs) :
    ∀ {r : Bool},
      ftruthA A noGraph O P n (.Env [] (.Binding y (.IntV j) :: bs)) ((Expr.Variable y).ElementOfSet (Expr.Variable x)) = .Ok r →
      r = true := by
  intro r hr
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, Inox.FMono.leafT.eq_def,
    fevalA_elemOfSet_int_true hO hne hlook hxs hmem] at hr
  cases hr
  rfl

theorem nestPredOfExpr_zero_inv {x y : Id} {q e : Expr}
    (hpred : nestPredOfExpr x q = some (0, y, e)) :
    x ≠ y ∧ pShape e = true ∧ (pVars e).all (· == y) = true ∧
      (q = .Forall [.Param y .IntegerType] (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e) ∨
       q = .Forall [.Param y .IntegerType] (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e)) := by
  unfold nestPredOfExpr at hpred
  split at hpred
  · split at hpred
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨⟨⟨rfl, rfl⟩, hxy⟩, hps⟩, hpv⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hpred
      rcases hpred with ⟨_, rfl, rfl⟩
      exact ⟨hxy, hps, hpv, .inl rfl⟩
    · cases hpred
  · split at hpred
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨⟨⟨rfl, rfl⟩, hxy⟩, hps⟩, hpv⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hpred
      rcases hpred with ⟨_, rfl, rfl⟩
      exact ⟨hxy, hps, hpv, .inr rfl⟩
    · cases hpred
  · split at hpred
    · split at hpred <;> [split at hpred <;> cases hpred; cases hpred]
    · cases hpred
  · split at hpred
    · split at hpred <;> [split at hpred <;> cases hpred; cases hpred]
    · cases hpred
  · cases hpred

theorem nestPredOfExpr_succ_inv {k : Nat} {x y : Id} {q e : Expr}
    (hpred : nestPredOfExpr x q = some (k + 1, y, e)) :
    ∃ s rest, x ≠ s ∧ nestPredOfExpr s rest = some (k, y, e) ∧
      (q = .Forall [.Param s (setTyN k)] (((Expr.Variable s).ElementOfSet (Expr.Variable x)).Implies rest) ∨
       q = .Forall [.Param s (setTyN k)] (((Expr.Variable s).ElementOfSet (Expr.Variable x)).PropImplies rest)) := by
  unfold nestPredOfExpr at hpred
  split at hpred
  · split at hpred <;> cases hpred
  · split at hpred <;> cases hpred
  · next s0 T s' x' rest =>
    split at hpred
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, hxs⟩
      cases hrest : nestPredOfExpr s' rest with
      | none => rw [hrest] at hpred; cases hpred
      | some p =>
        rcases p with ⟨k', y', e'⟩
        rw [hrest] at hpred
        dsimp only at hpred
        split at hpred
        · next hT =>
          have heq : Ty.SetType T = setTyN k' := by simpa using isSetN_eq hT
          simp only [Option.some.injEq, Prod.mk.injEq, Nat.succ.injEq] at hpred
          rcases hpred with ⟨rfl, rfl, rfl⟩
          exact ⟨s', rest, hxs, hrest, .inl (by rw [heq])⟩
        · cases hpred
    · cases hpred
  · next s0 T s' x' rest =>
    split at hpred
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, hxs⟩
      cases hrest : nestPredOfExpr s' rest with
      | none => rw [hrest] at hpred; cases hpred
      | some p =>
        rcases p with ⟨k', y', e'⟩
        rw [hrest] at hpred
        dsimp only at hpred
        split at hpred
        · next hT =>
          have heq : Ty.SetType T = setTyN k' := by simpa using isSetN_eq hT
          simp only [Option.some.injEq, Prod.mk.injEq, Nat.succ.injEq] at hpred
          rcases hpred with ⟨rfl, rfl, rfl⟩
          exact ⟨s', rest, hxs, hrest, .inr (by rw [heq])⟩
        · cases hpred
    · cases hpred
  · cases hpred

open Classical in
theorem setForallN_members_depth {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {cs : List Constructor} {ss : List ADTSort} :
    ∀ k {d : Depth} {n : Int} {bs : List Binding} {x y : Id} {q e : Expr} {v : Value},
      nestPredOfExpr x q = some (k, y, e) →
      lookup_var bs x = .Ok v →
      OfTy cs ss (setTyN k) v →
      O.has_type P (.Env [] []) v (setTyN k) = true →
      ftruthA (asmD noGraph O P d) noGraph O P n (.Env [] bs) q = .Ok true →
      NestV k [] y e v
  | 0, d, n, bs, x, y, q, e, v, hpred, hlook, hofty, htype, hft => by
    obtain ⟨A, ws, rfl, hws⟩ := ofTy_setTyN_zero hofty
    simp only [NestV]
    refine ⟨A, ws, rfl, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := hws w hw
    refine ⟨⟨i, rfl⟩, ?_⟩
    obtain ⟨hxy, hps, hpv, rfl | rfl⟩ := nestPredOfExpr_zero_inv hpred
    · -- `.Implies` case
      rw [ftruthA] at hft
      split at hft
      · next r hr =>
        cases hft
        cases d with
        | zero => rw [asmD] at hr; cases hr
        | node g =>
          obtain ⟨hf, _⟩ | ⟨_, hall⟩ := Inox.FMono.asmD_node_inv hr
          · cases hf
          · have hpht : O.params_have_types P (capture (.Env [] bs) (.Forall [.Param y .IntegerType] (.BooleanLiteral true)))
                [.IntV i] [.Param y .IntegerType] = true :=
              params_have_types_one hTW (has_type_int_any hTW P _ i)
            obtain ⟨m, hm⟩ := hall [.IntV i] (fun _ => hpht)
            rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
            simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
            rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm]), Inox.FMono.leafT.eq_def] at hm
            cases hev : fevalA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                  (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e))) [.Param y .IntegerType]
                  (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e) [.IntV i])) noGraph O P m
                  (.Env [] (.Binding y (.IntV i) :: bs)) (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e) with
            | Stuck => rw [hev] at hm; cases hm
            | OutOfFuel => rw [hev] at hm; cases hm
            | Ok rv =>
              have hev' := hev
              rw [fevalA, feval_boolA, fevalA_elemOfSet_int_true hO hxy hlook hws hw] at hev'
              dsimp only at hev'
              simp only [↓reduceDIte] at hev'
              cases heb : feval_boolA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                  (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e))) [.Param y .IntegerType]
                  (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e) [.IntV i])) noGraph O P m
                  (.Env [] (.Binding y (.IntV i) :: bs)) e with
              | Stuck => rw [heb] at hev'; cases hev'
              | OutOfFuel => rw [heb] at hev'; cases hev'
              | Ok b =>
                rw [heb] at hev'
                cases hev'
                rw [hev] at hm
                cases hm
                rw [feval_boolA] at heb
                cases hev2 : fevalA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                    (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e))) [.Param y .IntegerType]
                    (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e) [.IntV i])) noGraph O P m
                    (.Env [] (.Binding y (.IntV i) :: bs)) e with
                | Stuck => rw [hev2] at heb; cases heb
                | OutOfFuel => rw [hev2] at heb; cases heb
                | Ok ve =>
                  rw [hev2] at heb
                  cases ve with
                  | BoolV b'' =>
                    cases heb
                    have hguard : Inox.FMono.GuardOk (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                        (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e))) [.Param y .IntegerType]
                        (((Expr.Variable y).ElementOfSet (Expr.Variable x)).Implies e) [.IntV i])) O O.answer P :=
                      fun _ _ _ hq => hTW.consistentC.2 _ _ (Inox.Truth.asm_of_td
                        (Inox.Truth.truth_det hO hTW (Inox.Truth.asmD_pd hO hTW _) _ _ _ _ hq).1)
                    have he3 : eval O P true m (.Env [] (.Binding y (.IntV i) :: bs)) e = .Ok (.BoolV true) := by
                      have := Inox.FMono.feval_sound_with (g := true) (fun _ => hguard) hev2
                      simpa using this
                    refine eval_pevalV_holds e hps (fun z hz w' hw' => ?_) he3 (by simp [value_holds])
                    have hzy : z = y := by
                      rw [List.all_eq_true] at hpv
                      exact beq_iff_eq.mp (hpv z hz)
                    subst hzy
                    simp only [env_vars, lookup_var, ↓reduceDIte, Result.Ok.injEq] at hw'
                    subst hw'
                    exact ⟨by simp, ⟨i, rfl⟩⟩
                  | _ => simp at heb
      · cases hft
    · -- `.PropImplies` case
      rw [ftruthA] at hft
      split at hft
      · next r hr =>
        cases hft
        cases d with
        | zero => rw [asmD] at hr; cases hr
        | node g =>
          obtain ⟨hf, _⟩ | ⟨_, hall⟩ := Inox.FMono.asmD_node_inv hr
          · cases hf
          · have hpht : O.params_have_types P (capture (.Env [] bs) (.Forall [.Param y .IntegerType] (.BooleanLiteral true)))
                [.IntV i] [.Param y .IntegerType] = true :=
              params_have_types_one hTW (has_type_int_any hTW P _ i)
            obtain ⟨m, hm⟩ := hall [.IntV i] (fun _ => hpht)
            rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
            simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
            rw [ftruthA] at hm
            cases hleft : ftruthA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e))) [.Param y .IntegerType]
                (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e) [.IntV i])) noGraph O P m
                (.Env [] (.Binding y (.IntV i) :: bs)) ((Expr.Variable y).ElementOfSet (Expr.Variable x)) with
            | Stuck => rw [hleft] at hm; cases hm
            | OutOfFuel => rw [hleft] at hm; cases hm
            | Ok lb =>
              have hltrue : lb = true := ftruthA_elemOfSet_int_true hO hxy hlook hws hw hleft
              subst hltrue
              rw [hleft] at hm
              dsimp only at hm
              simp only [↓reduceDIte] at hm
              rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (pShape_propForm_false hps), Inox.FMono.leafT.eq_def] at hm
              cases hev : fevalA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                    (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e))) [.Param y .IntegerType]
                    (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e) [.IntV i])) noGraph O P m
                    (.Env [] (.Binding y (.IntV i) :: bs)) e with
              | Stuck => rw [hev] at hm; cases hm
              | OutOfFuel => rw [hev] at hm; cases hm
              | Ok rv =>
                have hguard : Inox.FMono.GuardOk (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param y .IntegerType]
                    (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e))) [.Param y .IntegerType]
                    (((Expr.Variable y).ElementOfSet (Expr.Variable x)).PropImplies e) [.IntV i])) O O.answer P :=
                  fun _ _ _ hq => hTW.consistentC.2 _ _ (Inox.Truth.asm_of_td
                    (Inox.Truth.truth_det hO hTW (Inox.Truth.asmD_pd hO hTW _) _ _ _ _ hq).1)
                have he3 : eval O P true m (.Env [] (.Binding y (.IntV i) :: bs)) e = .Ok rv := by
                  have := Inox.FMono.feval_sound_with (g := true) (fun _ => hguard) hev
                  simpa using this
                have hr_ty : (∃ i', rv = .IntV i') ∨ ∃ b', rv = .BoolV b' :=
                  (eval_pevalVB (ρ := [(y, .IntV i)]) e hps (fun z hz w' hw' => by
                    have hzy : z = y := by
                      rw [List.all_eq_true] at hpv
                      exact beq_iff_eq.mp (hpv z hz)
                    subst hzy
                    simp only [env_vars, lookup_var, ↓reduceDIte, Result.Ok.injEq] at hw'
                    subst hw'
                    exact ⟨by simp, .inl ⟨i, rfl⟩⟩) rv he3).2 rv rfl
                rcases hr_ty with ⟨i', rfl⟩ | ⟨b', rfl⟩
                · rw [hev] at hm; cases hm
                · rw [hev] at hm
                  cases hm
                  refine eval_pevalV_holds e hps (fun z hz w' hw' => ?_) he3 (by simp [value_holds])
                  have hzy : z = y := by
                    rw [List.all_eq_true] at hpv
                    exact beq_iff_eq.mp (hpv z hz)
                  subst hzy
                  simp only [env_vars, lookup_var, ↓reduceDIte, Result.Ok.injEq] at hw'
                  subst hw'
                  exact ⟨by simp, ⟨i, rfl⟩⟩
      · cases hft
  | k + 1, d, n, bs, x, y, q, e, v, hpred, hlook, hofty, htype, hft => by
    obtain ⟨A, ws, rfl, hws⟩ := ofTy_setTyN_succ hofty
    have htype_w := has_type_setTyN_mem hO hTW htype
    simp only [NestV]
    refine ⟨A, ws, rfl, fun w hw => ?_⟩
    obtain ⟨s, rest, hxs, hrest, hq⟩ := nestPredOfExpr_succ_inv hpred
    obtain ⟨p', b', hrfl⟩ := nestPredOfExpr_isForall hrest
    rcases hq with rfl | rfl
    · -- `.Implies _ (.Forall ...)` yields `Result.Stuck` in `feval_boolA`, contradicting `hft`.
      rw [ftruthA] at hft
      split at hft
      · next r hr =>
        cases hft
        cases d with
        | zero => rw [asmD] at hr; cases hr
        | node g =>
          obtain ⟨hf, _⟩ | ⟨_, hall⟩ := Inox.FMono.asmD_node_inv hr
          · cases hf
          · have htype_cap : O.has_type P (capture (.Env [] bs) (.Forall [.Param s (setTyN k)] (.BooleanLiteral true)))
                w (setTyN k) = true :=
              has_type_setTyN_env hO hTW k (htype_w w hw)
            have hpht : O.params_have_types P (capture (.Env [] bs) (.Forall [.Param s (setTyN k)] (.BooleanLiteral true)))
                [w] [.Param s (setTyN k)] = true :=
              params_have_types_one hTW htype_cap
            obtain ⟨m, hm⟩ := hall [w] (fun _ => hpht)
            rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
            simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
            rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm]), Inox.FMono.leafT.eq_def] at hm
            cases hev : fevalA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param s (setTyN k)]
                  (((Expr.Variable s).ElementOfSet (Expr.Variable x)).Implies rest))) [.Param s (setTyN k)]
                  (((Expr.Variable s).ElementOfSet (Expr.Variable x)).Implies rest) [w])) noGraph O P m
                  (.Env [] (.Binding s w :: bs)) (((Expr.Variable s).ElementOfSet (Expr.Variable x)).Implies rest) with
            | Stuck => rw [hev] at hm; cases hm
            | OutOfFuel => rw [hev] at hm; cases hm
            | Ok rv =>
              rw [fevalA, feval_boolA, fevalA_elemOfSet_true hO hxs hlook hws (hws w hw) hw] at hev
              dsimp only at hev
              simp only [↓reduceDIte] at hev
              rw [feval_boolA, hrfl, fevalA] at hev
              cases hev
      · cases hft
    · -- `.PropImplies _ rest` recurses at depth `k`.
      rw [ftruthA] at hft
      split at hft
      · next r hr =>
        cases hft
        cases d with
        | zero => rw [asmD] at hr; cases hr
        | node g =>
          obtain ⟨hf, _⟩ | ⟨_, hall⟩ := Inox.FMono.asmD_node_inv hr
          · cases hf
          · have htype_cap : O.has_type P (capture (.Env [] bs) (.Forall [.Param s (setTyN k)] (.BooleanLiteral true)))
                w (setTyN k) = true :=
              has_type_setTyN_env hO hTW k (htype_w w hw)
            have hpht : O.params_have_types P (capture (.Env [] bs) (.Forall [.Param s (setTyN k)] (.BooleanLiteral true)))
                [w] [.Param s (setTyN k)] = true :=
              params_have_types_one hTW htype_cap
            obtain ⟨m, hm⟩ := hall [w] (fun _ => hpht)
            rw [Inox.FLocal.ftinstance_capture (Inox.FLocal.asmD_local _)] at hm
            simp only [ftinstanceA, param_ids, bind_all, append_env] at hm
            rw [ftruthA] at hm
            cases hleft : ftruthA (asmD noGraph O P (g (capture (.Env [] bs) (.Forall [.Param s (setTyN k)]
                (((Expr.Variable s).ElementOfSet (Expr.Variable x)).PropImplies rest))) [.Param s (setTyN k)]
                (((Expr.Variable s).ElementOfSet (Expr.Variable x)).PropImplies rest) [w])) noGraph O P m
                (.Env [] (.Binding s w :: bs)) ((Expr.Variable s).ElementOfSet (Expr.Variable x)) with
            | Stuck => rw [hleft] at hm; cases hm
            | OutOfFuel => rw [hleft] at hm; cases hm
            | Ok lb =>
              have hltrue : lb = true := ftruthA_elemOfSet_true hO hxs hlook hws (hws w hw) hw hleft
              subst hltrue
              rw [hleft] at hm
              dsimp only at hm
              simp only [↓reduceDIte] at hm
              exact setForallN_members_depth hO hTW k hrest
                (by simp [lookup_var]) (hws w hw) (htype_w w hw) hm
      · cases hft

theorem setForallN_members {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {cs : List Constructor} {ss : List ADTSort}
    {k : Nat} {n : Int} {bs : List Binding} {x y : Id} {q e : Expr} {v : Value}
    (hpred : nestPredOfExpr x q = some (k, y, e))
    (hlook : lookup_var bs x = .Ok v)
    (hofty : OfTy cs ss (setTyN k) v)
    (htype : O.has_type P (.Env [] []) v (setTyN k) = true)
    (hft : ftruth noGraph O P n (.Env [] bs) q = .Ok true) :
    NestV k [] y e v :=
  setForallN_members_depth hO hTW k hpred hlook hofty htype hft

/-! ## Bridging `InputSolution` and `LinkModelBase` to `SetOkN` -/

/-- Linking preserves nested-set variable values for every entry matched by `setNestQs R Γ L`. -/
def NestVarsLinked (R : InputRead) (Γ : List (Id × Ty)) (L : Link)
    (bs0 bs : List Binding) : Prop :=
  ∀ x q k y e, (x, k, y, e) ∈ setNestPredsOf R →
    (x, q) ∈ L.ρ → L.pre q = some x → Γ.lookup q = some (setTyN k) →
    ∀ v, lookup_var bs0 x = .Ok v → lookup_var bs q = .Ok v

/-- What `Inox.Joined.LinkModelBase` would need in order to link `setTyN k` (`k ≥ 1`) variables
from `R` into `r` under link `L` without modifying `Inox/Joined/*` or `Inox/Lowered/*`. -/
def NestLinked (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) : Prop :=
  ∀ {vs0 vs' : List Value} {bs0 bs : List Binding} {G : Graph},
    let _ := mkTyping (linkHs R r L)
    InputSolution O R vs0 →
    LinkModelBase O R r L G vs' →
    bind_all (R.vars.map Prod.fst) vs0 = .Ok bs0 →
    bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
    NestVarsLinked R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L bs0 bs

theorem inputSolution_nestV {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {R : InputRead} (hft : R.funTysOk = true) {vs0 : List Value} {bs0 : List Binding}
    (hsol : InputSolution O R vs0) (hbs0 : bind_all (R.vars.map Prod.fst) vs0 = .Ok bs0)
    {x : Id} {k : Nat} {y : Id} {e : Expr} (hx : (x, k, y, e) ∈ setNestPredsOf R) :
    ∃ v, lookup_var bs0 x = .Ok v ∧ NestV k [] y e v := by
  obtain ⟨q, hq, hpred, hlu⟩ := setNestPredsOf_spec hx
  have htyOf : R.tyOf x (setTyN k) = setTyN k := tyOf_setTyN hft hlu
  have hvars_ty : List.Forall₂
      (fun v T => (OfTy R.ctors R.sorts T v ∧ O.has_type R.program (.Env [] (R.bindsOf vs0)) v T = true ∧
        isFnTy T = false) ∨
        (O.has_type R.program (.Env [] (R.bindsOf vs0)) v T = true ∧ isFnTy T = true))
      vs0 (R.vars.map fun p => R.tyOf p.1 p.2) := hsol.1
  have hbs_lookup : ∃ v, lookup_var bs0 x = .Ok v ∧
      ((OfTy R.ctors R.sorts (setTyN k) v ∧ O.has_type R.program (.Env [] (R.bindsOf vs0)) v (setTyN k) = true ∧
        isFnTy (setTyN k) = false) ∨
        (O.has_type R.program (.Env [] (R.bindsOf vs0)) v (setTyN k) = true ∧ isFnTy (setTyN k) = true)) := by
    have hfor : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
        bind_all (ps.map Prod.fst) vs = .Ok bs →
        List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧ O.has_type R.program (.Env [] (R.bindsOf vs0)) v T = true ∧
            isFnTy T = false) ∨
            (O.has_type R.program (.Env [] (R.bindsOf vs0)) v T = true ∧ isFnTy T = true))
          vs (ps.map fun p => R.tyOf p.1 p.2) →
        ∀ z U, ps.lookup z = some U → ∃ v, lookup_var bs z = .Ok v ∧
          ((OfTy R.ctors R.sorts (R.tyOf z U) v ∧
              O.has_type R.program (.Env [] (R.bindsOf vs0)) v (R.tyOf z U) = true ∧ isFnTy (R.tyOf z U) = false) ∨
           (O.has_type R.program (.Env [] (R.bindsOf vs0)) v (R.tyOf z U) = true ∧ isFnTy (R.tyOf z U) = true)) := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _ z U hz; simp at hz
      | cons p ps ih =>
        intro vs bs hb hf z U hz
        rcases p with ⟨z', U'⟩
        cases vs with
        | nil => cases hf
        | cons v vs' =>
          simp only [List.map_cons] at hb hf
          rw [bind_all] at hb
          cases hbs' : bind_all (ps.map Prod.fst) vs' with
          | Stuck => rw [hbs'] at hb; cases hb
          | OutOfFuel => rw [hbs'] at hb; cases hb
          | Ok bs' =>
            rw [hbs'] at hb
            cases hb
            cases hf with
            | cons hv hvs' =>
              by_cases hzz : z = z'
              · subst hzz
                simp only [List.lookup_cons_self, Option.some.injEq] at hz
                subst hz
                exact ⟨v, by simp [lookup_var], hv⟩
              · have hz' : ps.lookup z = some U := by
                  rw [lookup_cons_ne hzz U' ps] at hz
                  exact hz
                obtain ⟨w, hlw, hqw⟩ := ih vs' bs' hbs' hvs' z U hz'
                refine ⟨w, ?_, hqw⟩
                simp only [lookup_var, hzz, ↓reduceDIte]
                exact hlw
    obtain ⟨v, hlv, hv⟩ := hfor R.vars vs0 bs0 hbs0 hvars_ty x (setTyN k) hlu
    rw [htyOf] at hv
    exact ⟨v, hlv, hv⟩
  obtain ⟨v, hlv, ⟨hofty, htype, _⟩ | ⟨_, hfn⟩⟩ := hbs_lookup
  · have htype0 : O.has_type R.program (.Env [] []) v (setTyN k) = true :=
      has_type_setTyN_env hO hTW k htype
    obtain ⟨bs', hbs', hqmem⟩ := hsol.2.2
    rw [hbs0] at hbs'
    cases hbs'
    obtain ⟨n, hft⟩ := hqmem q hq
    exact ⟨v, hlv, setForallN_members hO hTW hpred hlv hofty htype0 hft⟩
  · have : isFnTy (setTyN k) = false := by cases k <;> simp [setTyN, isFnTy]
    rw [this] at hfn
    cases hfn

theorem setOkN_of_input {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {R : InputRead} (hft : R.funTysOk = true) {Γ : List (Id × Ty)} {L : Link}
    {vs0 : List Value} {bs0 bs : List Binding}
    (hsol : InputSolution O R vs0) (hbs0 : bind_all (R.vars.map Prod.fst) vs0 = .Ok bs0)
    (hlink : NestVarsLinked R Γ L bs0 bs) :
    SetOkN (.Env [] bs) (setNestQs R Γ L) := by
  intro q k y e hmem
  obtain ⟨x, hx, hρ, hpre, hΓ⟩ := setNestQs_spec hmem
  obtain ⟨v, hlv, hnest⟩ := inputSolution_nestV hO hTW hft hsol hbs0 hx
  exact ⟨v, hlink x q k y e hx hρ hpre hΓ v hlv, hnest⟩

private theorem isIntOrIntSet_setTyN : ∀ k, isIntOrIntSet (setTyN k) = true
  | 0 => rfl
  | k + 1 => isIntOrIntSet_setTyN k

theorem setTyN_isIntSetTy : ∀ k, isIntSetTy (setTyN k) = true
  | 0 => rfl
  | k + 1 => isIntOrIntSet_setTyN k

private theorem sameSetVs_mem_right :
    ∀ {xs ys : List Value}, SameSetVs xs ys → ∀ y ∈ ys, ∃ x ∈ xs, SameSetV x y
  | _, _, .nil, _, hy => by cases hy
  | x :: _, _ :: _, .cons _ _ _ _ hxy htl, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨x, .head _, hxy⟩
    · obtain ⟨x', hx', hr⟩ := sameSetVs_mem_right htl y hy'
      exact ⟨x', .tail _ hx', hr⟩

theorem nestV_of_sameSetV {ρ : List (Id × Value)} {y : Id} {e : Expr} :
    ∀ k {v v' : Value}, SameSetV v v' → NestV k ρ y e v → NestV k ρ y e v'
  | 0, _, _, .set _ B _ ws' hsame, ⟨_, _, rfl, hws⟩ => by
    refine ⟨B, ws', rfl, fun w' hw' => ?_⟩
    obtain ⟨w, hw, hww'⟩ := sameSetVs_mem_right hsame w' hw'
    obtain ⟨⟨i, rfl⟩, he⟩ := hws w hw
    cases hww'
    exact ⟨⟨i, rfl⟩, he⟩
  | k + 1, _, _, .set _ B _ ws' hsame, ⟨_, _, rfl, hws⟩ => by
    refine ⟨B, ws', rfl, fun w' hw' => ?_⟩
    obtain ⟨w, hw, hww'⟩ := sameSetVs_mem_right hsame w' hw'
    exact nestV_of_sameSetV k hww' (hws w hw)

theorem setOkN_of_input_same {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {R : InputRead} (hft : R.funTysOk = true) {Γ : List (Id × Ty)} {L : Link}
    {vs0 : List Value} {bs0 bs : List Binding}
    (hsol : InputSolution O R vs0) (hbs0 : bind_all (R.vars.map Prod.fst) vs0 = .Ok bs0)
    (hlink : ∀ x q T, (x, q) ∈ L.ρ → L.pre q = some x → R.vars.lookup x = some T →
      Γ.lookup q = some T → isIntSetTy T = true →
      ∃ v v', lookup_var bs0 x = .Ok v ∧ lookup_var bs q = .Ok v' ∧ SameSetV v v') :
    SetOkN (.Env [] bs) (setNestQs R Γ L) := by
  intro q k y e hmem
  obtain ⟨x, hx, hρ, hpre, hΓ⟩ := setNestQs_spec hmem
  obtain ⟨_, _, _, hxT⟩ := setNestPredsOf_spec hx
  obtain ⟨v0, hlv0, hnest⟩ := inputSolution_nestV hO hTW hft hsol hbs0 hx
  obtain ⟨v, v', hlv, hq, hsame⟩ := hlink x q (setTyN k) hρ hpre hxT hΓ (setTyN_isIntSetTy k)
  rw [hlv0] at hlv
  cases hlv
  exact ⟨v', hq, nestV_of_sameSetV k hsame hnest⟩

/-! ## Certificate-level nested-set theorems (`no_input_solution_setsN*`) -/

theorem linkCheck_interps_aux (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkCheck { R with interps := is } r L = linkCheck R r L := by
  unfold linkCheck
  have h1 := @linkCheckAt_interps FunTyping.any R is r
    { ρ := L.ρ, φ := L.φ, κ := L.κ, σ := L.σ, μ := L.μ, ψ := L.ψ, ω := L.ω,
      τ := L.τ, τs := L.τs, υ := L.υ, θs := L.θs, rf := L.rf, ψr := L.ψr, mg := L.mg,
      cs := L.cs, gf := L.gf, fnT := L.fnT, lm := L.lm, la := L.la, gt := L.gt, fps := L.fps,
      wa := L.wa, typFns := L.typFns, iv := L.iv, lc := L.lc, ωg := L.ωg, tys := L.tys, sd := L.sd }
  have h2 := @refsOf_interps FunTyping.any R is L
  have h3 := @withRefs_interps FunTyping.any R is r L
  have h4 := @linkCheckAt_interps FunTyping.any R is r (L.withRefs R r)
  rw [h1, h2, h3, h4]

theorem typedCheck_interps_aux (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typedCheck { R with interps := is } r L = typedCheck R r L := by
  unfold typedCheck
  rw [@sig_interps FunTyping.any R is L, @refs_interps FunTyping.any R is L,
    @invLowFn_interps FunTyping.any R is r L]

private theorem mem_takeWhile_of_split {t : Eo.Term} :
    ∀ {pre ts : List Eo.Term} {a : Eo.Term},
      a ∈ List.takeWhile (fun x => !decide (x = t)) (pre ++ t :: ts) → a ∈ pre
  | [], _, _, ha => by
    simp at ha
  | b :: pre', ts, a, ha => by
    by_cases hbt : b = t
    · simp [hbt] at ha
    · simp only [List.cons_append, List.takeWhile, hbt, decide_false, Bool.not_false,
        List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (mem_takeWhile_of_split ha')

private theorem factsHoldExcept_of_setJustifiedN_good
    {Good : Smtm.SmtModel → Prop} {r : TermSteps} {nzs : List NRef}
    {covered : Eo.Term → Bool}
    (hty : Extend.LogosTyping)
    (hN : ∀ M, Good M → Smtm.model_wf M → NHold M nzs) :
    ∀ {pre ts : List Eo.Term},
      r.facts = pre ++ ts →
      FactsHoldExcept Good (setJustCoveredN r nzs covered)
        (Extend.extend r.base r.fresh ++ pre) ts →
      FactsHoldExcept Good covered (Extend.extend r.base r.fresh ++ pre) ts
  | _, [], _, h => h
  | pre, t :: ts', hr, ⟨ht, hts'⟩ => by
    refine ⟨?_, ?_⟩
    · rcases ht with hsc | hold
      · unfold Inox.SetTypings.setJustCoveredN at hsc
        simp only [Bool.or_eq_true] at hsc
        rcases hsc with hcov | hsc'
        · exact Or.inl hcov
        · refine Or.inr (fun M hGood hSat => ?_)
          refine Inox.SetTypings.setCoveredByN_sound hty hSat.1 (hN M hGood hSat.1)
            (fun a ha => ?_) hsc'
          rcases List.mem_append.mp ha with ha | ha
          · exact hSat.2 a (List.mem_append_left pre ha)
          · rw [hr] at ha
            exact hSat.2 a (List.mem_append_right _ (mem_takeWhile_of_split ha))
      · exact Or.inr hold
    · rw [List.append_assoc]
      exact factsHoldExcept_of_setJustifiedN_good hty hN
        (by simpa [List.append_assoc] using hr)
        (by simpa [List.append_assoc] using hts')

private theorem factsHold_of_setJustifiedN_good
    {Good : Smtm.SmtModel → Prop} {r : TermSteps} {nzs : List NRef}
    {covered : Eo.Term → Bool}
    (hty : Extend.LogosTyping)
    (hN : ∀ M, Good M → Smtm.model_wf M → NHold M nzs)
    (hEx : FactsHoldExcept Good (setJustCoveredN r nzs covered)
      (Extend.extend r.base r.fresh) r.facts) :
    FactsHoldExcept Good covered (Extend.extend r.base r.fresh) r.facts := by
  simpa [List.append_nil] using
    factsHoldExcept_of_setJustifiedN_good hty hN (pre := []) rfl
      (by simpa [List.append_nil] using hEx)

/-- Where the reachedness check holds modulo `setJustCoveredN r (nestZsOf (setNestQs R Γ L))` and
`justCovered r`, and `NestLinked` holds of the nested set variables, the input has no solution
under any type-respecting interpretations of its uninterpreted functions. -/
theorem no_input_solution_setsN {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hfacts : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R) (resultRefsOf R r L)
        L.fnT.isEmpty (appRefsOf R r L) [] [] (witFlag R r L) (typedVarsX R r L))))) = true)
    (hcx : cxCheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      NestLinked O { R with interps := is } r L →
      ∀ vs0, ¬ InputSolution O { R with interps := is } vs0 := by
  intro is hit hTW hNest vs0 hsol
  let _ : FunTyping := mkTyping (linkHs { R with interps := is } r L)
  obtain ⟨bs0, hbs0, _⟩ := hsol.2.2
  have hlink' : linkCheck { R with interps := is } r L = true := by
    rw [linkCheck_interps_aux]; exact hlink
  have htyped' : typedCheck { R with interps := is } r L = true := by
    rw [typedCheck_interps_aux]; exact htyped
  have hfnT' : fnTCheck { R with interps := is } r L = true := by
    rw [fnTCheck_interps]; exact hfnT
  have hTQ' : O.TypingWF (linkProgram { R with interps := is } r L) := by
    rw [lp_interps]; exact hTQ
  have ⟨G, vs', hbase⟩ := input_link_model_base hO hEC hRsp hty hsrc hplain hlink' htyped' hft hfnT'
    rfl hit hTW hTQ' vs0 hsol
  have ⟨hG, hU, hRr, hGd, hNA, hT, hRa, hWvs, ⟨_, _, _, hTysG, hTVs⟩, hSks, hSolQ⟩ := hbase
  have hfacts' : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs { R with interps := is } (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements { R with interps := is })
        (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty (appRefsOf { R with interps := is } r L)
        [] [] (witFlag { R with interps := is } r L) (typedVarsX { R with interps := is } r L))))) = true := by
    rw [setNestQs_interps, refs_interps, witFlag_interps, typedVarsX_interps]
    exact hfacts
  have hcx' : cxCheck { R with interps := is } r L = true := hcx
  have hft' : { R with interps := is }.funTysOk = true := hft
  refine no_solutionQ_of_reachedTrAtL_nfX (Ls := []) (Lc := [])
    (X := typedVarsX { R with interps := is } r L) sound hO hTQ' hty hAccept hr hcheck htrust hsrc hapart
    (by simp [propsOk, hplain]) hG hU hRr hNA (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWvs
    (fun bs hbs M hM => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1)
    (fun bs hbs => ?_) hSolQ
  refine factsHold_of_justified hty (fun M hAg hM => cxOk_of_free hty hcx' (hSks bs hbs).1 hM hAg) ?_
  exact factsHold_of_setJustifiedN_good hty
    (fun M hAg _ => nHold_of_qs hAg.1.2.1 (fun q k y e hq => setNestQs_Γ hq)
      (setOkN_of_input hO hTW hft' hsol hbs0 (hNest hsol hbase hbs0 hbs)))
    (factsHoldExcept_of_all hfacts')

/-- Without `cxCheck`: where the reachedness check holds modulo
`setJustCoveredN r (nestZsOf (setNestQs R Γ L))` and `NestLinked` holds of the nested set
variables, the input has no solution under any type-respecting interpretations of its
uninterpreted functions. -/
theorem no_input_solution_setsNNoCx {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hfacts : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R) (resultRefsOf R r L)
        L.fnT.isEmpty (appRefsOf R r L) [] [] (witFlag R r L) (typedVarsX R r L)))) = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      NestLinked O { R with interps := is } r L →
      ∀ vs0, ¬ InputSolution O { R with interps := is } vs0 := by
  intro is hit hTW hNest vs0 hsol
  let _ : FunTyping := mkTyping (linkHs { R with interps := is } r L)
  obtain ⟨bs0, hbs0, _⟩ := hsol.2.2
  have hlink' : linkCheck { R with interps := is } r L = true := by
    rw [linkCheck_interps_aux]; exact hlink
  have htyped' : typedCheck { R with interps := is } r L = true := by
    rw [typedCheck_interps_aux]; exact htyped
  have hfnT' : fnTCheck { R with interps := is } r L = true := by
    rw [fnTCheck_interps]; exact hfnT
  have hTQ' : O.TypingWF (linkProgram { R with interps := is } r L) := by
    rw [lp_interps]; exact hTQ
  have ⟨G, vs', hbase⟩ := input_link_model_base hO hEC hRsp hty hsrc hplain hlink' htyped' hft hfnT'
    rfl hit hTW hTQ' vs0 hsol
  have ⟨hG, hU, hRr, hGd, hNA, hT, hRa, hWvs, ⟨_, _, _, hTysG, hTVs⟩, _, hSolQ⟩ := hbase
  have hfacts' : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs { R with interps := is } (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements { R with interps := is })
        (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty (appRefsOf { R with interps := is } r L)
        [] [] (witFlag { R with interps := is } r L) (typedVarsX { R with interps := is } r L)))) = true := by
    rw [setNestQs_interps, refs_interps, witFlag_interps, typedVarsX_interps]
    exact hfacts
  have hft' : { R with interps := is }.funTysOk = true := hft
  refine no_solutionQ_of_reachedTrAtL_nfX (Ls := []) (Lc := [])
    (X := typedVarsX { R with interps := is } r L) sound hO hTQ' hty hAccept hr hcheck htrust hsrc hapart
    (by simp [propsOk, hplain]) hG hU hRr hNA (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWvs
    (fun bs hbs M hM => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1)
    (fun bs hbs => ?_) hSolQ
  exact factsHold_of_setJustifiedN_good hty
    (fun M hAg _ => nHold_of_qs hAg.1.2.1 (fun q k y e hq => setNestQs_Γ hq)
      (setOkN_of_input hO hTW hft' hsol hbs0 (hNest hsol hbase hbs0 hbs)))
    (factsHoldExcept_of_all hfacts')

/-- Unconditional form of `no_input_solution_setsN`: discharges nested-set variable linking
through `input_link_model_base_nest` (`setOkN_of_input_same`), with zero `NestLinked` hypothesis. -/
theorem no_input_solution_setsN_linked {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hfacts : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R) (resultRefsOf R r L)
        L.fnT.isEmpty (appRefsOf R r L) [] [] (witFlag R r L) (typedVarsX R r L))))) = true)
    (hcx : cxCheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs0, ¬ InputSolution O { R with interps := is } vs0 := by
  intro is hit hTW vs0 hsol
  let _ : FunTyping := mkTyping (linkHs { R with interps := is } r L)
  obtain ⟨bs0, hbs0, _⟩ := hsol.2.2
  have hlink' : linkCheck { R with interps := is } r L = true := by
    rw [linkCheck_interps_aux]; exact hlink
  have htyped' : typedCheck { R with interps := is } r L = true := by
    rw [typedCheck_interps_aux]; exact htyped
  have hfnT' : fnTCheck { R with interps := is } r L = true := by
    rw [fnTCheck_interps]; exact hfnT
  have hTQ' : O.TypingWF (linkProgram { R with interps := is } r L) := by
    rw [lp_interps]; exact hTQ
  have ⟨G, vs', hbase, hnestLink⟩ := input_link_model_base_nest hO hEC hRsp hty hsrc hplain
    hlink' htyped' hft hfnT' rfl hit hTW hTQ' vs0 hsol
  have ⟨hG, hU, hRr, hGd, hNA, hT, hRa, hWvs, ⟨_, _, _, hTysG, hTVs⟩, hSks, hSolQ⟩ := hbase
  have hfacts' : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs { R with interps := is } (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (justCovered r (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements { R with interps := is })
        (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty (appRefsOf { R with interps := is } r L)
        [] [] (witFlag { R with interps := is } r L) (typedVarsX { R with interps := is } r L))))) = true := by
    rw [setNestQs_interps, refs_interps, witFlag_interps, typedVarsX_interps]
    exact hfacts
  have hcx' : cxCheck { R with interps := is } r L = true := hcx
  have hft' : { R with interps := is }.funTysOk = true := hft
  refine no_solutionQ_of_reachedTrAtL_nfX (Ls := []) (Lc := [])
    (X := typedVarsX { R with interps := is } r L) sound hO hTQ' hty hAccept hr hcheck htrust hsrc hapart
    (by simp [propsOk, hplain]) hG hU hRr hNA (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWvs
    (fun bs hbs M hM => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1)
    (fun bs hbs => ?_) hSolQ
  refine factsHold_of_justified hty (fun M hAg hM => cxOk_of_free hty hcx' (hSks bs hbs).1 hM hAg) ?_
  exact factsHold_of_setJustifiedN_good hty
    (fun M hAg _ => nHold_of_qs hAg.1.2.1 (fun q k y e hq => setNestQs_Γ hq)
      (setOkN_of_input_same hO hTW hft' hsol hbs0 (hnestLink bs0 bs hbs0 hbs)))
    (factsHoldExcept_of_all hfacts')

/-- Unconditional form of `no_input_solution_setsNNoCx` (without `cxCheck`): discharges
nested-set variable linking through `input_link_model_base_nest` (`setOkN_of_input_same`), with
zero `NestLinked` hypothesis. -/
theorem no_input_solution_setsNNoCx_linked {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : Extend.LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    (hfacts : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements R) (resultRefsOf R r L)
        L.fnT.isEmpty (appRefsOf R r L) [] [] (witFlag R r L) (typedVarsX R r L)))) = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true)
    (hft : R.funTysOk = true) (hfnT : fnTCheck R r L = true)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs0, ¬ InputSolution O { R with interps := is } vs0 := by
  intro is hit hTW vs0 hsol
  let _ : FunTyping := mkTyping (linkHs { R with interps := is } r L)
  obtain ⟨bs0, hbs0, _⟩ := hsol.2.2
  have hlink' : linkCheck { R with interps := is } r L = true := by
    rw [linkCheck_interps_aux]; exact hlink
  have htyped' : typedCheck { R with interps := is } r L = true := by
    rw [typedCheck_interps_aux]; exact htyped
  have hfnT' : fnTCheck { R with interps := is } r L = true := by
    rw [fnTCheck_interps]; exact hfnT
  have hTQ' : O.TypingWF (linkProgram { R with interps := is } r L) := by
    rw [lp_interps]; exact hTQ
  have ⟨G, vs', hbase, hnestLink⟩ := input_link_model_base_nest hO hEC hRsp hty hsrc hplain
    hlink' htyped' hft hfnT' rfl hit hTW hTQ' vs0 hsol
  have ⟨hG, hU, hRr, hGd, hNA, hT, hRa, hWvs, ⟨_, _, _, hTysG, hTVs⟩, _, hSolQ⟩ := hbase
  have hfacts' : r.facts.all (setJustCoveredN r
      (nestZsOf (setNestQs { R with interps := is } (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
      (Inox.Rules.coveredMix r (reachedCoveredT r (L.refinements { R with interps := is })
        (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty (appRefsOf { R with interps := is } r L)
        [] [] (witFlag { R with interps := is } r L) (typedVarsX { R with interps := is } r L)))) = true := by
    rw [setNestQs_interps, refs_interps, witFlag_interps, typedVarsX_interps]
    exact hfacts
  have hft' : { R with interps := is }.funTysOk = true := hft
  refine no_solutionQ_of_reachedTrAtL_nfX (Ls := []) (Lc := [])
    (X := typedVarsX { R with interps := is } r L) sound hO hTQ' hty hAccept hr hcheck htrust hsrc hapart
    (by simp [propsOk, hplain]) hG hU hRr hNA (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWvs
    (fun bs hbs M hM => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG (hTVs bs hbs)
      (hM.1 1) hM.2.1)
    (fun bs hbs => ?_) hSolQ
  exact factsHold_of_setJustifiedN_good hty
    (fun M hAg _ => nHold_of_qs hAg.1.2.1 (fun q k y e hq => setNestQs_Γ hq)
      (setOkN_of_input_same hO hTW hft' hsol hbs0 (hnestLink bs0 bs hbs0 hbs)))
    (factsHoldExcept_of_all hfacts')

end Inox.Certify
