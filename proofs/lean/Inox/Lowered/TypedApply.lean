/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Applications of typed function values are typed

A function value of a type `(As) => B` applied, at any fuel, to arguments of the types `As` gives
a value of the type `B`, and a function value of a dependent type `(ps) => B` applied to
arguments of the parameters `ps`, each typed with the parameters before it bound, gives a value of
the type `B` with all the parameters bound. This is what `Oracle.Sound` says of the typing of
function values (`function_has_type`, `pi_has_type`), where the question of the typing is
well-founded; the well-foundedness carries over to the typing of the result, so that these
theorems compose, as for curried function values and function values whose parameters are
function values. Refinements of the type of the function value, of its parameters and of its
result are read as `has_type` reads them (`typed_refinement`).

The theorems are about the semantics only: they take `O.Sound`, and no reading of the input or
link to the query.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- The value `v` has the type `T` in `env`, and the question is well-founded, so that
`Oracle.Sound` gives its answer by the definition of `has_type`. -/
def Typed (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  O.WF (.has_type P env v T) ∧ O.has_type P env v T = true

variable {O : Oracle} (hO : O.Sound)
include hO

/-- A value of a refined type is a value of its base type of which the predicate holds. -/
theorem typed_refinement {P : Program} {env : Env} {v : Value} {x : Id} {U : Ty} {p : Expr}
    (h : Typed O P env v (.RefinementType x U p)) :
    Typed O P env v U ∧ O.WF (.holds P (env_bind env x v) p) ∧
      O.holds P (env_bind env x v) p = true := by
  obtain ⟨hw, ht⟩ := h
  have ht' := ht
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true] at ht'
  exact ⟨⟨hO.wf_refinement_base hw ht, ht'.1⟩, hO.wf_refinement_holds hw ht, ht'.2⟩

/-- A typed function value is a closure. -/
theorem typed_fn_closure {P : Program} {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (h : Typed O P env f (.FunctionType As B)) : ∃ ps b cenv, f = .ClosureV ps b cenv := by
  obtain ⟨hw, ht⟩ := h
  rw [hO.has_type _ _ _ _ hw] at ht
  cases f <;> simp at ht
  exact ⟨_, _, _, rfl⟩

/-- A typed function value of a dependent type is a closure. -/
theorem typed_pi_closure {P : Program} {env : Env} {f : Value} {ps : List Param} {B : Ty}
    (h : Typed O P env f (.PiType ps B)) : ∃ qs b cenv, f = .ClosureV qs b cenv := by
  obtain ⟨hw, ht⟩ := h
  rw [hO.has_type _ _ _ _ hw] at ht
  cases f <;> simp at ht
  exact ⟨_, _, _, rfl⟩

open Classical in
/-- An application of a function value of the type `(As) => B`, at any fuel at which it has a
value, to arguments of the types `As`, has a value of the type `B`. -/
theorem typed_apply {P : Program} {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (h : Typed O P env f (.FunctionType As B)) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) : Typed O P env r B := by
  obtain ⟨ps, b, cenv, rfl⟩ := typed_fn_closure hO h
  obtain ⟨hw, ht⟩ := h
  have hfw := hO.wf_function_has_type hw ht
  have hf : O.function_has_type P env (.ClosureV ps b cenv) As B = true := by
    have ht' := ht
    rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at ht'
    exact ht'.1.2
  refine ⟨hO.wf_apply_result hfw hf hvs ha, ?_⟩
  have e := hO.function_has_type _ _ _ _ _ hfw
  rw [e] at hf
  have := of_decide_eq_true hf vs n r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at this
  exact this.2.2

/-- The typing of a function value of a dependent type consults that of its applications to
arguments of its parameters, with them bound. -/
theorem _root_.Inox.Semantics.Oracle.Sound.wf_pi_has_type {P : Program} {env : Env} {qs : List Param} {body : Expr}
    {cenv : Env} {ps : List Param} {B : Ty}
    (hw : O.WF (.has_type P env (.ClosureV qs body cenv) (.PiType ps B)))
    (h : O.has_type P env (.ClosureV qs body cenv) (.PiType ps B) = true) :
    O.WF (.pi_has_type P env (.ClosureV qs body cenv) ps B) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h])

open Classical in
/-- The typing of the result of a function value of a dependent type applied to arguments of its
parameters is well-founded, where its typing is. -/
theorem _root_.Inox.Semantics.Oracle.Sound.wf_apply_pi_result {P : Program} {env : Env} {f : Value} {ps : List Param}
    {B : Ty} (hw : O.WF (.pi_has_type P env f ps B)) (h : O.pi_has_type P env f ps B = true)
    {vs : List Value} (hvs : O.params_have_types P env vs ps = true) {bs : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    O.WF (.has_type P (.Env (env_types env) (append_env bs (env_vars env))) r B) := by
  have e := hO.pi_has_type _ _ _ _ _ hw
  have hr : O.has_type P (.Env (env_types env) (append_env bs (env_vars env))) r B = true := by
    rw [e] at h
    have := of_decide_eq_true h vs n r bs
    simp only [ha, hbs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, hvs,
      Bool.and_eq_true] at this
    exact this.2.2
  refine hO.wf_sub' hw _ ?_
  simp only [Oracle.rhsWith, Oracle.answer]
  rw [h]
  intro hc
  have := of_decide_eq_true hc vs n r bs
  rw [apply_with_congr' (fun _ => agreeGuard_flipAt (by simp) (by simp)), apply_with_answer'] at this
  simp [flipAt, ha, hbs, hvs, hr, Oracle.answer] at this

open Classical in
/-- An application of a function value of the dependent type `(ps) => B`, at any fuel at which it
has a value, to arguments of the parameters `ps`, each of the type of its parameter with the
parameters before it bound (`params_have_types`), has a value of the type `B` with the parameters
bound to the arguments. -/
theorem typed_apply_pi {P : Program} {env : Env} {f : Value} {ps : List Param} {B : Ty}
    (h : Typed O P env f (.PiType ps B)) {vs : List Value}
    (hvs : O.params_have_types P env vs ps = true) {bs : List Binding}
    (hbs : bind_all (param_ids ps) vs = .Ok bs) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    Typed O P (.Env (env_types env) (append_env bs (env_vars env))) r B := by
  obtain ⟨qs, b, cenv, rfl⟩ := typed_pi_closure hO h
  obtain ⟨hw, ht⟩ := h
  have hfw := hO.wf_pi_has_type hw ht
  have hf : O.pi_has_type P env (.ClosureV qs b cenv) ps B = true := by
    have ht' := ht
    rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at ht'
    exact ht'.1.2
  refine ⟨hO.wf_apply_pi_result hfw hf hvs hbs ha, ?_⟩
  have e := hO.pi_has_type _ _ _ _ _ hfw
  rw [e] at hf
  have := of_decide_eq_true hf vs n r bs
  simp only [ha, hbs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, hvs,
    Bool.and_eq_true] at this
  exact this.2.2

/-- The result of an application of a function value of the type `(As) => {y: U | p}` to
arguments of the types `As` is a value of `U` of which `p` holds. -/
theorem typed_apply_refined {P : Program} {env : Env} {f : Value} {As : List Ty} {y : Id}
    {U : Ty} {p : Expr} (h : Typed O P env f (.FunctionType As (.RefinementType y U p)))
    {vs : List Value} (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    Typed O P env r U ∧ O.WF (.holds P (env_bind env y r) p) ∧
      O.holds P (env_bind env y r) p = true :=
  typed_refinement hO (typed_apply hO h hvs ha)

/-- A curried application: the result of applying a function value of the type
`(As) => (As') => B` to arguments of the types `As`, then its result to arguments of the types
`As'`, is a value of the type `B`. -/
theorem typed_apply_curried {P : Program} {env : Env} {f : Value} {As As' : List Ty} {B : Ty}
    (h : Typed O P env f (.FunctionType As (.FunctionType As' B))) {vs vs' : List Value}
    (hvs : O.have_types P env vs As = true) (hvs' : O.have_types P env vs' As' = true)
    {n m : Int} {g r : Value} (ha : apply O P true n f vs = .Ok g) (ha' : apply O P true m g vs' = .Ok r) :
    Typed O P env r B :=
  typed_apply hO (typed_apply hO h hvs ha) hvs' ha'

end Inox.Lowered
