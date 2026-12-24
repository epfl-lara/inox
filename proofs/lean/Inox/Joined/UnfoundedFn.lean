/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Unfounded
import all Inox.Semantics

@[expose] public section

/-!
# A closure whose termination isn't well-founded

A function of the program can define a proposition that reads as its own negation:
`def F(): Prop = ¬F()`. The four questions of whether `F()` and `¬F()` hold or fail consult one
another and no other (`cycle_not_det`), so none is determined, and neither is the assumption of
`F()` (`not_det_of_flip`): it holds exactly where `¬F()` does. Its closure
`(u: Unit) => assume(F()) 0`, the value of the lambda of `G` below, then has a value exactly where
the assumption holds, so where functions are total, whether it terminates on the values of `Unit`
isn't determined either (`not_wf_terminates`), at any environment and whatever the oracle.

`Inox/Joined/TypesDetCex.lean` concludes that no oracle that admits this closure, as
`Oracle.TypingWF` asks of every closure, makes the questions of the types of the closures that it
admits determined (`TypesDet`).
-/

namespace Inox.Semantics

variable {O : Oracle}

open Classical in
/-- The answers `qa` with the answers of the questions of `S` set to `b`. -/
noncomputable def setOn (S : Question → Prop) (b : Bool) (qa : Question → Bool) (r : Question) : Bool :=
  if S r then b else qa r

theorem setOn_of {S : Question → Prop} {b : Bool} {qa : Question → Bool} {r : Question} (h : S r) :
    setOn S b qa r = b := by simp [setOn, h]

theorem setOn_not {S : Question → Prop} {b : Bool} {qa : Question → Bool} {r : Question}
    (h : ¬S r) : setOn S b qa r = qa r := by simp [setOn, h]

/-- A question whose definition, with answers that agree with determination, changes where the
answers of undetermined questions `S` do is not determined: the questions that determine it are
determined, so they aren't of `S`. -/
theorem not_det_of_flip {S : Question → Prop} (hS : ∀ r γ, S r → ¬O.Det r γ) {q : Question}
    (h : ∀ qa, O.Consistent qa →
      O.rhsWith (setOn S true qa) q ≠ O.rhsWith (setOn S false qa) q) {β : Bool} :
    ¬O.Det q β := by
  intro hd
  obtain ⟨E, hE, _, hs⟩ := hd.unfold
  have hc : ∀ b, ∀ r γ, E r γ → setOn S b O.detAnswer r = γ := fun b r γ e => by
    rw [setOn_not fun hr => hS r γ hr (hE r γ e)]
    exact Oracle.detAnswer_eq (hE r γ e)
  exact h _ Oracle.consistent_detAnswer ((hs _ (hc true)).trans (hs _ (hc false)).symm)

namespace UnfoundedFn

/-- The function whose body is its own negation. -/
def F : Id := "F"
/-- `F()`. -/
def A : Expr := .FunctionInvocation F [] []
/-- `¬F()`. -/
def L : Expr := .PropNot A
/-- The parameter of the closure. -/
def u : Id := "u"
/-- `assume(F()) 0`. -/
def body : Expr := .PropAssume A (.IntegerLiteral 0)
/-- `(u: Unit) => assume(F()) 0`. -/
def lam : Expr := .Lambda [.Param u .UnitType] body
/-- The program of `def F(): Prop = ¬F()` and `def G(): Unit => Int = (u: Unit) => assume(F()) 0`,
where functions are total. -/
def P0 : Program :=
  .Program [.FunDef F [] [] [] .PropType L,
    .FunDef "G" [] [] [] (.FunctionType [.UnitType] .IntegerType) lam] [] [] []
    .NoFunctionEquality .TotalFunctions
/-- The closure of `lam`, the value of `G()`. -/
def f0 : Value := .ClosureV [.Param u .UnitType] body (.Env [] [])
/-- The empty environment. -/
def e0 : Env := .Env [] []

theorem capture_L (tys : List TypeBinding) : capture (.Env tys []) L = .Env tys [] := by
  simp [capture, trim_vars, sort_bindings]

/-- `F()` evaluates, with some fuel and in any environment, to `¬F()` in the empty
environment. -/
theorem eval_with_A (qa : Question → Bool) (env : Env) (fuel : Int) (v : Value) :
    eval_with O qa P0 true fuel env A = .Ok v ↔ 0 < fuel ∧ v = .PropV L e0 := by
  obtain ⟨tys, vs⟩ := env
  rw [A, eval_with]
  simp only [eval_list_with]
  rw [call_with]
  by_cases h : fuel ≤ 0
  · simp only [h, dite_true, reduceCtorEq, false_iff, not_and]
    intro h'; omega
  · simp only [h, dite_false]
    simp [P0, lookup_fun, F, bind_all, bind_types, L, eval_with, capture, trim_vars,
      sort_bindings, e0, eq_comm]
    omega

theorem holds_A (qa : Question → Bool) (env : Env) :
    O.rhsWith qa (.holds P0 env A) = qa (.prop_holds P0 e0 L) := by
  simp only [Oracle.rhsWith]
  cases hq : qa (.prop_holds P0 e0 L)
  · simp only [decide_eq_false_iff_not, not_exists, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro fuel v he
    obtain ⟨-, rfl⟩ := (eval_with_A qa env fuel v).1 he
    simp [value_holds_with, hq]
  · simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨1, .PropV L e0, (eval_with_A qa env 1 _).2 ⟨by omega, rfl⟩, by simp [value_holds_with, hq]⟩

theorem fails_A (qa : Question → Bool) (env : Env) :
    O.rhsWith qa (.fails P0 env A) = qa (.prop_fails P0 e0 L) := by
  simp only [Oracle.rhsWith]
  cases hq : qa (.prop_fails P0 e0 L)
  · simp only [decide_eq_false_iff_not, not_exists, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro fuel v he
    obtain ⟨-, rfl⟩ := (eval_with_A qa env fuel v).1 he
    simp [value_fails_with, hq]
  · simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨1, .PropV L e0, (eval_with_A qa env 1 _).2 ⟨by omega, rfl⟩, by simp [value_fails_with, hq]⟩

/-- The four questions of the cycle. -/
def Cyc (q : Question) : Prop :=
  q = .prop_holds P0 e0 L ∨ q = .fails P0 e0 A ∨ q = .prop_fails P0 e0 L ∨ q = .holds P0 e0 A

theorem cyc_step : ∀ q, Cyc q → ∃ r, Cyc r ∧ ∀ qa, O.rhsWith qa q = qa r := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨_, .inr (.inl rfl), fun qa => by
      simp only [Oracle.rhsWith, e0, capture_L]; simp [L]⟩
  · exact ⟨_, .inr (.inr (.inl rfl)), fun qa => fails_A qa _⟩
  · exact ⟨_, .inr (.inr (.inr rfl)), fun qa => by
      simp only [Oracle.rhsWith, e0, capture_L]; simp [L]⟩
  · exact ⟨_, .inl rfl, fun qa => holds_A qa _⟩

theorem cyc_not_det : ∀ r γ, Cyc r → ¬O.Det r γ := fun _ _ hr => cycle_not_det cyc_step hr

/-! ## The assumption of `F()` -/

theorem pair_A {tys1 tys2 : List TypeBinding} {rho : List IdPair} {e : Expr}
    {ps : List IdPair} (h : pair_expr tys1 tys2 rho A e = some ps) : e = A := by
  cases e <;> simp only [A, pair_expr, reduceCtorEq] at h
  rename_i g tps args
  cases tps <;> cases args <;> simp only [pair_types, pair_exprs, join_pairs, pairs_if] at h <;>
    by_cases hg : F = g <;> simp [hg] at h
  subst hg; rfl

theorem pair_A' {tys1 tys2 : List TypeBinding} {rho : List IdPair} {e : Expr}
    {ps : List IdPair} (h : pair_expr tys1 tys2 rho e A = some ps) : e = A := by
  cases e <;> simp only [A, pair_expr, reduceCtorEq] at h
  rename_i g tps args
  cases tps <;> cases args <;> simp only [pair_types, pair_exprs, join_pairs, pairs_if] at h <;>
    by_cases hg : g = F <;> simp [hg] at h
  subst hg; rfl

/-- A value equivalent to a proposition `F()`, either way, is a proposition `F()`. -/
theorem equiv_A {env : Env} {w : Value}
    (h : equiv_value (.PropV A env) w = true ∨ equiv_value w (.PropV A env) = true) :
    ∃ env', w = .PropV A env' := by
  obtain ⟨tys, vs⟩ := env
  rcases h with h | h
  · cases w with
    | PropV e env' =>
      obtain ⟨tys', vs'⟩ := env'
      unfold equiv_value at h
      simp only at h
      split at h
      · rename_i ps hp; exact ⟨_, by rw [pair_A hp]⟩
      · cases h
    | _ => simp [equiv_value] at h
  · cases w with
    | PropV e env' =>
      obtain ⟨tys', vs'⟩ := env'
      unfold equiv_value at h
      simp only at h
      split at h
      · rename_i ps hp; exact ⟨_, by rw [pair_A' hp]⟩
      · cases h
    | ClosureV ps b env' =>
      obtain ⟨tys', vs'⟩ := env'
      simp [equiv_value] at h
    | _ => simp [equiv_value] at h

theorem chain_A : ∀ {vs : List Value} {env : Env} {w : Value},
    equiv_chain (.PropV A env) vs w = true → ∃ env', w = .PropV A env'
  | [], _, _, h => by
    simp only [equiv_chain, Bool.or_eq_true] at h
    exact equiv_A h
  | v :: rest, _, _, h => by
    simp only [equiv_chain, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨env', rfl⟩ := equiv_A h.1
    exact chain_A h.2

/-- The questions of the assumption of `F()` that the closure asks. -/
def Asm (q : Question) : Prop := q = .assumption_holds P0 e0 A

theorem asm_rhs (qa : Question → Bool) :
    O.rhsWith qa (.assumption_holds P0 e0 A) = qa (.prop_holds P0 e0 L) := by
  simp only [Oracle.rhsWith]
  cases hq : qa (.prop_holds P0 e0 L)
  · simp only [decide_eq_false_iff_not, not_exists, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro vs env2 q fuel v hc he
    obtain ⟨env', hw⟩ := chain_A hc
    cases hw
    obtain ⟨-, rfl⟩ := (eval_with_A qa env2 fuel v).1 he
    simp [value_holds_with, hq]
  · simp only [decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨[], e0, A, 1, .PropV L e0, ?_, (eval_with_A qa e0 1 _).2 ⟨by omega, rfl⟩,
      by simp [value_holds_with, hq]⟩
    simp only [equiv_chain, Bool.or_eq_true]
    left
    simp [equiv_value, e0, A, pair_expr, pair_types, pair_exprs, join_pairs, pairs_if,
      equiv_captures]

theorem asm_not_det : ∀ r γ, Asm r → ¬O.Det r γ := by
  rintro r γ rfl
  refine not_det_of_flip cyc_not_det fun qa _ => ?_
  rw [asm_rhs, asm_rhs, setOn_of (.inl rfl), setOn_of (.inl rfl)]
  decide

/-! ## The termination of the closure -/

/-- The closure applied to one value evaluates its body, which has a value where the assumption
holds. -/
theorem apply_f0 (qa : Question → Bool) (fuel : Int) (w : Value) (r : Value) :
    apply_with O qa P0 true fuel f0 [w] = .Ok r ↔
      0 < fuel ∧ qa (.assumption_holds P0 e0 A) = true ∧ r = .IntV 0 := by
  rw [f0, apply_with]
  by_cases h : fuel ≤ 0
  · simp only [h, dite_true, reduceCtorEq, false_iff, not_and]
    intro h'; omega
  · have hc : capture (Env.Env [] (append_env [.Binding u w] [])) A = e0 := by
      simp [capture, trim_vars, append_env, occurs_free, occurs_free_exprs, occurs_free_types,
        A, u, e0, sort_bindings]
    simp only [h, dite_false, param_ids, bind_all, body, eval_with, hc]
    have h0 : 0 < fuel := by omega
    by_cases ha : qa (.assumption_holds P0 e0 A) = true
    · simp [ha, h0, eq_comm]
    · simp only [ha, dite_false, Bool.false_eq_true, false_and, and_false, iff_false]
      by_cases hf : qa (.assumption_fails P0 e0 A) = true <;> simp [hf]

theorem apply_f0_len (qa : Question → Bool) (fuel : Int) {vs : List Value} (hv : vs.length ≠ 1)
    (r : Value) : apply_with O qa P0 true fuel f0 vs ≠ .Ok r := by
  rw [f0, apply_with]
  split
  · simp
  · match vs, hv with
    | [], _ => simp [param_ids, bind_all]
    | _ :: _ :: _, _ => simp [param_ids, bind_all]

/-- The typing of values at `Unit`, as determination gives it. -/
theorem det_has_type_unit (P : Program) (env : Env) (w : Value) :
    O.Det (.has_type P env w .UnitType) (prim_has_type w .UnitType) :=
  Oracle.Det.closed ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
    fun qa _ => by simp only [Oracle.rhsWith]⟩

theorem det_have_types_nil (P : Program) (env : Env) (vs : List Value) :
    O.Det (.have_types P env vs []) (vs.isEmpty) :=
  Oracle.Det.closed ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
    fun qa _ => by cases vs <;> simp [Oracle.rhsWith]⟩

/-- Lists of other than one value aren't of the types `[Unit]`. -/
theorem det_have_types_len (P : Program) (env : Env) {vs : List Value} (hv : vs.length ≠ 1) :
    O.Det (.have_types P env vs [.UnitType]) false := by
  match vs, hv with
  | [], _ =>
    exact Oracle.Det.closed ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
      fun qa _ => by simp [Oracle.rhsWith]⟩
  | w :: w' :: rest, _ =>
    refine Oracle.Det.closed ⟨fun r γ => r = .have_types P env (w' :: rest) [] ∧ γ = false,
      fun r γ ⟨hr, hγ⟩ => hr ▸ hγ ▸ det_have_types_nil P env (w' :: rest),
      fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h1.trans h2.symm, fun qa hqa => ?_⟩
    simp [Oracle.rhsWith, hqa _ _ ⟨rfl, rfl⟩]

theorem det_have_types_unit (P : Program) (env : Env) :
    O.Det (.have_types P env [.UnitV] [.UnitType]) true := by
  refine Oracle.Det.closed ⟨fun r γ => (r = .has_type P env .UnitV .UnitType ∧ γ = true) ∨
      (r = .have_types P env [] [] ∧ γ = true), fun r γ h => ?_, fun r β β' h1 h2 => ?_,
    fun qa hqa => ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact det_has_type_unit P env .UnitV
    · exact det_have_types_nil P env []
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rfl
  · simp [Oracle.rhsWith, hqa _ _ (.inl ⟨rfl, rfl⟩), hqa _ _ (.inr ⟨rfl, rfl⟩)]

open Classical in
theorem terminates_rhs (qa : Question → Bool) (env : Env) (f : Value) (ts : List Ty) :
    O.rhsWith qa (.function_terminates P0 env f ts) = decide (∀ vs : List Value,
      (!(qa (.have_types P0 env vs ts)) ||
        decide (∃ (fuel : Int) (r : Value), decide (apply_with O qa P0 true fuel f vs = .Ok r) = true))
        = true) := rfl

open Classical in
/-- Where functions are total, whether the closure `(u: Unit) => assume(F()) 0` terminates on the
values of `Unit` isn't determined, in any environment and whatever the oracle. -/
theorem not_wf_terminates (env : Env) : ¬O.WF (.function_terminates P0 env f0 [.UnitType]) := by
  rintro ⟨β, hd⟩
  refine not_det_of_flip asm_not_det (fun qa hqa => ?_) hd
  have hu := hqa _ _ (det_have_types_unit (O := O) P0 env)
  have hl : ∀ vs : List Value, vs.length ≠ 1 → qa (.have_types P0 env vs [.UnitType]) = false :=
    fun vs hv => hqa _ _ (det_have_types_len P0 env hv)
  have ht : O.rhsWith (setOn Asm true qa) (.function_terminates P0 env f0 [.UnitType]) = true := by
    rw [terminates_rhs, decide_eq_true_iff]
    intro vs
    by_cases hv : vs.length = 1
    · match vs, hv with
      | [w], _ =>
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        right
        exact ⟨1, .IntV 0, (apply_f0 _ 1 w _).2 ⟨by omega, setOn_of (show Asm (.assumption_holds P0 e0 A) from rfl), rfl⟩⟩
    · rw [setOn_not (show ¬Asm _ by simp [Asm]), hl vs hv]; rfl
  have hf : O.rhsWith (setOn Asm false qa) (.function_terminates P0 env f0 [.UnitType]) = false := by
    rw [terminates_rhs, decide_eq_false_iff_not, Classical.not_forall]
    refine ⟨[.UnitV], ?_⟩
    rw [setOn_not (show ¬Asm _ by simp [Asm]), hu]
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, not_exists]
    intro fuel r ha
    have := ((apply_f0 _ fuel _ r).1 ha).2.1
    rw [setOn_of (show Asm (.assumption_holds P0 e0 A) from rfl)] at this
    cases this
  rw [ht, hf]
  decide

end UnfoundedFn

end Inox.Semantics
