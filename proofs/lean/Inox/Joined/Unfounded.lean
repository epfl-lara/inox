/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# A typing question that isn't well-founded, whatever the program

No program has every typing question well-founded, at any environment, value and type
(`not_all_typing_wf`), which is why `Oracle.TypingWF P` asks it only of the questions the oracle
answers `true`: a refinement can apply a
closure of its environment that gives a proposition which reads as itself. With `R` the closure
`fun y => ¬ y(y)`, the predicate `y(y)` evaluates, where `y` is `R`, to the proposition `¬ y(y)`
of the same environment, which holds when `y(y)` fails, which it does when `¬ y(y)` fails, which
it does when `y(y)` holds, which it does when `¬ y(y)` holds. The questions of this cycle consult
one another and no other (`cycle_not_det`), so none is determined, and neither is the typing of
`0` at the refinement of the integers by `y(y)`, which consults the first of them.
-/

namespace Inox.Semantics

variable {O : Oracle}

/-- Questions each of whose definition is the answer of another of them are never determined. -/
theorem cycle_not_det {S : Question → Prop}
    (h : ∀ q, S q → ∃ r, S r ∧ ∀ qa, O.rhsWith qa q = qa r) :
    ∀ {q : Question} {β : Bool}, S q → ¬ O.Det q β := by
  intro q β hq hd
  refine Oracle.Det.induct (fun q _ => ¬ S q) (fun q β ⟨E, hE, hf, hs⟩ hq => ?_) hd hq
  obtain ⟨r, hr, hrhs⟩ := h q hq
  open Classical in
  let qa : Bool → Question → Bool := fun b r' =>
    if r' = r then b else if h : ∃ γ, E r' γ then h.choose else false
  have hc : ∀ b, ∀ r' γ, E r' γ → qa b r' = γ := by
    intro b r' γ he
    have hne : r' ≠ r := fun e => hE r' γ he (e ▸ hr)
    have hex : ∃ γ, E r' γ := ⟨γ, he⟩
    simp only [qa, hne, ite_false, hex]
    exact hf _ _ _ hex.choose_spec he
  have h1 := hs (qa true) (hc true)
  have h2 := hs (qa false) (hc false)
  rw [hrhs] at h1 h2
  simp only [qa, ite_true] at h1 h2
  exact Bool.false_ne_true (h2.trans h1.symm)

namespace Unfounded

/-- The parameter of the closure. -/
def y : Id := "y"
/-- `y(y)`. -/
def A : Expr := .Application (.Variable y) [.Variable y]
/-- `¬ y(y)`. -/
def L : Expr := .PropNot A
/-- `fun y => ¬ y(y)`. -/
def R : Value := .ClosureV [.Param y .UnitType] L (.Env [] [])
/-- `y` is `R`. -/
def e0 : Env := .Env [] [.Binding y R]

/-- In an environment where `y` is `R`, `y(y)` evaluates, with some fuel, to `¬ y(y)` where `y`
is `R`. -/
theorem eval_A {P : Program} {tys : List TypeBinding} {vs : List Binding}
    (hy : lookup_var vs y = .Ok R) (fuel : Int) (v : Value) :
    eval O P true fuel (.Env tys vs) A = .Ok v ↔ 0 < fuel ∧ v = .PropV L e0 := by
  rw [A, eval]
  simp only [eval, env_vars, hy, eval_list]
  rw [R, apply]
  by_cases h : fuel ≤ 0
  · simp only [h, dite_true]
    constructor
    · intro e; cases e
    · intro ⟨h', _⟩; omega
  · simp [h, param_ids, bind_all, L, eval, append_env, e0, eq_comm]
    constructor
    · intro e; exact ⟨by omega, e⟩
    · intro ⟨_, e⟩; exact e

/-- In an environment where `y` is `R`, `y(y)` evaluates, with some fuel, to `¬ y(y)` where `y`
is `R`. -/
theorem eval_with_A (qa : Question → Bool) {P : Program} {tys : List TypeBinding} {vs : List Binding}
    (hy : lookup_var vs y = .Ok R) (fuel : Int) (v : Value) :
    eval_with O qa P true fuel (.Env tys vs) A = .Ok v ↔ 0 < fuel ∧ v = .PropV L e0 := by
  rw [A, eval_with]
  simp only [eval_with, env_vars, hy, eval_list_with]
  rw [R, apply_with]
  by_cases h : fuel ≤ 0
  · simp only [h, dite_true]
    constructor
    · intro e; cases e
    · intro ⟨h', _⟩; omega
  · simp [h, param_ids, bind_all, L, eval_with, append_env, e0, eq_comm]
    constructor
    · intro e; exact ⟨by omega, e⟩
    · intro ⟨_, e⟩; exact e

theorem holds_A {P : Program} {tys : List TypeBinding} {vs : List Binding}
    (hy : lookup_var vs y = .Ok R) (qa : Question → Bool) :
    O.rhsWith qa (.holds P (.Env tys vs) A) = qa (.prop_holds P e0 L) := by
  simp only [Oracle.rhsWith]
  cases hq : qa (.prop_holds P e0 L)
  · simp only [decide_eq_false_iff_not, not_exists, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro fuel v he
    obtain ⟨-, rfl⟩ := (eval_with_A qa hy fuel v).1 he
    simp [value_holds_with, hq]
  · simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨1, .PropV L e0, (eval_with_A qa hy 1 _).2 ⟨by omega, rfl⟩, by simp [value_holds_with, hq]⟩

theorem fails_A {P : Program} {tys : List TypeBinding} {vs : List Binding}
    (hy : lookup_var vs y = .Ok R) (qa : Question → Bool) :
    O.rhsWith qa (.fails P (.Env tys vs) A) = qa (.prop_fails P e0 L) := by
  simp only [Oracle.rhsWith]
  cases hq : qa (.prop_fails P e0 L)
  · simp only [decide_eq_false_iff_not, not_exists, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro fuel v he
    obtain ⟨-, rfl⟩ := (eval_with_A qa hy fuel v).1 he
    simp [value_fails_with, hq]
  · simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨1, .PropV L e0, (eval_with_A qa hy 1 _).2 ⟨by omega, rfl⟩, by simp [value_fails_with, hq]⟩

theorem lookup_e0 : lookup_var (env_vars e0) y = .Ok R := by
  simp [e0, env_vars, lookup_var]

/-- `¬ y(y)` captures all of `e0`. -/
theorem capture_e0 : capture e0 L = e0 := by
  simp [e0, L, A, capture, trim_vars, sort_bindings, insert_binding, occurs_free, occurs_free_exprs, mem_id]

/-- The four questions of the cycle. -/
def Cyc (P : Program) (q : Question) : Prop :=
  q = .prop_holds P e0 L ∨ q = .fails P e0 A ∨ q = .prop_fails P e0 L ∨ q = .holds P e0 A

theorem cyc_step (P : Program) :
    ∀ q, Cyc P q → ∃ r, Cyc P r ∧ ∀ qa, O.rhsWith qa q = qa r := by
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨_, .inr (.inl rfl), fun qa => by simp only [Oracle.rhsWith, capture_e0]; simp [L]⟩
  · exact ⟨_, .inr (.inr (.inl rfl)), fun qa => by
      rw [e0]; exact fails_A (by simpa [e0, env_vars] using lookup_e0) qa⟩
  · exact ⟨_, .inr (.inr (.inr rfl)), fun qa => by simp only [Oracle.rhsWith, capture_e0]; simp [L]⟩
  · exact ⟨_, .inl rfl, fun qa => by
      rw [e0]; exact holds_A (by simpa [e0, env_vars] using lookup_e0) qa⟩

end Unfounded

open Unfounded in
/-- No program has all its typing questions well-founded: that of `0` at the refinement of the
integers by `y(y)`, where `y` is `fun y => ¬ y(y)`, isn't. -/
theorem not_all_typing_wf (hO : O.Sound) (P : Program) :
    ¬ ∀ env v T, O.WF (.has_type P env v T) := by
  intro hT
  let x : Id := "x"
  have hw := hT e0 (.IntV 0) (.RefinementType x .IntegerType A)
  have hi : O.has_type P e0 (.IntV 0) .IntegerType = true := by
    rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl
  have hwh := hO.wf_refinement_holds' hw hi
  have hx : lookup_var (.Binding x (.IntV 0) :: [.Binding y R]) y = .Ok R := by
    simp [lookup_var, x, y]
  have hw1 : O.WF (.prop_holds P e0 L) := by
    refine hO.wf_sub hwh _ ?_
    rw [show env_bind e0 x (.IntV 0) = .Env [] (.Binding x (.IntV 0) :: [.Binding y R]) from rfl,
      holds_A hx, holds_A hx]
    simp
  obtain ⟨β, hd⟩ := hw1
  exact cycle_not_det (cyc_step P) (.inl rfl) hd

end Inox.Semantics

