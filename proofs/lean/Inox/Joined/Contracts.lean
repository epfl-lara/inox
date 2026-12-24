/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.TypingClass
public import Inox.QEquiv
public import Inox.Local
public import Inox.MonoAll
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The contracts of the functions of the input

The input assumes that the contracts of its functions hold (`InputRead.ContractsHold`): at arguments
of the types of the parameters, a value of the body is of the type of the result, refinements
included. The body of a function in the program then checks the refinements of its value
(`postBody`): these checks give the value of the body itself where it has one (`eval_of_postBody`),
and pass where the value is of the refined type (`eval_postBody`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- An expression that holds in the semantics is an assumption that holds. -/
theorem assumption_of_holds {O : Oracle} {P : Program} (hTW : O.TypingWF P) {Q : Program} {env : Env}
    {q : Expr} (h : O.holds Q env q = true) : O.assumption_holds Q (capture env q) q = true :=
  hTW.answer_of_step (q := .assumption_holds Q (capture env q) q) fun qa hqa => by
    have h1 := (hTW.true_detC (.holds Q env q) (by simp [Question.IsExt]) h).rhs hqa
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h1 ⊢
    obtain ⟨n, v, he, hv⟩ := h1
    refine ⟨[], capture env q, q, n, v, ?_, ?_, hv⟩
    · simp [equiv_chain, Inox.Equivalent.eqv_refl_k _ _ (Nat.lt_succ_self _)]
    · rw [Inox.Local.eval_with_capture (fun _ h => h)]; exact he

/-- The predicate is an operation whose values are Booleans, and not propositions. -/
def boolOp : Expr → Bool
  | .BooleanLiteral _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _
  | .Equals _ _ | .Not _ | .And _ | .Or _ | .Implies _ _ | .ElementOfSet _ _ | .SubsetOf _ _
  | .IsConstructor _ _ => true
  | _ => false

theorem eval_and_boolV {O : Oracle} {P : Program} {n : Int} {env : Env} : ∀ {es : List Expr}
    {v : Value}, eval_and O P true n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_and] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, v, h => by
    rw [eval_and] at h
    repeat' (first | (cases h; exact ⟨_, rfl⟩) | exact eval_and_boolV h | cases h | split at h)

theorem eval_or_boolV {O : Oracle} {P : Program} {n : Int} {env : Env} : ∀ {es : List Expr}
    {v : Value}, eval_or O P true n env es = .Ok v → ∃ b, v = .BoolV b
  | [], v, h => by rw [eval_or] at h; cases h; exact ⟨_, rfl⟩
  | _ :: es, v, h => by
    rw [eval_or] at h
    repeat' (first | (cases h; exact ⟨_, rfl⟩) | exact eval_or_boolV h | cases h | split at h)

theorem boolOp_val {O : Oracle} {P : Program} {n : Int} {env : Env} {q : Expr} {v : Value}
    (hq : boolOp q = true) (h : eval O P true n env q = .Ok v) : ∃ b, v = .BoolV b := by
  cases q <;> simp only [boolOp, reduceCtorEq] at hq <;> rw [eval] at h <;>
    repeat' (first
      | (cases h; exact ⟨_, rfl⟩) | exact eval_and_boolV h | exact eval_or_boolV h | cases h
      | split at h)

/-- The checks of `postBody U` are of propositions, or of predicates whose values are Booleans, where
the variables of the refinements have the value `v`. -/
def BoolPosts (O : Oracle) (P : Program) (env : Env) (v : Value) : Ty → Prop
  | .RefinementType y T q => (Inox.Input.isProp q = true ∨
      ∀ k w, eval O P true k (env_bind env y v) q = .Ok w → ∃ b, w = .BoolV b) ∧
      BoolPosts O P env v T
  | _ => True

variable {O : Oracle} {P : Program}

/-- The value of a body that checks its refinements is that of the body. -/
theorem eval_of_postBody {n : Int} {env : Env} {b : Expr} {U : Ty} {v : Value}
    (h : eval O P true n env (postBody U b) = .Ok v) : eval O P true n env b = .Ok v := by
  induction U, b using postBody.induct with
  | case1 y T q b' ih =>
    rw [postBody, eval] at h
    split at h
    · next w hw =>
      have hv : v = w := by
        have hx : eval O P true n (env_bind env y w) (.Variable y) = .Ok v := by
          split at h
          · rw [eval] at h
            simp only [dite_true] at h
            split at h
            · exact h
            · split at h <;> cases h
          · rw [eval] at h
            split at h
            · split at h
              · exact h
              · cases h
            · cases h
            · cases h
        cases env
        rw [eval] at hx
        simpa [env_bind, env_vars, lookup_var] using hx.symm
      subst hv
      exact ih hw
    · cases h
    · cases h
  | case2 U b' hU =>
    cases U <;> first | exact h | exact absurd rfl (hU _ _ _)

/-- A body whose value is of the type `U` has this value with the checks of the refinements of `U`. -/
theorem eval_postBody (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {env : Env} {b : Expr}
    {n : Int} {v : Value} (hb : eval O P true n env b = .Ok v) {U : Ty}
    (hU : BoolPosts O P env v U) (h : O.has_type P env v U = true) : ∃ m, eval O P true m env (postBody U b) = .Ok v := by
  induction U, b using postBody.induct with
  | case1 y T q b' ih =>
    simp only [BoolPosts] at hU
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type P env v (.RefinementType y T q)) h)] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨m, hm⟩ := ih hb hU.2 h.1
    have hx : ∀ k, eval O P true k (env_bind env y v) (.Variable y) = .Ok v := fun k => by
      cases env
      rw [eval]
      simp [env_bind, env_vars, lookup_var]
    by_cases hp : Inox.Input.isProp q = true
    · refine ⟨m, ?_⟩
      rw [postBody, eval, hm]
      simp only [hp, ite_true]
      rw [eval]
      simp only [dite_true, assumption_of_holds hTW h.2, hx]
    · have hh := h.2
      rw [(hTW.so hO).holds _ _ _ (hTW.wf (q := .holds P (env_bind env y v) q) h.2)] at hh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
      obtain ⟨k, w, hw, hwh⟩ := hh
      obtain ⟨c, rfl⟩ := hU.1.resolve_left hp _ _ hw
      have hc : c = true := by simpa [value_holds] using hwh
      subst hc
      refine ⟨max m k, ?_⟩
      rw [postBody, eval, (eval_mono_all hO (Int.le_max_left m k) _ _).ok hm]
      simp only [hp, Bool.false_eq_true, ite_false]
      rw [eval, eval_bool, (eval_mono_all hO (Int.le_max_right m k) _ _).ok hw]
      simp only [dite_true, hx]
  | case2 U b' hU' =>
    exact ⟨n, by cases U <;> first | exact hb | exact absurd rfl (hU' _ _ _)⟩

end Inox.Joined
