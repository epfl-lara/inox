/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Held
public import Inox.Joined.LetVals
public import Inox.Joined.SimpSame
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The class of a lambda with lets around it

The function value of a lambda with lets around it is of the class of the closure of the lambda whose body
has the lets (`letsFn_csame`): where the lets have values, they have the same ones in every application.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.AnswerMono

variable {O : Oracle} {P : Program}

/-- What an expression evaluates to, it evaluates to in each of the worlds of the oracle. -/
theorem eval_world [ByResults] (hO : O.Sound) (hD : Decides O P) (hA : O.Answered) {W : Oracle}
    (hW : World O P W) {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval O P true n env e = .Ok v) : eval W P true n env e = .Ok v := by
  rcases hW with rfl | ⟨-, qa, hqa, rfl⟩
  · exact h
  · have h1 := feval_of_eval hO hD h
    rw [feval_eq_asmC] at h1
    rw [← Inox.QEquiv.eval_with_eq]
    exact (eval_mono hO (Inox.Truth.ansLe_asmC hO hA hqa) (Int.le_refl _) e env).ok h1

/-- Applications with any answers are those of the evaluator of the proofs with the assignment of the
answers. -/
theorem apply_withAnswers_eq (qa : Question → Bool) (n : Int) (f : Value) (xs : List Value) :
    apply (O.withAnswers qa) P true n f xs = fapplyA (answerAsm qa P) noGraph O P n f xs := by
  cases f with
  | ClosureV ps b env =>
    obtain ⟨tys, vars⟩ := env
    rw [apply, fapplyA_closure]
    split
    · rfl
    · cases bind_all (param_ids ps) xs with
      | Ok bx => exact eval_withAnswers_eq qa _ _ _
      | _ => rfl
  | _ => simp [apply, fapplyA, noGraph]

variable [Inox.Bridge.FunTyping] [ByResults]

/-- **The function value of a lambda with lets around it is of the class of the closure of the lambda whose
body has the lets** (`ResOk`). -/
theorem letsFn_csame (hO : O.Sound) (hD : Decides O P) [KeepsAdmitted O P] (hTW : O.TypingWF P)
    {Ts : List Ty} {U : Ty} (hU : ResOk O P Ts U) {ds : List (Id × Expr)} {ps : List Param} {b : Expr}
    {vs : List Binding} (hds : letsIn ps ds = true)
    (h1 : SelfT O P (.FunctionType Ts U) (letsFn O P ds ps b vs))
    (h2 : TCV O P (.FunctionType Ts U) (.ClosureV ps (Inox.Lowered.letsE ds b)
      (capture (.Env [] vs) (.Lambda ps (Inox.Lowered.letsE ds b))))) :
    CSame O P (.FunctionType Ts U) (letsFn O P ds ps b vs) (.ClosureV ps (Inox.Lowered.letsE ds b)
      (capture (.Env [] vs) (.Lambda ps (Inox.Lowered.letsE ds b)))) := by
  by_cases hx : ∃ v n, eval O P true n (.Env [] vs) (Inox.Lowered.letsE ds (.Lambda ps b)) = .Ok v
  swap
  · rw [letsFn_none hx] at h1 ⊢
    exact .step ⟨h1, h1, .inr (Inox.Equivalent.eqv_refl _)⟩
  obtain ⟨v, k, hv⟩ := hx
  rw [letsFn_eq hO hv] at h1 ⊢
  refine csame_of_ev_results hO hTW hU h1 h2 (fun {W} w {n xs r} hx hr => ?_) fun {W} w {n xs r} hx hr => ?_
  all_goals
    have hw := eval_world hO hD hTW.toAnswered w hv
    obtain ⟨qa, rfl⟩ := world_answers w
    have hA := answerAsm_local (P := P) qa
    rw [eval_withAnswers_eq] at hw
    rw [apply_withAnswers_eq] at hr
    simp only [apply_withAnswers_eq]
  · obtain ⟨m, hm⟩ := lets_applyA hA hO hds hw hr
    refine ⟨m, r, ?_, Inox.Equivalent.eqv_refl _⟩
    rw [Inox.FLocal.fapply_capture hA]
    exact hm
  · rw [Inox.FLocal.fapply_capture hA] at hr
    exact ⟨n, r, apply_letsA hA hO hds hw hr, Inox.Equivalent.eqv_refl _⟩

end Inox.Joined
