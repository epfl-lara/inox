/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEq
public import Inox.FLocal
public import Inox.QEquiv
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The evaluator of the proofs with any answers

Evaluation with any answers to the questions of the oracle is the evaluator of the proofs with the
assignment that these answers give (`eval_withAnswers_eq`). What the proofs show of expressions with
every assignment that reads only what the assumptions capture (`answerAsm_local`), such as that a step
of the simplifier keeps the results, thus holds with every answer to the assumptions that aren't
determined.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

/-- Answers that guarded evaluation in `P` can't tell apart: it asks whether an assumption fails only
where it doesn't hold. -/
def AgreeFirst (P : Program) (qa qa' : Question → Bool) : Prop :=
  (∀ env p, qa (.assumption_holds P (capture env p) p) = qa' (.assumption_holds P (capture env p) p)) ∧
    ∀ env p, qa (.assumption_holds P (capture env p) p) = false →
      qa (.assumption_fails P (capture env p) p) = qa' (.assumption_fails P (capture env p) p)

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n : Int}

/-- Building a value reads the answers as an assumption of its invariant, where it is a proposition. -/
theorem construct_with_first (hg : AgreeFirst P qa qa')
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O qa P g n env c tps vs = construct_with O qa' P g n env c tps vs := by
  have key : ∀ (penv : Env) (t : Expr) (x y z : Result Value),
      (if _h : qa (.assumption_holds P (capture penv t) t) = true then x else
        if _h : qa (.assumption_fails P (capture penv t) t) = true then y else z) =
      (if _h : qa' (.assumption_holds P (capture penv t) t) = true then x else
        if _h : qa' (.assumption_fails P (capture penv t) t) = true then y else z) := by
    intro penv t x y z
    rw [← hg.1 penv t]
    by_cases h : qa (.assumption_holds P (capture penv t) t) = true
    · simp only [h, dite_true]
    · rw [hg.2 penv t (by simpa using h)]
  rw [construct_with, construct_with]
  simp only [call_with_congr hpred]
  cases P
  simp only [key]

/-- One step of the induction on the fuel. -/
theorem eval_with_first_step (hg : AgreeFirst P qa qa')
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e) :
    ∀ e env, eval_with O qa P g n env e = eval_with O qa' P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es := fun es hes =>
      eval_list_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O qa P g n env es = eval_and_with O qa' P g n env es := fun es hes =>
      eval_and_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O qa P g n env es = eval_or_with O qa' P g n env es := fun es hes =>
      eval_or_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
          (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O qa P g n env acc es = eval_bag_entries_with O qa' P g n env acc es := fun es hes =>
      eval_bag_entries_with_congr es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O qa P g n env acc es = eval_map_entries_with O qa' P g n env acc es := fun es hes =>
      eval_map_entries_with_congr es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e :=
      fun e he => eval_bool_with_congr (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O qa P g n env e = eval_int_with O qa' P g n env e :=
      fun e he => eval_int_with_congr (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O qa P g n env e = eval_rm_with O qa' P g n env e :=
      fun e he => eval_rm_with_congr (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O qa P g n env e = eval_string_with O qa' P g n env e :=
      fun e he => eval_string_with_congr (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O qa P g n env e = eval_set_with O qa' P g n env e :=
      fun e he => eval_set_with_congr (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O qa P g n env e = eval_bag_with O qa' P g n env e :=
      fun e he => eval_bag_with_congr (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e := ih
    cases e <;> simp at hs <;> rw [eval_with, eval_with] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg,
        call_with_congr hpred, apply_with_congr hpred, construct_with_first hg hpred]
    case PropAssume p b =>
      split
      · rw [← hg.1]
        split
        · rfl
        · next h => rw [hg.2 _ _ (by simpa using h)]
      · rfl
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    split <;> first | rfl | (split; rfl; simp only [hpred (by omega)])

theorem eval_with_first (hg : AgreeFirst P qa qa') : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O qa P g n env e = eval_with O qa' P g n env e
  | 0, _, hk => fun env e => eval_with_first_step hg (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_first_step hg (fun _ =>
    eval_with_first hg k (n - 1) (by omega)) e env

end

/-- The assignment that the answers `qa` give to the assumptions of the propositions of `P`. -/
def answerAsm (qa : Question → Bool) (P : Program) : Asm where
  fa _ _ _ := none
  as env p :=
    if qa (.assumption_holds P (capture env p) p) then some true
    else if qa (.assumption_fails P (capture env p) p) then some false else none

variable {O : Oracle} {P : Program}

theorem answerAsm_local (qa : Question → Bool) : Inox.FLocal.ALocal (answerAsm qa P) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun tys v1 v2 p hag => by
    simp only [answerAsm, hag.capture_eq tys]⟩

/-- Evaluation with any answers is the evaluator of the proofs with the assignment of the answers. -/
theorem eval_withAnswers_eq (qa : Question → Bool) (n : Int) (env : Env) (e : Expr) :
    eval (O.withAnswers qa) P true n env e = fevalA (answerAsm qa P) noGraph O P n env e := by
  have hc : ∀ env p, capture (capture env p) p = capture env p := fun env p => capture_idem env p
  rw [feval_eq (A := answerAsm qa P) (fun env p => by simp only [answerAsm, hc]),
    ← Inox.QEquiv.eval_with_eq]
  refine eval_with_first ⟨fun env p => ?_, fun env p h => ?_⟩ _ n (Nat.le_refl _) env e
  · simp only [qaOf, answerAsm, hc]
    cases qa (.assumption_holds P (capture env p) p) <;>
      cases qa (.assumption_fails P (capture env p) p) <;> rfl
  · simp only [qaOf, answerAsm, hc, h]
    cases qa (.assumption_fails P (capture env p) p) <;> rfl

end Inox.Joined
