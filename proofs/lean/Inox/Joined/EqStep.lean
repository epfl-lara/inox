/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AnswerAsm
public import Inox.Joined.SameValue
public import Inox.Joined.StepCtx
import all Inox.FEval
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
# Steps that keep the results of a term both ways

`typedStep` takes a step of a simplification at any position of a term, also inside of arguments and of
lambdas, where the values of the term hold no functions, if the result has the values of the term and only
these: the step holds, and so does the step back. It holds with every assignment of truth to the assumptions
(`ValsTo`), as in the bodies of lambdas, which run in the worlds of the oracle.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Closures Follow

/-- The operand of `e` at the position `i`, also those that `subAt` doesn't give. -/
def operandAt (i : Nat) (e : Expr) : Option Expr :=
  (subAt [i] e).orElse fun _ => match i, e with
    | i + 1, .FunctionInvocation _ _ es | i + 2, .Application _ es | i + 1, .Tuple es
    | i + 1, .PropAnd es | i + 1, .PropOr es => es[i]?
    | 1, .PropNot a | 1, .TupleSelect a _ | 1, .PropImplies a _ | 1, .PropEquals a _
    | 1, .ExtEquals a _ | 1, .ExtElementOfSet a _ | 1, .ExtSubsetOf a _ | 1, .PropAssume a _
    | 1, .PropIf a _ _ => some a
    | 2, .PropImplies _ a | 2, .PropEquals _ a | 2, .ExtEquals _ a | 2, .ExtElementOfSet _ a
    | 2, .ExtSubsetOf _ a | 2, .PropAssume _ a | 2, .PropIf _ a _ | 3, .PropIf _ _ a => some a
    | _, _ => none

/-- The term at the position `p` of `e`, with the positions of the steps. -/
def partAt : List Nat → Expr → Option Expr
  | [], e => some e
  | 1 :: 0 :: 1 :: p, .Let _ v _ => partAt p v
  | i :: p, e => (operandAt i e).bind (partAt p)

/-- The types whose values are the same where they are the same up to the bodies of the function
values in them (`vr_same`): they hold no functions and no propositions. -/
def sameValTy (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  ctxTy fns cs ss T && compTy (compSorts cs ss) (erase T)

/-- `t'` for `t`, where `t` type checks and has a value only where `t'` has it, with every assignment of truth
to the assumptions: by a rule, or by one from `t'` to `t` where `t'` then has a value (`valuedWith`), or by the
unfolding of a call. -/
def eqRoot (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (rule : String) (t' : Expr) (Γ : List (Id × Ty)) (Gs : List Fact) (t : Expr) :
    Option Expr :=
  let Fs := ctxFacts Γ ++ Gs.filter isPath
  let one (a b : Expr) := ruleCheck cs ss rule Fs a b || Inox.Steps.stepCheck rule Fs a b
  if (tcE cs ss GT [] Γ t).isSome && (one t t' ||
      one t' t && (revCheck cs ss rule Fs t' t || valuedWith cs ss GT fns false Γ t t') ||
      (Inox.Steps.Exact.factLit Fs t t' || Inox.Steps.Exact.exactCheck cs Fs t t' || expandCheck Fs t t') ||
      (unfoldCheck fns t t' || unfoldCheck fns t' t)) then some t' else none

/-- The term `e` where its part at the position `p` is `t'` (`eqRoot`), if its variables are of `Γ` and its
values hold no function values. -/
def eqAt (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (Γ : List (Id × Ty)) (rule : String) (p : List Nat) (t t' e : Expr) : Option Expr :=
  let GT := gt (.Tuple [e, t, t'])
  (stepIn cs ss GT [] (eqRoot cs ss GT fns rule t') Γ [] p e).bind fun e' =>
    if (inCtx Γ e && inCtx Γ e') && (tcE cs ss GT [] Γ e').any
      (sameValTy fns cs ss) then some e' else none

/-- `e` after the step `s` at any position of it, if the result has the values of `e` and only these, where the
variables have values of the types `Γ` (`eqAt`). -/
def typedStep (cs : List Constructor) (ss : List ADTSort)
    (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (fns : List FunDef) (Γ : List (Id × Ty)) (e : Expr) (s : Step) : Option Expr :=
  (partAt s.pos e).bind fun t => (eqAt cs ss gt fns Γ s.rule s.pos t s.result e).bind fun e' =>
    if (eqAt cs ss gt fns Γ s.rule s.pos s.result t e').any (Inox.Lowered.exprEq 1000 · e) then some e' else none

section
variable {O : Oracle} {P : Program} {S : Prop}

/-- Values of a type of `sameValTy` that are the same up to the bodies of function values are the
same. -/
theorem sameValTy_same {T : Ty} (hT : sameValTy (progFuns P) (pCs P) (pSs P) T = true) {v w : Value}
    (h : Follow.VR O P S v w) (hw : TCW O P (erase T) w) : v = w := by
  simp only [sameValTy, ctxTy, Bool.and_eq_true, Bool.or_eq_true] at hT
  obtain ⟨hT, hc⟩ := hT
  rcases hT with hT | ⟨⟨hF, hT⟩, hQ⟩
  · exact vr_same (tcvTy_parts _).comp (fun _ _ h => by simp [compTy] at h)
      (fun _ _ _ h => by simp [compTy] at h) hw ⟨hT, hc⟩ h
  · exact vr_same (hasTy_parts (hasTyFieldsB_ok hF)).comp (fun _ _ h => by simp [compTy] at h)
      (fun _ _ _ h => by simp [compTy] at h) hw ⟨⟨by rw [hasTyOk_erase]; exact hT, eqCovFs_ok hQ⟩, hc⟩ h

end

section
variable {O : Oracle}

/-- A variable of a let has the result of the value of the let. -/
theorem expandCheck_equiv {P : Program} {As : Asm} {Fs : List Fact} {t t' : Expr}
    (h : expandCheck Fs t t' = true) : Equiv (A := As) O P Fs t t' := by
  intro fuel env hF
  have ht : ∃ v, fevalA As noGraph O P fuel env t = .Ok v := by
    unfold expandCheck at h
    split at h
    · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp h
      split at hm
      · simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨rfl, -⟩ := hm
        obtain ⟨u, hu, -⟩ := hF _ hf
        exact ⟨u, by simp only [fevalA, hu]⟩
      · cases hm
    · cases h
  obtain ⟨v, hv⟩ := ht
  rw [hv, expandCheck_refines h fuel env v hF hv]

/-- `b'` has the values of `b` where the variables have values of the types `Γ` and the facts `Fs` hold, with any
answers to the questions about assumptions. -/
def ValsTo (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (Fs : List Fact) (b b' : Expr) : Prop :=
  ∀ (qa : Question → Bool) (env : Env), CtxH O P Γ env →
    (∀ m : Int, ∀ f ∈ Fs, f.Holds (A := answerAsm qa P) O P m env) → ∀ (m : Int) (v : Value),
      eval (O.withAnswers qa) P true m env b = .Ok v → ∃ k, eval (O.withAnswers qa) P true k env b' = .Ok v

theorem ansAsm_answer {P : Program} (qa : Question → Bool) : AnsAsm O P (answerAsm qa P) qa :=
  fun n env e => (eval_withAnswers_eq qa n env e).symm

theorem eqRoot_part (hO : O.Sound) {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTSub P GT) (qa : Question → Bool) {rule : String} {t' : Expr} (Γ : List (Id × Ty)) (Gs : List Fact)
    (e e' : Expr) (h : eqRoot (pCs P) (pSs P) GT (progFuns P) rule t' Γ Gs e = some e') :
    PartStep (O.withAnswers qa) P False GT [] Γ Gs e e' := by
  simp only [eqRoot, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
  obtain ⟨⟨h3, h⟩, rfl⟩ := h
  have hm : AnsAsm O P (answerAsm qa P) qa := ansAsm_answer qa
  have hA := answerAsm_local (P := P) qa
  refine ⟨Option.isSome_iff_exists.1 h3, fun tys vs hσ h0 hB hV hF => ⟨fun m v hv => ?_, fun hS => hS.elim⟩⟩
  obtain rfl := h0 rfl
  have hE := evalOk_withAnswers (P := P) hO qa
  have hV' : CtxW O P Γ vs := fun x T a hx ha => tcv_oracle (hV x T a hx ha)
  obtain ⟨k, hk⟩ := pathH_facts hm hE hF
  have hFs : ∀ n, k ≤ n → ∀ f ∈ ctxFacts Γ ++ Gs.filter isPath, f.Holds (A := answerAsm qa P) O P n (.Env [] vs) :=
    fun n hn f hf => (List.mem_append.1 hf).elim (ctxFacts_hold hB hV' f) (hk n hn f)
  have hOne : ∀ {a b : Expr}, (ruleCheck (pCs P) (pSs P) rule (ctxFacts Γ ++ Gs.filter isPath) a b ||
      Inox.Steps.stepCheck rule (ctxFacts Γ ++ Gs.filter isPath) a b) = true →
      Refines (A := answerAsm qa P) O P (ctxFacts Γ ++ Gs.filter isPath) a b := fun h =>
    (Bool.or_eq_true _ _ ▸ h).elim (ruleCheck_refines hO (by cases P; exact ⟨_, _, _, _, rfl⟩))
      (Inox.Steps.stepCheck_refines hO hA)
  have hEq : Equiv (A := answerAsm qa P) O P (ctxFacts Γ ++ Gs.filter isPath) e t' →
      ∃ k, eval (O.withAnswers qa) P true k (.Env [] vs) t' = .Ok v := fun h => by
    have hv := (hE.eval (Int.le_max_left m k) _ _).ok hv
    rw [← hm, h _ _ (hFs _ (Int.le_max_right _ _)), hm] at hv
    exact ⟨_, hv⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rw [show progFuns P = pFs P by cases P; rfl] at h
  rcases h with ((h | ⟨h1, h2⟩) | ((h | h) | h)) | (h | h)
  · have hv := (hE.eval (Int.le_max_left m k) _ _).ok hv
    rw [← hm] at hv
    exact ⟨_, by rw [← hm]; exact hOne (Bool.or_eq_true _ _ ▸ h) _ _ _ (hFs _ (Int.le_max_right _ _)) hv⟩
  · have h1 := hOne (Bool.or_eq_true _ _ ▸ h1)
    rcases h2 with h2 | h2
    · refine hEq fun n env hF => (?_ : Equiv (A := answerAsm qa P) O P _ _ _) n env hF |>.symm
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      exact revCheck_equiv rfl h1 h2
    · obtain ⟨m0, w, hr⟩ := valuedWith_ok hO hm hGT (by rw [show progFuns P = pFs P by cases P; rfl]; exact h2)
        hσ hB hV (.inr ⟨m, v, hv⟩)
      have hw := (hE.eval (Int.le_max_left m0 k) _ _).ok hr
      rw [← hm] at hw
      have he := h1 _ _ _ (hFs _ (Int.le_max_right m0 k)) hw
      rw [hm] at he
      have h3 := (hE.eval (Int.le_max_left m (max m0 k)) _ _).ok hv
      rw [(hE.eval (Int.le_max_right m (max m0 k)) _ _).ok he] at h3
      cases h3
      exact ⟨m0, hr⟩
  · exact hEq (Inox.Steps.Exact.factLit_equiv h)
  · refine hEq ?_
    obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    exact Inox.Steps.Exact.exactCheck_equiv h
  · exact hEq (expandCheck_equiv h)
  · have hu := unfoldCheck_keeps hO hA h vs m
    rw [hm, hm] at hu
    exact ⟨m, hu.ok hv⟩
  · have hu := unfoldCheck_back hO hA h vs (max m 0) (Int.le_max_right m 0)
    rw [hm, hm] at hu
    exact ⟨_, hu.ok ((hE.eval (Int.le_max_left m 0) _ _).ok hv)⟩

theorem eqAt_vals {P : Program} [AsmsSim P] (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)}
    {Fs : List Fact} {rule : String} {p : List Nat} {t t' e e' : Expr} (h : eqAt (pCs P) (pSs P) gt (progFuns P) Γ rule p t t' e = some e') :
    ValsTo O P Γ Fs e e' := by
  intro qa env hH _ m v hv
  simp only [eqAt, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Bool.and_eq_true] at h
  obtain ⟨e1, h1, ⟨⟨hi, hi'⟩, hT⟩, rfl⟩ := h
  obtain ⟨T, hT, hS⟩ : ∃ T, tcE (pCs P) (pSs P) (gt (.Tuple [e, t, t'])) [] Γ e1 = some T ∧
      sameValTy (progFuns P) (pCs P) (pSs P) T = true := by simpa only [Option.any_eq_true] using hT
  have hGT := hG (.Tuple [e, t, t'])
  obtain ⟨vars, rfl, hvs⟩ := id hH
  have hE := evalOk_withAnswers (P := P) hO qa
  have hm : AnsAsm O P (answerAsm qa P) qa := ansAsm_answer qa
  obtain ⟨hB, hV, ha⟩ := ctxH_keep hm hH
  obtain ⟨GT', hok, hA⟩ := id hGT
  have run := run_step hE (xr_mono hA (stepIn_xr (eqRoot_part (P := P) hO hGT qa) p Γ _ e _ h1)) hok
    tyAgree_nil (fun _ => rfl) hB hV (fun _ hf => by cases hf) (tcE_mono hA _ _ _ hT)
  rw [← hm, ha e hi] at hv
  obtain ⟨N, w, hvw, hN⟩ := (run m).1 v hv
  have hN := hN N (Int.le_refl _)
  have ht := tcv_eval_sub hE.rest hE.call N hGT hT hV (fun x _ => hB x) tyAgree_nil hN
  rw [sameValTy_same (P := P) hS hvw ht]
  exact ⟨N, by rw [← hm, ha _ hi']; exact hN⟩

theorem typedStep_vals {P : Program} [AsmsSim P] (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e))
    {Γ : List (Id × Ty)} {Fs : List Fact} {e e' : Expr} {s : Step} (h : typedStep (pCs P) (pSs P) gt (progFuns P) Γ e s = some e') :
    ValsTo O P Γ Fs e e' ∧ ValsTo O P Γ Fs e' e := by
  simp only [typedStep, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨t, -, e1, h1, h2, rfl⟩ := h
  obtain ⟨e2, h2, he⟩ : ∃ e2, eqAt (pCs P) (pSs P) gt (progFuns P) Γ s.rule s.pos s.result t e1 = some e2 ∧
      Inox.Lowered.exprEq 1000 e2 e = true := by simpa only [Option.any_eq_true] using h2
  rw [Inox.Lowered.exprEq_eq _ _ _ he] at h2
  exact ⟨eqAt_vals hO hG h1, eqAt_vals hO hG h2⟩

/-- Closures of two lambdas that match, in environments that give the variables that the match pairs
equivalent values, or none, are equivalent. -/
theorem clo_ev_pairs {ps ps' : List Param} {b b' : Expr} {xs : List IdPair}
    (h : pair_expr [] [] [] (.Lambda ps b) (.Lambda ps' b') = some xs) {vs vs' : List Binding}
    (hv : ∀ x y, IdPair.IdPair x y ∈ xs →
      Inox.Equivalent.RR Inox.Equivalent.EV (lookup_var vs x) (lookup_var vs' y)) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env [] vs)) (.ClosureV ps' b' (.Env [] vs')) := by
  refine Inox.Equivalent.ev_closure (pairs := xs) (by unfold pair_expr at h; exact h) ?_
  rw [Inox.Equivalent.captures_iff]
  intro x y hm
  rw [Inox.Equivalent.lookup_eq]
  have := hv x y hm
  cases h1 : lookup_var vs x <;> cases h2 : lookup_var vs' y <;> rw [h1, h2] at this
  case Ok.Ok => simpa [Inox.Equivalent.lk, Inox.Equivalent.RR] using this
  case Stuck.Stuck => simp [Inox.Equivalent.lk]
  case OutOfFuel.OutOfFuel => exact absurd h1 (Inox.Equivalent.lookup_not_oof _ _)
  all_goals exact this.elim

end

end Inox.Joined
