/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamTab
import all Inox.FEval
import all Inox.Rules.LamCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Lambdas that only apply a function value that they capture

The lambda `x ↦ g(x)` has the results of `g`, and fails where `g` does. So the two are of one class
(`LamSrc.etaOf_eq`), whatever the program compares functions by, and the query has one code for the
two (`etaClauses`), also where the body is such an application only once simplified.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The arguments `es` are the variables `xs`, in their order. -/
def varArgs : List Id → List Expr → Bool
  | [], [] => true
  | x :: xs, .Variable y :: es => x == y && varArgs xs es
  | _, _ => false

theorem varArgs_eq : ∀ {xs : List Id} {es : List Expr}, varArgs xs es = true → es = xs.map .Variable
  | [], [], _ => rfl
  | x :: xs, e :: es, h => by
    cases e <;> simp only [varArgs, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    rw [h.1, varArgs_eq h.2, List.map_cons]
  | [], _ :: _, h | _ :: _, [], h => by simp [varArgs] at h

/-- The term of the function value that the lambda `s` captures, where the body `c` applies it to the parameters
of `s` and the two are codes at one type. -/
def LamSrc.etaOf (R : InputRead) (L : Link) (s : LamSrc) : Expr → Option SmtTerm
  | .Application (.Variable f) es =>
    if varArgs (param_ids s.ps) es && !(param_ids s.ps).contains f then
      match s.caps.find? (·.src == f) with
      | some p => match s.kd p.src with
        | .code g => if !s.clo && tyBeq (erase (L.dTy R g)) (erase (L.dTy R s.h)) then some p.tm else none
        | _ => none
      | none => none
    else none
  | _ => none

/-- The terms of the function values that the bodies of the lambda `s` only apply (`LamSrc.etaOf`). -/
def LamSrc.etas (R : InputRead) (L : Link) (s : LamSrc) : List SmtTerm :=
  match L.appTy R s.h with
  | some (.FunctionType Ts U) =>
    if s.okB && !L.jfTy (erase (L.dTy R s.h)) && resOkB R Ts U then
      (s.bodies R L Ts).filterMap (s.etaOf R L)
    else []
  | _ => []

section
variable [inst : Inox.Bridge.FunTyping]

/-- **A lambda that only applies a function value that it captures has the code of this.** -/
theorem LamSrc.etas_eq {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {L : Link} {D : List Data} {bs : List Binding} {M : SmtModel} {s : LamSrc} {u t : SmtTerm}
    (h : s.Coded R L O D bs M u) (ht : t ∈ s.etas R L) :
    __smtx_model_eval M u = __smtx_model_eval M t := by
  unfold LamSrc.etas at ht
  split at ht
  swap
  · cases ht
  next Ts U hT =>
  split at ht
  swap
  · cases ht
  next hc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨ok, hq⟩, hU⟩ := hc
  obtain ⟨c, hcm, ht⟩ := List.mem_filterMap.mp ht
  unfold LamSrc.etaOf at ht
  split at ht
  swap
  · cases ht
  next f es =>
  split at ht
  swap
  · cases ht
  next hf =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hf
  obtain ⟨hes, hf⟩ := hf
  obtain rfl := varArgs_eq hes
  split at ht
  swap
  · cases ht
  next p hp =>
  have hpm := List.mem_of_find?_eq_some hp
  obtain rfl : p.src = f := by simpa using List.find?_some hp
  split at ht
  swap
  · cases ht
  next g hk =>
  split at ht
  swap
  · cases ht
  next hg =>
  cases ht
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨hclo, hg⟩ := hg
  have hg := tyBeq_eq _ _ hg
  obtain ⟨w, v, j, hv, he, hB⟩ := h
  obtain ⟨hs, hj⟩ := hB w v fun p hp => ⟨(hv p hp).1, .inl rfl⟩
  obtain ⟨⟨hHas, hVK⟩, -, hpt, -⟩ := hv p hpm
  rw [hk] at hHas hVK
  have hHas : CodeTy O R L g (w p) := by cases hHas; assumption
  simp only [VK] at hVK
  generalize hvp : v p = v0 at hVK hpt
  obtain ⟨j', B, rfl, hj', hb⟩ : ∃ j' B, v0 = .IntV j' ∧
      codesAt (linkCT O (linkCd O R.program) R L) g (codesT O R.program (linkCd O R.program)) j' = some B ∧ B (w p) := by
    generalize w p = w0 at hVK ⊢
    cases hVK with | mk hj hb => exact ⟨_, _, rfl, hj, hb⟩
  obtain ⟨hs', hcd⟩ := code_of_codesAt hj' hb hHas (hg ▸ hq)
  have hdT : erase (L.dTy R s.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  rw [hg, hdT] at hs' hcd
  rw [hdT] at hs hj
  have hn := ok
  simp only [LamSrc.okB, Bool.and_eq_true, decide_eq_true_eq] at hn
  have hG := fun e => stepGt_ext (instsOf_ok (O := O) (R := R) hO hTW) e
  -- the body in the closure applies the function value to the arguments
  have run : ∀ {W : Oracle} {n : Int} {xs : List Value} {bx : List Binding},
      bind_all (param_ids s.ps) xs = .Ok bx →
      eval W R.program true n (.Env [] (append_env bx (env_vars (capture (.Env [] (s.vars w)) (.Lambda s.ps s.b)))))
        (.Application (.Variable p.src) ((param_ids s.ps).map .Variable)) =
      apply W R.program true n (w p) xs := by
    intro W n xs bx hbx
    rw [eval, eval, env_vars, lookup_bind_not _ hbx hf, LamSrc.lookup_captured ok w p hpm]
    simp only
    rw [eval_list_vars (Inox.Joined.forall₂_imp_mem (bind_lookups hn.1.1 hbx) fun _ _ _ h => Inox.Lowered.lookup_append_left h)]
  have hcs : CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s.closure w) (w p) := by
    refine csame_of_ev_results hO hTW (resOkB_spec hO hEC hTW hR hU) hs hs'.1
      (fun {W} hW {n xs r} hx hr => ?_) fun {W} hW {n xs r} hx hr => ?_
    · obtain ⟨m, hm⟩ := (apply_sameBodies hO hG hcm
        (fun bx hbx => LamSrc.ctxH ok (fun p hp => (hv p hp).1.1) hx hbx)
        (fun bx hbx => LamSrc.factsH ok (fun p hp => (hv p hp).1.1) hx hbx) hW r).1 ⟨n, hr⟩
      rw [apply] at hm
      split at hm
      · cases hm
      split at hm <;> try cases hm
      next bx hbx =>
      rw [run hbx] at hm
      exact ⟨_, r, hm, Inox.Equivalent.eqv_refl _⟩
    · obtain ⟨qa, rfl⟩ := world_answers hW
      obtain ⟨bx, hbx⟩ : ∃ bx, bind_all (param_ids s.ps) xs = .Ok bx := by
        have hl := congrArg List.length (tcv_params hO.toSoundRest hs.1)
        simp only [capture, env_types, Inox.Joined.erase_all_length, Inox.Joined.resolve_all_length hO] at hl
        exact bind_all_ok' ((Inox.ClosedEval.params_len _).trans (hl.trans ((Inox.Joined.erase_all_length _).symm.trans (tcvl_length hx))))
      obtain ⟨m, hm⟩ := (apply_sameBodies hO hG hcm
        (fun bx hbx => LamSrc.ctxH ok (fun p hp => (hv p hp).1.1) hx hbx)
        (fun bx hbx => LamSrc.factsH ok (fun p hp => (hv p hp).1.1) hx hbx) hW r).2 ⟨max n 0 + 1, by
          rw [apply, dite_eq_right_of_eq_false (eq_false (by omega)), hbx]
          simp only
          rw [run hbx]
          exact ((evalOk_withAnswers (P := R.program) hO qa).apply (by omega) _ _).ok hr⟩
      exact ⟨m, r, hm, Inox.Equivalent.eqv_refl _⟩
  rw [he, hpt, hclo, ite_eq_right (by simp), ← hj, chainCodeT_eq hcs, hcd]

end

/-! ## The clauses of the query -/

/-- The terms of the function values that the lambda that `n` names only applies, where the link accepts it. -/
def refEtas (R : InputRead) (L : Link) (D : List Data) (Γ : List (Id × Ty)) (n : LamRef) : List SmtTerm :=
  ((letSrc? R L D Γ n).map (·.etas R L)).getD []

/-- The equalities of the lambdas `ns` with the function values that they only apply. -/
def etaClauses (R : InputRead) (r : TermSteps) (L : Link) (ns : List (LamName LamRef)) : List SmtTerm :=
  let D := dataOf r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  ns.flatMap fun n => if srcOk2 R r L n.ref then
    ((refEtas R L D Γ n.ref).map fun t => impAll ([n.guard].filter (· ≠ .Boolean true)) (.eq n.code t)).filter
      fun c => decide (__smtx_typeof c = .Bool) else []

theorem etaClauses_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    etaClauses { R with interps := is } r L = etaClauses R r L := by
  have h : refEtas { R with interps := is } L = refEtas R L := by
    funext D Γ n
    have h1 : letSrc? { R with interps := is } L D Γ n = letSrc? R L D Γ n := by cases n <;> rfl
    simp only [refEtas, h1]
    congr 2
    funext s
    simp only [LamSrc.etas, bodies_interps]
    rfl
  funext ns
  simp only [etaClauses, srcOk2, srcOkB_interps, withRefs_interps, h]
  rfl

/-- The lambdas `ns` have the codes of the function values that they only apply. -/
def EtasEq (R : InputRead) (r : TermSteps) (L : Link) (ns : List (LamName LamRef)) (M : SmtModel) : Prop :=
  ∀ n ∈ ns, __smtx_model_eval M n.guard = SmtValue.Boolean true → srcOk2 R r L n.ref = true →
    ∀ t ∈ refEtas R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref,
      __smtx_model_eval M n.code = __smtx_model_eval M t

theorem refEtas_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (hk : (L'.sig R).lamKind = (L.sig R).lamKind) (hl : (L'.sig R).lams = (L.sig R).lams)
    (hd : (L'.sig R).lamDefs = (L.sig R).lamDefs) (h2 : L'.κ = L.κ)
    (h3 : L'.instTargs R = L.instTargs R) (h4 : kindVTy R L' = kindVTy R L) (h5 : L'.appTy R = L.appTy R)
    (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R) (h8 : lamInfo L' = lamInfo L)
    (h9 : lamCaps L' = lamCaps L) : refEtas R L' = refEtas R L := by
  funext D Γ n
  have hs : letSrc? R L' D = letSrc? R L D := by
    funext Γ n
    cases n <;> simp only [letSrc?, lamSrc?, LamSrc.typedB, LamSrc.ctx, hk, hl, hd, h4, h5, h8, h9]
  have he : ∀ s : LamSrc, s.etas R L' = s.etas R L := fun s => by
    have ho : s.etaOf R L' = s.etaOf R L := by
      funext c
      simp only [LamSrc.etaOf, h7]
    simp only [LamSrc.etas, LamSrc.bodies, LamSrc.facts, LamSrc.tys, h4, h5, h6, h7, kindClass_congr h1 h2 h3, ho]
  simp only [refEtas, hs, he]

/-- **The lambdas that the query names have the codes of the function values that they only apply**, in the models
that agree with the graph of the link. -/
theorem lamNames_eta [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) (C : List SmtTerm) : EtasEq R r L0 (lamNamesOf R r L0 C) M := by
  intro n hn hg h2 t ht
  have he : refEtas R L0 = refEtas R L := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;>
      refine (refEtas_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).symm <;> rfl
  rw [he] at ht
  unfold refEtas at ht
  cases hs : letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n.ref with
  | none => rw [hs] at ht; cases ht
  | some s =>
    rw [hs] at ht
    simp only [Option.map_some, Option.getD_some] at ht
    have hc : s.okB = true ∧ L.jfTy (erase (L.dTy R s.h)) = false := by
      unfold LamSrc.etas at ht
      split at ht
      swap
      · cases ht
      split at ht
      swap
      · cases ht
      next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc.1
    exact LamSrc.etas_eq hO hEC hTW (fun on => (hR on).told)
      (lamNames_coded hO hEC hRsp hTW hR hL hty hS hP hbs hEnv hw hcalls hV C n hn hg h2 s hs hc.1 hc.2) ht

theorem etaClauses_hold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {M : SmtModel}
    (hw : model_wf M) {ns : List (LamName LamRef)} (h : EtasEq R r L ns M) :
    ∀ c ∈ etaClauses R r L ns, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨n, hn, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next h2 =>
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  refine eval_impAll hty hw (of_decide_eq_true hb) fun hg => eval_eq_of_eq (h n hn ?_ h2 t ht)
  by_cases he : n.guard = .Boolean true
  · rw [he]; simp [__smtx_model_eval]
  · exact hg _ (by simp [he])

end Inox.Certify
