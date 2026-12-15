/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Theorem
import Inox.Joined
import Inox.Justified

/-!
# The rules theorem on an input without refinements

Composes `Inox.Joined.input_link_model_base` with `Inox.Rules.no_agreeing_model_of_rulesI`:
where the link declares no refinements (`(L.refinements R).isEmpty`), the intended model of the
steps exists (`Inox.Rules.intendedCheck`), witnesses are valid (`witFlag`), counterexamples are
vacuous or justified (`cxCheck`), and every fact is covered in the intended model
(`Inox.Rules.coveredI`), the input has no solution (`no_input_solution_rulesI`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Logos

/-- Whether the input without refinements linked with the query satisfies the rules theorem in the
intended model (`Inox.Rules.no_agreeing_model_of_rulesI`). -/
def rulesICheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.refinements R).isEmpty && Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L) && r.facts.all (Inox.Rules.coveredI r)

theorem rulesICheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    rulesICheck { R with interps := is } r L = rulesICheck R r L := by
  simp only [rulesICheck, refs_interps, witFlag_interps]
  rfl

set_option linter.unusedSectionVars false

/-- `no_input_solution_rulesI`, at a fixed input `R`. -/
theorem no_input_solution_rulesI_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints} (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesICheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, _, _, _, _, hWv, _, hSS, hS⟩ :=
    input_link_model_base hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hsol
  simp only [rulesICheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hrules
  obtain ⟨⟨⟨⟨hRfNil, hin⟩, hwit⟩, hsk⟩, hall⟩ := hrules
  have hsrc0 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc0
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, hΓ'⟩, _⟩ := hsrc0
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS_sig := sigOk_of_check hD hF hS'
  have hΓ := varsFresh_of_check hF hΓ'
  have hP := progTy_of_checkR (O := O) (L.refinements R) hD hF hS' hE' hG hU (freeSigs_prop r)
  have hPB := predBodies_of_check (L.refinements R) hD hF
    (extra := freeDefs (freeSigs r) (freeBodies R r L)) (fe := .NoFunctionEquality)
    hS' hE' hG (freeSigs_prop r)
  have hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e := by
    intro e he
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hp
    exact eqBody_of_checkR (L.refinements R) (U := freeSigs r) hD hF hS' he
      (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hG e he)
  have hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G (linkProgram R r L) (dataOf r) (sigsR r) s e :=
    fun e he => ⟨sigOf e, (hEB e he).1, (hEB e he).prop, bodyOf e, (hEB e he).2.1,
      (hEB e he).2.2.1, (hEB e he).2.2.2.1, (hEB e he).2.2.2.2.1⟩
  have hplS : (∃ s ∈ sigsR r, s.prop = true) → ProgPlain (dataOf r) (linkProgram R r L) := by
    rintro ⟨s, hs, hp⟩
    exfalso
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      simp only [plainCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hplain
      have := hplain.1.1 e he
      rw [hp] at this
      cases this
    · rw [freeSigs_prop r s hs] at hp
      cases hp
  obtain ⟨hvs, bs, hbs, hsol'⟩ := hS
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs' bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  have hqP_all : ∀ q ∈ queryOf r.tuples (appIds r) r.query, q ∈ plainQuery r := fun q hq => by
    simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
    exact List.mem_filter.mpr ⟨hq, hplain.1.2 q hq⟩
  have hqhP : ∀ q ∈ plainQuery r, ∃ n, QH G O (linkProgram R r L) (dataOf r) (sigsR r) n
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    intro q hq
    obtain ⟨hq0, _, hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol' q hq0
    exact ⟨n, SolutionQ.qh (feval_of_truth_q hO hty hS_sig hP hq' hEnv) hn⟩
  have hsolQR : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      ∃ n, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
        hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        QH G O (linkProgram R r L) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    intro q hq
    obtain ⟨-, _, hq'⟩ := query_ty_of_check hD hF q (hqP_all q hq)
    obtain ⟨n, hn⟩ := hsol' q hq
    exact ⟨n, hn.imp (feval_of_truth_q hO hty hS_sig hP hq' hEnv) (fun h => ⟨h.1, h.2.2⟩)⟩
  have hsolP : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v := by
    intro q hq
    obtain ⟨hq, hf⟩ := mem_queryEv.mp hq
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol' q hq0
    rcases hn with hn | ⟨hf', _, _⟩
    · exact ⟨⟨q', hq'⟩, n, _, feval_of_truth_q hO hty hS_sig hP hq' hEnv hn⟩
    · exact absurd hf' (by simp [fnEqOf] at hf; simp [hf])
  have hbase : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v := by
    intro t ht
    rcases mem_baseEv ht with ⟨ht, hne⟩ | hc
    swap
    · obtain ⟨q, hq, e, he, hb, htr⟩ := mem_conjEv hc
      obtain ⟨n, hn⟩ := hqhP q hq
      refine ⟨e, ?_, htr, n, _, atomsQ_qh hn e he⟩
      simp only [boolTyB] at hb
      split at hb
      · next k hk =>
        have hk' := infer_sound hD hF _ _ e k hk
        rw [of_decide_eq_true hb] at hk'
        exact hk'
      · cases hb
    obtain ⟨-, ht'⟩ := List.mem_filter.mp ht
    obtain ⟨q, hq, hqi, h⟩ := baseFor_of_check hD hF ht'
    have hqP : q ∈ plainQuery r := List.mem_filter.mpr ⟨hq, hqi⟩
    obtain ⟨-, q0, hq0⟩ := query_ty_of_check hD hF q hqP
    obtain ⟨n, hn⟩ := hsol' q hq
    rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
    · rcases hn with hn | ⟨hf, _, _⟩
      · exact ⟨q', hasTy_of_q hqq, htr.trans (tr_of_q hqq), n, _,
          eval_of_q hqq _ _ (feval_of_truth_q hO hty hS_sig hP hq0 hEnv hn)⟩
      · exact absurd htr (hne q hq hf)
    · exact ⟨p, hpt, htr, n, _, eval_of_pHolds hpt
        (qh_conds (SolutionQ.qh (feval_of_truth_q hO hty hS_sig hP hq0 hEnv) hn) p hp)⟩
  have hcx : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M → Inox.Justified.CxOk r M := by
    rcases hsk with hnil | hcxChk
    · intro M _ _ c k q ψ hm
      rw [hnil] at hm
      cases hm
    · intro M hM hwf
      exact Inox.Justified.cxOk_of_free hty hcxChk (hSS bs hbs).1 hwf hM.1
  have hpw : linkProgram R r L = programWithR (dataOf r) [] r.equations
      (freeDefs (freeSigs r) (freeBodies R r L)) .NoFunctionEquality := by
    simp only [linkProgram, hRfNil]
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  have hN := wf_varsModel hS_sig.data hM0 hvs
  let M := Model.star (defs (dataOf r) (sigsR r))
    (interpP G O (linkProgram R r L) (dataOf r) (sigsR r)) M0 cd
    (varsModel (dataOf r) M0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) vs')
  have hw := wf_star (defs (dataOf r) (sigsR r))
    (interpP G O (linkProgram R r L) (dataOf r) (sigsR r)) M0 cd hM0 hN rfl
  have hcalls := fun m => callsOk_starP hO hty hS_sig hP cd hM0 hN rfl m
  have hpcalls := fun m => pcalls_starP hO hty hS_sig hP hPB hplS cd hM0 hN rfl m
  have hvars := varsOk_starP (G := G) (O := O) (P := linkProgram R r L) hΓ M0 cd hbs []
  exact Inox.Rules.no_agreeing_model_of_rulesI sound hO hTQ hty hS_sig hP hEnv hAccept hr hcheck htrust
    hapart hin rfl rfl hbase hE hEB (allBodies_ok hsolP) hcx rfl (hWv bs hbs hwit) hpw hsolP
    (factsHoldExcept_of_all hall) M ⟨hcalls, hvars, hpcalls⟩
    ⟨hw, base_true_of_solutionQR hO hty hsrc hplain hG hU hvs hbs hsolQR hw ⟨hcalls, hvars⟩⟩

/-- Where the input without refinements is linked with the query (`linkCheck`), the intended
model of the steps exists (`Inox.Rules.intendedCheck`), witnesses are valid (`witFlag`),
counterexamples are vacuous or justified (`cxCheck`), and every fact is covered in the intended
model (`Inox.Rules.coveredI`), the input has no solution, whatever the interpretations of its
uninterpreted functions. -/
theorem no_input_solution_rulesI {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints} (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesICheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  letI : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_rulesI_at sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L hapart hplain
    (by rw [rulesICheck_interps]; exact hrules) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit hTW (by rw [lp_interps]; exact hTQ)

end Inox.Certify
