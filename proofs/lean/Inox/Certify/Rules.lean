/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Theorem
import Inox.Rules.Typed
import Inox.Rules.CxVacuous
import Inox.Rules.LamExtract
import Inox.Rules.Complete
import Inox.Rules.CompleteMemo
import Inox.Rules.CoverOnce
import Inox.Rules.RulesOnce
import Inox.Rules.CycleBlock
import Inox.Rules.EqLawsCheck
import Inox.Rules.FactRules
import Inox.Rules.BodyLam
import Inox.Rules.FRespectsGraph
import Inox.Reached.BodyInstN
import Inox.AdtTypings.Sound
import Inox.Joined
import Inox.Justified
import Inox.Certify.NestedSets
import Inox.Rules.FailOk

/-!
# The rules theorem on an input

Composes `Inox.Joined.input_link_model_base_nest` with `Inox.Rules.no_agreeing_model_of_rulesI`,
`Inox.Rules.no_agreeing_model_of_rulesIT`, `Inox.Rules.no_agreeing_model_of_rulesITN`, and the
Wave 3/4 rule modules (`BodyInstN`, `Complete`, `CycleBlock`, `EqLawsCheck` + `EqualityCheck`,
`LamExtract`, `BodyLam`, `FRespectsGraph`, and `NestedSets`):
where the intended model of the steps exists (`Inox.Rules.intendedCheck`), witnesses are valid
(`witFlag`), counterexamples are vacuous or justified (`cxCheck`), and every fact is covered in the
intended model (`Inox.Rules.coveredI` without refinements, or `coveredITExt` / `coveredITExtSet`
with refinements, typed queries, body/complete/cycle/equality/extra rules, and arbitrary-depth
nested refined integer sets), the input has no solution (`no_input_solution_rulesI`,
`no_input_solution_rulesIT` and `no_input_solution_rulesIT_sets`). The gated lambda-capture checks
(`rulesITLamCheck`) have their soundness lemmas here, but no arm of `certify` uses them yet.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Logos

/-- Whether the input without refinements linked with the query satisfies the rules theorem in the
intended model (`Inox.Rules.no_agreeing_model_of_rulesI`). -/
def rulesICheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.refinements R).isEmpty && Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) && r.facts.all (Inox.Rules.coveredI r)

/-- `rulesICheck`, reading the certificate once rather than once for each fact. -/
def rulesICheckOnce (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.refinements R).isEmpty && Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    (let c := Inox.Rules.coverIX r []
     r.facts.all fun t => c.covers r t)

@[csimp] theorem rulesICheck_eq_once : @rulesICheck = @rulesICheckOnce := by
  funext R r L
  simp only [rulesICheck, rulesICheckOnce, Inox.Rules.coverIX_covers]
  rfl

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
    {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesICheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  obtain ⟨G, vs', hG, hU, _, hGd, _, _, _, hWv, _, hSS, hS⟩ :=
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
        (qh_conds hO (SolutionQ.qh (feval_of_truth_q hO hty hS_sig hP hq0 hEnv) hn) p hp)⟩
  have hcx : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Inox.Justified.CxOk r M := by
    rcases hsk with (hnil | hcxChk) | hvac
    · intro M _ _ _ c k q ψ hm
      rw [hnil] at hm
      cases hm
    · intro M hM hwf _
      exact Inox.Justified.cxOk_of_free hty hcxChk (hSS bs hbs).1 hwf hM.1
    · intro M _ hwf hb
      exact Inox.Justified.cxOk_of_vac hty hwf hvac hb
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
    hapart hin rfl rfl hbase hE hEB (allBodies_ok hO hS_sig.data hP.data (guardsOk_mono (hGd (Env.Env [] bs)) hgL) hsolP) hcx rfl (hWv bs hbs hwit) hpw hsolP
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
    {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesICheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  let : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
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
    hit hTW (by rw [lp_interps]; exact hTQ) hgL

/-- Fixed-point extraction of structural equality function IDs accepted by `Inox.Rules.eqLawsCheck`. -/
def eqCandIdsGo (n : Nat) (D : List Data) (S : List Sig) (eqs : List Equation)
    (cands : List Id) : List Id :=
  match n with
  | 0 => []
  | n + 1 =>
    let next := cands.filter (Inox.Rules.checkEqOne D S eqs cands cands.length)
    if next.length == cands.length then cands
    else eqCandIdsGo n D S eqs next

/-- Computably extracts the maximal subset of defining equations in `r` that pass structural
equality-law checking (`Inox.Rules.eqLawsCheck`). -/
def eqIdsOf (r : TermSteps) : List Id :=
  let cands := ((funEqs r).map fun e => (Inox.Bridge.sigOf e).name).eraseDups
  eqCandIdsGo (cands.length + 1) (dataOf r) (sigsR r) (funEqs r) cands

private theorem all_true_of_filter_length_eq {α : Type _} (p : α → Bool) :
    ∀ {xs : List α}, (xs.filter p).length = xs.length → xs.all p = true
  | [], _ => rfl
  | x :: xs, h => by
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
      have := List.length_filter_le p xs
      omega
    · simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.all_cons, hx, Bool.true_and]
      exact all_true_of_filter_length_eq p h

theorem eqLawsCheck_eqCandIdsGo :
    ∀ (n : Nat) (D : List Data) (S : List Sig) (eqs : List Equation) (cands : List Id),
      cands.length < n → Inox.Rules.eqLawsCheck D S eqs (eqCandIdsGo n D S eqs cands) = true
  | 0, _, _, _, _, hlt => by omega
  | n + 1, D, S, eqs, cands, hlt => by
    unfold eqCandIdsGo
    dsimp only
    split
    · next heq =>
      exact all_true_of_filter_length_eq _ (beq_iff_eq.mp heq)
    · next hne =>
      have hle := List.length_filter_le (Inox.Rules.checkEqOne D S eqs cands cands.length) cands
      have hne' : (cands.filter (Inox.Rules.checkEqOne D S eqs cands cands.length)).length ≠
          cands.length := fun h => hne (beq_iff_eq.mpr h)
      exact eqLawsCheck_eqCandIdsGo n D S eqs _ (by omega)

theorem eqLawsCheck_eqIdsOf (r : TermSteps) :
    Inox.Rules.eqLawsCheck (dataOf r) (sigsR r) (funEqs r) (eqIdsOf r) = true :=
  eqLawsCheck_eqCandIdsGo _ (dataOf r) (sigsR r) (funEqs r) _ (Nat.lt_succ_self _)

mutual
/-- Computable check that a type mentions no function/dependent-function types. -/
def noFunTy : Ty → Bool
  | .FunctionType _ _ => false
  | .PiType _ _ => false
  | .SigmaType _ _ => false
  | .SetType A => noFunTy A
  | .BagType A => noFunTy A
  | .MapType A B => noFunTy A && noFunTy B
  | .TupleType Ts => noFunTyList Ts
  | .RefinementType _ T _ => noFunTy T
  | .ADTType _ tps => noFunTyList tps
  | _ => true

/-- List helper for `noFunTy`. -/
def noFunTyList : List Ty → Bool
  | [] => true
  | T :: Ts => noFunTy T && noFunTyList Ts
end

/-- Computable check that all datatype constructors in `D` have function-free fields. -/
def noFunData (D : List Data) : Bool :=
  D.all fun d => d.ctors.all fun c => c.2.all fun p => noFunTy p.2

/-- Computable check that signature `s` is first-order (no `app`/`fail`/`ord` and function-free
parameters and return type). -/
def noFunSig (s : Sig) : Bool :=
  !s.app && !s.fail && !s.ord && s.params.all (fun p => noFunTy p.2) && noFunTy s.ret

/-- Computable check that `(D, S)` is completely first-order, allowing `mkTyping`-typed models to
be lifted cleanly to `FunTyping.any` for `BodyInstN` and `CycleBlock`. -/
def noFunSigsCheck (D : List Data) (S : List Sig) : Bool :=
  noFunData D && S.all noFunSig

/-- The soundness of a check of facts: every fact that it accepts holds in the intended model of
the steps, under the hypotheses that `no_input_solution_rulesIT_at` has of that model. -/
def TagSound (check : TermSteps → Term → Bool) : Prop :=
  ∀ {G : Graph} {O : Oracle} (_hO : O.Sound) (_hty : LogosTyping)
    {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (_hTQ : O.TypingWF (linkProgram R r L)) [Inox.Bridge.FunTyping]
    (_hS_sig : SigOk (dataOf r) (sigsR r))
    (_hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (_hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (_hnd : (Inox.Rules.targetsOf r.fresh).Nodup)
    (_hbase : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (_hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G (linkProgram R r L) (dataOf r) (sigsR r) s e)
    (_hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e)
    (_halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b,
      a = (nm x, trT (dataOf r) T,
        tr (dataOf r) (sigsR r) ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b) ∧
      (QTyped O (linkProgram R r L) (dataOf r) T ∨
        QGuarded G O (linkProgram R r L) (dataOf r) (Env.Env [] bs) x T b) ∧
      QBinder (dataOf r) (sigsR r) x T ∧
      HasTy (dataOf r) (sigsR r)
        ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b .BooleanType ∧
      asmC G O (linkProgram R r L) (Env.Env [] bs) [.Param x T] b = some true)
    (_hWv : WitsV G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
    (_hbound : L.fnT.isEmpty = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (_hAdt : L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (_hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (_htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    {t : Term}, check r t = true →
      ∀ assums, extend r.base r.fresh ⊆ assums →
        Holds (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) assums t

/-- A check of the facts that the template generator tags `tag` (the case that made the clause and
its role in it), with its soundness in the intended model. -/
structure TagCheck where
  tag : ClauseTag
  check : TermSteps → Term → Bool
  sound : TagSound check

/-- The terms of where the expressions of the query fail (`failO`), negated: each expression of the
query has a value in a solution, so the term of where it has none is false. -/
def noFailClauses (r : TermSteps) : List SmtTerm :=
  (queryEv r).map fun q =>
    .not (failO (dataOf r) (sigsR r) (fun _ _ => .Boolean false)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q)

/-- A fact that follows from the clauses of the steps and of the base, and from the expressions of
the query having values (`noFailClauses`): such as the fact of the template of an expression of the
query that its failure literal is false (the tag `(root no-failure)`). -/
def noFailCheck (r : TermSteps) (t : Term) : Bool :=
  entailedBy [] (Inox.Rules.baseCtx r ++ noFailClauses r) [] (__eo_to_smt t)

theorem holds_noFailCheck : TagSound noFailCheck := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv _ _ _ _ _ _ _ _ hqs htot t ht assums hsub M hM hsat
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Inox.Rules.eval_baseCtx hsat hsub u hu
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨q', hqq⟩, hval⟩ := hqs q hq
    have hb := failO_q hO hty hS_sig hP callOk_false hqq hEnv htot hsat.1 hM.1.1 hM.1.2.1 hval
    simp only [__smtx_model_eval, hb]
    rfl

/-- The clause that the start `q.1` of an instance of the call `q.2` makes known, of the defining
equation `e` of the function of the call: where the start holds, the call gives a value, so the
failure term of the body of the function at the arguments of the call (`failO`, with `false` for
the calls of the body) is false. -/
def callNoFail (D : List Data) (S : List Sig) (q : SmtTerm × SmtTerm) (e : Equation) :
    Option SmtTerm :=
  let s := sigOf e
  let us := smtArgs q.2
  let φ := failO D S (fun _ _ => .Boolean false) s.params (Inox.Bridge.bodyOf e)
  if (!s.app && decide (spine (.UConst (nm s.name) (s.toDef D).ty) us = q.2) && noBinder φ &&
      paramsB (ptys D s.params) us) = true then
    let φ' := substSmt (bindParams (ptys D s.params) us) φ
    if __smtx_typeof φ' = .Bool then some (.imp q.1 (.not φ')) else none
  else none

/-- The clauses of `callNoFail` of the starts of the instances of calls that are targets of
`Enables` steps, whose meaning in the intended model is that the calls give values. -/
def callNoFailClauses (r : TermSteps) : List SmtTerm :=
  (Inox.Rules.startCands r).flatMap fun q =>
    if ((Inox.Rules.allTargets r).contains q.1 && decide (__smtx_typeof q.1 = .Bool)) = true then
      (funEqs r).filterMap (callNoFail (dataOf r) (sigsR r) q)
    else []

/-- A fact that follows from the clauses of the steps and of the base, and from the calls whose
instances start where they give values not failing (`callNoFailClauses`): such as the fact of the
rule `Unreachable` that the failure literal of the instance of a call that a start reaches is
false. -/
def callNoFailCheck (r : TermSteps) (t : Term) : Bool :=
  entailedBy [] (Inox.Rules.baseCtx r ++ callNoFailClauses r) [] (__eo_to_smt t)

theorem enables_of_mem_targetsOf {c : Term} {sts : List Step}
    (h : c ∈ Inox.Rules.targetsOf sts) : ∃ bs, Step.enables c bs ∈ sts := by
  simp only [Inox.Rules.targetsOf, List.mem_filterMap] at h
  obtain ⟨st, hst, hc⟩ := h
  cases st with
  | enables c' bs =>
    simp only [Option.some.injEq] at hc
    subst hc
    exact ⟨bs, hst⟩
  | _ => simp at hc

/-- A clause of `callNoFail` holds where its start means that its call gives a value. -/
theorem eval_callNoFail {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    [Inox.Bridge.FunTyping] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {q : SmtTerm × SmtTerm} {e : Equation} {u : SmtTerm} (hEB : EqBody G P D S e)
    (h : callNoFail D S q e = some u) {M : SmtModel} (hwf : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) (hq1 : __smtx_typeof q.1 = .Bool)
    (hcalled : __smtx_model_eval M q.1 = .Boolean true → Called G O P D S M q.2) :
    __smtx_model_eval M u = .Boolean true := by
  simp only [callNoFail] at h
  split at h
  swap
  · cases h
  rename_i hc
  split at h
  swap
  · cases h
  rename_i hφ
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨happ, hsp⟩, hnb⟩, hpar⟩ := hc
  obtain ⟨bq, hbq⟩ := eval_bool hty hwf hq1
  obtain ⟨bφ, hbφ⟩ := eval_bool hty hwf hφ
  cases bq
  · simp only [__smtx_model_eval, hbq, hbφ]
    rfl
  obtain ⟨s', hs', us', vs, hq2, hus, hvs, n, v, hres⟩ := hcalled hbq
  obtain ⟨hmem, hbody, hbty, -, -, -⟩ := hEB
  have hhead := congrArg smtHead (hsp.trans hq2)
  simp only [smtHead_spine] at hhead
  have hn : nm (sigOf e).name = nm s'.name := by
    simp only [smtHead] at hhead
    injection hhead
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hmem hs' (nm_inj hn)
  subst hss
  have hargs : smtArgs q.2 = us' := by
    have := congrArg smtArgs hq2
    rw [smtArgs_spine] at this
    simpa [smtArgs] using this
  have hus' : (smtArgs q.2).map (__smtx_model_eval M) = vs.map (trV D) := hargs ▸ hus
  rcases hres with ⟨-, hres⟩ | ⟨happ', -⟩
  swap
  · rw [happ'] at happ
    cases happ
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hwf hpar
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS
    (hS.fresh _ hmem) hwf hvs
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := (sigOf e).params.map Prod.fst) (vs := vs)
    (by simpa using hvs.length_eq.symm)
  have hE : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup (sigOf e).params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]
    exact huT
  have htot : ∀ x T, (sigOf e).params.lookup x = some T →
      ∃ v, lookup_var (env_vars (Env.Env (bind_types [] [] []) bs)) x = .Ok v := by
    intro x T hx
    obtain ⟨u, hu, -⟩ := bind_lookup (sigOf e).params vs bs hbs hvs x T hx
    exact ⟨u, hu⟩
  have hval : Val G O P (Env.Env (bind_types [] [] []) bs) (Inox.Bridge.bodyOf e) := by
    by_cases hn : n ≤ 0
    · rw [fcall_zero hn] at hres
      cases hres
    · rw [fcall_body hbody hn, hbs] at hres
      exact ⟨_, _, hres⟩
  have hf := failO_ok hO hty hS hP callOk_false hbty hE htot hwf' (fun m => hcallsT m (hC m))
    (hVgen bs hbs) hval
  have hev : __smtx_model_eval M (substSmt (bindParams (ptys D (sigOf e).params) (smtArgs q.2))
      (failO D S (fun _ _ => .Boolean false) (sigOf e).params (Inox.Bridge.bodyOf e))) =
      .Boolean false := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hus']
    exact hf
  simp only [__smtx_model_eval, hbq, hev]
  rfl

theorem holds_callNoFailCheck : TagSound callNoFailCheck := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv _ _ _ hEB _ _ _ _ _ _ t ht assums hsub M hM hsat
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Inox.Rules.eval_baseCtx hsat hsub u hu
  · simp only [callNoFailClauses, List.mem_flatMap] at hu
    obtain ⟨q, hq, hu⟩ := hu
    split at hu
    swap
    · simp at hu
    rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
    obtain ⟨htg, hq1⟩ := hc
    obtain ⟨e, he, heu⟩ := List.mem_filterMap.mp hu
    refine eval_callNoFail hO hty hS_sig hP (hEB e he) heu hsat.1 hM.1.1 hq1 ?_
    intro htrue
    simp only [Inox.Rules.allTargets, List.mem_map] at htg
    obtain ⟨c, hc, hcq⟩ := htg
    obtain ⟨bs', hst⟩ := enables_of_mem_targetsOf hc
    have hsem := hM.2 _ hst
    simp only [Inox.Rules.SemOnly] at hsem
    exact hsem.mp (hcq ▸ htrue) q hq hcq.symm

/-- The checks of the facts by the tags of their clauses. -/
def tagCheckList : List TagCheck :=
  [{ tag := some ("root", "no-failure"), check := noFailCheck, sound := holds_noFailCheck },
   { tag := none, check := callNoFailCheck, sound := holds_callNoFailCheck }]

/-- The dispatch of a fact by the tag of its clause: the checks of that tag first, then every check,
for facts that the generator doesn't tag or tags in a way that no check knows (so that a change of
the tags of the generator loses no fact). -/
def tagChecks (r : TermSteps) (tag : ClauseTag) (t : Term) : Bool :=
  (tagCheckList.filter (·.tag == tag)).any (·.check r t) || tagCheckList.any (·.check r t)

/-- The facts that a check of the tag of one of their clauses accepts. -/
def tagI (r : TermSteps) (t : Term) : Bool :=
  (r.facts.zip r.tags).any fun (u, tag) => u == t && tagChecks r tag t

theorem holds_tagI : TagSound tagI := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls hWv hbound hAdt hqs htot t ht
  simp only [tagI, tagChecks, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.mem_filter] at ht
  obtain ⟨_, _, _, ht⟩ := ht
  have : ∃ c ∈ tagCheckList, c.check r t = true := by
    rcases ht with ⟨c, ⟨hc, _⟩, h⟩ | ⟨c, hc, h⟩ <;> exact ⟨c, hc, h⟩
  obtain ⟨c, _, hc⟩ := this
  exact c.sound hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hWv hbound hAdt hqs htot hc

/-- The facts covered by `Inox.Rules.coveredIT`, `Inox.Rules.extraRulesB` (`Dispatched`,
`SameLambda`, `Witness`), N-ary/refined body instantiation (`Inox.Rules.bodyInstNI`), open-junction
completeness (`Inox.Rules.openJunctionB`), equality-aware enables (`Inox.Rules.enablesEqB`),
computable structural equality laws (`Inox.Rules.equalityI`), and path-sensitive ADT/refinement/
assumption/unreachable/root/uninterpreted-call rules (`Inox.Rules.factRulesWithB`, currently with
`invs := []`). -/
def coveredITExt (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (t : Term) (X : List SmtTerm := []) : Bool :=
  Inox.Rules.coveredITX r Rf Rr typed Ra X t ||
  Inox.Rules.extraRulesB r t ||
  (noFunSigsCheck (dataOf r) (sigsR r) &&
    (Inox.Rules.bodyInstNI r Rf typed t || Inox.Rules.enablesEqB r t)) ||
  Inox.Rules.openJunctionB r t ||
  Inox.Rules.equalityI r (eqIdsOf r) t ||
  Inox.Rules.factRulesWithB r Rf Rr typed Ra [] t ||
  tagI r t

/-- `coveredITExt` wrapped with nested-set refinement entailment (`Inox.SetTypings.setJustCoveredN`)
over arbitrary-depth refined integer sets of the input linked with the query (`setNestQs`). -/
def coveredITExtSet (R : InputRead) (r : TermSteps) (L : Link) (t : Term) : Bool :=
  Inox.SetTypings.setJustCoveredN r
    (Inox.SetTypings.nestZsOf
      (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L))
    (coveredITExt r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty (appRefsOf R r L) ·
      (typedVarsX R r L)) t

/-- Whether the input linked with the query satisfies the generalized rules theorem in the intended
model (`Inox.Rules.no_agreeing_model_of_rulesIT`), including field/result/application refinements,
typed query variables, the typings of the variables of the query (`typedVarsX`), `extraRulesB`, `bodyInstNI`, `openJunctionB`, `enablesEqB`,
`equalityI`, and `factRulesWithB` (`invs := []`). -/
def rulesITCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    r.facts.all (coveredITExt r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) · (typedVarsX R r L))

/-- `rulesITCheck` where uncovered facts may also follow from the predicates of arbitrary-depth
nested sets of refined integers of the input (`Inox.Rules.no_agreeing_model_of_rulesITN`). -/
def rulesITSetCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    r.facts.all (coveredITExtSet R r L)

/-- `coveredITExt`, given what `coveredITX` reads from the certificate (`c`), what the rule
recognizers read of it (`k`), whether its signatures are first-order (`fo`) and `eqIdsOf r`
(`ids`). -/
def coveredITExtWith (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (fo : Bool) (ids : List Id)
    (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool) (Ra : List AppRef)
    (t : Term) : Bool :=
  c.covers r t ||
  Inox.Rules.extraRulesBP k r t ||
  (fo && (Inox.Rules.bodyInstNIP k Rf typed t || Inox.Rules.enablesEqBC k r t)) ||
  Inox.Rules.openJunctionB r t ||
  Inox.Rules.equalityIP k ids t ||
  Inox.Rules.factRulesWithB r Rf Rr typed Ra [] t ||
  tagI r t

theorem coveredITExtWith_eq (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef)
    (typed : Bool) (Ra : List AppRef) (t : Term) (X : List SmtTerm := []) :
    coveredITExtWith (Inox.Rules.coverITX r Rf Rr typed Ra X) (Inox.Rules.ruleCtx r)
      (noFunSigsCheck (dataOf r) (sigsR r)) (eqIdsOf r) r Rf Rr typed Ra t =
      coveredITExt r Rf Rr typed Ra t X := by
  simp only [coveredITExtWith, Inox.Rules.coverITX_covers, coveredITExt,
    ← Inox.Rules.extraRulesB_eq_P, ← Inox.Rules.bodyInstNI_eq_P, ← Inox.Rules.enablesEqB_eq_P,
    ← Inox.Rules.equalityI_eq_P]

/-- `rulesITCheck`, reading the certificate once rather than once for each fact. -/
def rulesITCheckOnce (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    (let Rf := L.refinements R
     let Rr := resultRefsOf R r L
     let typed := L.fnT.isEmpty
     let Ra := appRefsOf R r L
     let c := Inox.Rules.coverITX r Rf Rr typed Ra (typedVarsX R r L)
     let fo := noFunSigsCheck (dataOf r) (sigsR r)
     let k := Inox.Rules.ruleCtx r
     let ids := eqIdsOf r
     r.facts.all fun t => coveredITExtWith c k fo ids r Rf Rr typed Ra t)

@[csimp] theorem rulesITCheck_eq_once : @rulesITCheck = @rulesITCheckOnce := by
  funext R r L
  simp only [rulesITCheck, rulesITCheckOnce, coveredITExtWith_eq]

/-- `rulesITSetCheck`, reading the certificate once rather than once for each fact. -/
def rulesITSetCheckOnce (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    (let Rf := L.refinements R
     let Rr := resultRefsOf R r L
     let typed := L.fnT.isEmpty
     let Ra := appRefsOf R r L
     let c := Inox.Rules.coverITX r Rf Rr typed Ra (typedVarsX R r L)
     let fo := noFunSigsCheck (dataOf r) (sigsR r)
     let k := Inox.Rules.ruleCtx r
     let ids := eqIdsOf r
     let nzs := Inox.SetTypings.nestZsOf
       (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L)
     r.facts.all fun t =>
       Inox.SetTypings.setJustCoveredN r nzs
         (fun t => coveredITExtWith c k fo ids r Rf Rr typed Ra t) t)

@[csimp] theorem rulesITSetCheck_eq_once : @rulesITSetCheck = @rulesITSetCheckOnce := by
  funext R r L
  simp only [rulesITSetCheck, rulesITSetCheckOnce, coveredITExtWith_eq]
  rfl

theorem rulesITCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) :
    rulesITCheck { R with interps := is } r L = rulesITCheck R r L := by
  simp only [rulesITCheck, refs_interps, witFlag_interps]
  rfl

theorem rulesITSetCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) :
    rulesITSetCheck { R with interps := is } r L = rulesITSetCheck R r L := by
  simp only [rulesITSetCheck, witFlag_interps]
  rfl

section
set_option linter.concreteInstances false

theorem with_rulesIT_model_base {O : Oracle} (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link) (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1))
    (hplain : plainCheck r = true)
    (hwit : witFlag R r L = true)
    (hsk : (r.skolems = [] ∨ Inox.Justified.cxCheck R r L = true) ∨
      Inox.Justified.cxVacCheck r = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) {vs : List Value} (hsol : InputSolution O R vs)
    (k : ∀ {G : Graph} {bs : List Binding},
      SigOk (dataOf r) (sigsR r) →
      ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) →
      (∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
        __eo_to_smt t = tr (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G (linkProgram R r L) (dataOf r) (sigsR r) s e) →
      (∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e) →
      (∀ a ∈ (pathsOf r).alls, ∃ x T b,
        a = (nm x, trT (dataOf r) T,
          tr (dataOf r) (sigsR r) ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b) ∧
        (QTyped O (linkProgram R r L) (dataOf r) T ∨
          QGuarded G O (linkProgram R r L) (dataOf r) (Env.Env [] bs) x T b) ∧
        QBinder (dataOf r) (sigsR r) x T ∧
        HasTy (dataOf r) (sigsR r)
          ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b .BooleanType ∧
        asmC G O (linkProgram R r L) (Env.Env [] bs) [.Param x T] b = some true) →
      (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        model_wf M →
        (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
        Inox.Justified.CxOk r M) →
      WitsV G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      RrOk G O (linkProgram R r L) (dataOf r) (sigsR r) (resultRefsOf R r L) →
      (resultRefsOf R r L ≠ [] → NoApp (sigsR r)) →
      (∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
        ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w) →
      (L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)) →
    RaOk G O (linkProgram R r L) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L) →
    Inox.SetTypings.SetOkN (Env.Env [] bs)
      (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L) →
    Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (codesT (linkCd O R.program)) L.tys →
    Inox.Rules.TypedVars (dataOf r) O R.program (L.sig R).ctors
      (codesT (linkCd O R.program))
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) L.tys
      (L.typedVars R) →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      ¬ Satisfies M r.base) :
    False := by
  have ⟨_, _, bs0, hbs0, _⟩ := hsol
  obtain ⟨G, vs', ⟨hG, hU, hRr, hGd, hNA, hT, hRa, hWv, ⟨-, -, -, hTysG, hTVs⟩, hSS, hS⟩, hNest⟩ :=
    input_link_model_base_nest hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hsol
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
        (qh_conds hO (SolutionQ.qh (feval_of_truth_q hO hty hS_sig hP hq0 hEnv) hn) p hp)⟩
  have hcx : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Inox.Justified.CxOk r M := by
    rcases hsk with (hnil | hcxChk) | hvac
    · intro M _ _ _ c k q ψ hm
      rw [hnil] at hm
      cases hm
    · intro M hM hwf _
      exact Inox.Justified.cxOk_of_free hty hcxChk (hSS bs hbs).1 hwf hM.1
    · intro M _ hwf hb
      exact Inox.Justified.cxOk_of_vac hty hwf hvac hb
  have hSetN : Inox.SetTypings.SetOkN (Env.Env [] bs)
      (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L) :=
    setOkN_of_input_same hO hTW hft hsol hbs0 (hNest bs0 bs hbs0 hbs)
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
  exact k hS_sig hP hEnv hbase hE hEB (allBodies_ok hO hS_sig.data hP.data (guardsOk_mono (hGd (Env.Env [] bs)) hgL) hsolP) hcx (hWv bs hbs hwit) hsolP
    hRr (fun h => hNA (.inl h)) (fun x A hx => Inox.Bridge.bind_lookup_val _ _ _ hbs x A hx)
    (fun hfn => Inox.AdtTypings.adtOk_of_forall₂ (hT hfn) hbs) (hRa bs hbs) hSetN hTysG (hTVs bs hbs)
    M ⟨hcalls, hvars, hpcalls⟩
    ⟨hw, base_true_of_solutionQR hO hty hsrc hplain hG hU hvs hbs hsolQR hw ⟨hcalls, hvars⟩⟩

private theorem with_rulesIT_model {O : Oracle} (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link) (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1))
    (hplain : plainCheck r = true)
    (hin : Inox.Rules.intendedCheck r = true) (hwit : witFlag R r L = true)
    (hsk : (r.skolems = [] ∨ Inox.Justified.cxCheck R r L = true) ∨
      Inox.Justified.cxVacCheck r = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) {vs : List Value} (hsol : InputSolution O R vs)
    (k : ∀ {G : Graph} {bs : List Binding},
      SigOk (dataOf r) (sigsR r) →
      ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) →
      (Inox.Rules.targetsOf r.fresh).Nodup →
      (∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
        __eo_to_smt t = tr (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G (linkProgram R r L) (dataOf r) (sigsR r) s e) →
      (∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e) →
      (∀ a ∈ (pathsOf r).alls, ∃ x T b,
        a = (nm x, trT (dataOf r) T,
          tr (dataOf r) (sigsR r) ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b) ∧
        (QTyped O (linkProgram R r L) (dataOf r) T ∨
          QGuarded G O (linkProgram R r L) (dataOf r) (Env.Env [] bs) x T b) ∧
        QBinder (dataOf r) (sigsR r) x T ∧
        HasTy (dataOf r) (sigsR r)
          ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b .BooleanType ∧
        asmC G O (linkProgram R r L) (Env.Env [] bs) [.Param x T] b = some true) →
      (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        model_wf M →
        (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
        Inox.Justified.CxOk r M) →
      WitsV G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      RrOk G O (linkProgram R r L) (dataOf r) (sigsR r) (resultRefsOf R r L) →
      (resultRefsOf R r L ≠ [] → NoApp (sigsR r)) →
      (∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
        ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w) →
      (L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)) →
    RaOk G O (linkProgram R r L) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L) →
    Inox.SetTypings.SetOkN (Env.Env [] bs)
      (setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L) →
    Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (codesT (linkCd O R.program)) L.tys →
    Inox.Rules.TypedVars (dataOf r) O R.program (L.sig R).ctors
      (codesT (linkCd O R.program))
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) L.tys
      (L.typedVars R) →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      ¬ Satisfies M r.base) :
    False := by
  have hnd : (Inox.Rules.targetsOf r.fresh).Nodup := by
    simp only [Inox.Rules.intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact hin.1
  exact with_rulesIT_model_base hO hEC hRsp hty hsrc L hgL hplain hwit hsk hlink htyped hft hfnT
    hinst hit hTW hTQ hsol fun {G} {bs} hS_sig hP hEnv => k (G := G) (bs := bs) hS_sig hP hEnv hnd

mutual
private theorem hasV_toFunAny (inst : FunTyping) (D : List Data) :
    ∀ (v : Value) (T : Ty), @HasV inst D v T → @HasV FunTyping.any D v T
  | .IntV _, .IntegerType, h => h
  | .BoolV _, .BooleanType, h => h
  | .RealV _ _, .RealType, h => h
  | .BVV _ _ _, .BVType _ _, h => h
  | .StringV _, .StringType, h => h
  | .ADTV _ _ vs, .ADTType _ [], h => by
    obtain ⟨rfl, d, i, fs, hfc, rfl, hvs⟩ := h
    exact ⟨rfl, d, i, fs, hfc, rfl, hasVs_toFunAny inst D vs (fs.map Prod.snd) hvs⟩
  | .SetV _ xs, .SetType A, h => by
    obtain ⟨hB, hA, hxs⟩ := h
    exact ⟨hB, hA, hasVall_toFunAny inst D xs A hxs⟩
  | .MapV _ _ es d, .MapType A B, h => by
    obtain ⟨rfl, rfl, hA, hB, hk, hd, hes⟩ := h
    exact ⟨rfl, rfl, hA, hB, hk, hasV_toFunAny inst D d _ hd, hasEs_toFunAny inst D es _ _ hes⟩
  | .ClosureV _ _ _, .FunctionType _ _, h => ⟨h.1, trivial⟩
  | .TupleV vs, .TupleType Ts, h => ⟨h.1, hasVs_toFunAny inst D vs Ts h.2⟩

private theorem hasVs_toFunAny (inst : FunTyping) (D : List Data) :
    ∀ (vs : List Value) (Ts : List Ty), @HasVs inst D vs Ts → @HasVs FunTyping.any D vs Ts
  | [], [], _ => trivial
  | v :: vs, T :: Ts, h => ⟨hasV_toFunAny inst D v T h.1, hasVs_toFunAny inst D vs Ts h.2⟩

private theorem hasVall_toFunAny (inst : FunTyping) (D : List Data) :
    ∀ (vs : List Value) (T : Ty), @HasVall inst D vs T → @HasVall FunTyping.any D vs T
  | [], _, _ => trivial
  | v :: vs, T, h => ⟨hasV_toFunAny inst D v T h.1, hasVall_toFunAny inst D vs T h.2⟩

private theorem hasEs_toFunAny (inst : FunTyping) (D : List Data) :
    ∀ (es : List MapEntry) (A B : Ty), @HasEs inst D es A B → @HasEs FunTyping.any D es A B
  | [], _, _, _ => trivial
  | .MapEntry k w :: es, A, B, h =>
    ⟨hasV_toFunAny inst D k A h.1, hasV_toFunAny inst D w B h.2.1,
      hasEs_toFunAny inst D es A B h.2.2⟩
end

private theorem noFunTyList_of_all {α : Type _} {f : α → Ty} :
    ∀ {xs : List α}, (∀ x ∈ xs, noFunTy (f x) = true) → noFunTyList (xs.map f) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, noFunTyList, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self,
      noFunTyList_of_all fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

mutual
private theorem hasV_ofFunAny (inst : FunTyping) (D : List Data) (hD : noFunData D = true) :
    ∀ (v : Value) (T : Ty), noFunTy T = true →
      @HasV FunTyping.any D v T → @HasV inst D v T
  | .IntV _, .IntegerType, _, h => h
  | .BoolV _, .BooleanType, _, h => h
  | .RealV _ _, .RealType, _, h => h
  | .BVV _ _ _, .BVType _ _, _, h => h
  | .StringV _, .StringType, _, h => h
  | .ADTV _ _ vs, .ADTType _ [], _, h => by
    obtain ⟨rfl, d, i, fs, hfc, rfl, hvs⟩ := h
    obtain ⟨hd, hget⟩ := findCtor_spec hfc
    have hfs : noFunTyList (fs.map Prod.snd) = true :=
      noFunTyList_of_all fun p hp =>
        List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hD d hd)
          _ (List.mem_of_getElem? hget)) p hp
    exact ⟨rfl, d, i, fs, hfc, rfl, hasVs_ofFunAny inst D hD vs (fs.map Prod.snd) hfs hvs⟩
  | .SetV _ xs, .SetType A, hT, h => by
    obtain ⟨hB, hA, hxs⟩ := h
    exact ⟨hB, hA, hasVall_ofFunAny inst D hD xs A hT hxs⟩
  | .MapV _ _ es d, .MapType A B, hT, h => by
    simp only [noFunTy, Bool.and_eq_true] at hT
    obtain ⟨rfl, rfl, hA, hB, hk, hd, hes⟩ := h
    exact ⟨rfl, rfl, hA, hB, hk, hasV_ofFunAny inst D hD d _ hT.2 hd,
      hasEs_ofFunAny inst D hD es _ _ hT.1 hT.2 hes⟩
  | .ClosureV _ _ _, .FunctionType _ _, hT, _ => by simp [noFunTy] at hT
  | .TupleV vs, .TupleType Ts, hT, h =>
    ⟨h.1, hasVs_ofFunAny inst D hD vs Ts hT h.2⟩

private theorem hasVs_ofFunAny (inst : FunTyping) (D : List Data) (hD : noFunData D = true) :
    ∀ (vs : List Value) (Ts : List Ty), noFunTyList Ts = true →
      @HasVs FunTyping.any D vs Ts → @HasVs inst D vs Ts
  | [], [], _, _ => trivial
  | v :: vs, T :: Ts, hT, h => by
    simp only [noFunTyList, Bool.and_eq_true] at hT
    exact ⟨hasV_ofFunAny inst D hD v T hT.1 h.1, hasVs_ofFunAny inst D hD vs Ts hT.2 h.2⟩

private theorem hasVall_ofFunAny (inst : FunTyping) (D : List Data) (hD : noFunData D = true) :
    ∀ (vs : List Value) (T : Ty), noFunTy T = true →
      @HasVall FunTyping.any D vs T → @HasVall inst D vs T
  | [], _, _, _ => trivial
  | v :: vs, T, hT, h =>
    ⟨hasV_ofFunAny inst D hD v T hT h.1, hasVall_ofFunAny inst D hD vs T hT h.2⟩

private theorem hasEs_ofFunAny (inst : FunTyping) (D : List Data) (hD : noFunData D = true) :
    ∀ (es : List MapEntry) (A B : Ty), noFunTy A = true → noFunTy B = true →
      @HasEs FunTyping.any D es A B → @HasEs inst D es A B
  | [], _, _, _, _, _ => trivial
  | .MapEntry k w :: es, A, B, hA, hB, h =>
    ⟨hasV_ofFunAny inst D hD k A hA h.1, hasV_ofFunAny inst D hD w B hB h.2.1,
      hasEs_ofFunAny inst D hD es A B hA hB h.2.2⟩
end

mutual
private theorem noFunTy_of_field {ns : List Id} :
    ∀ (T : Ty), Inox.Bridge.fieldTyN ns T = true → noFunTy T = true
  | T, h => by
    cases T with
    | TupleType Ts =>
      simp only [Inox.Bridge.fieldTyN] at h
      simp only [noFunTy]
      exact noFunTyList_of_field Ts h
    | SetType A =>
      simp only [Inox.Bridge.fieldTyN] at h
      simpa [noFunTy] using noFunTy_of_field A h
    | MapType A B =>
      simp only [Inox.Bridge.fieldTyN, Bool.and_eq_true] at h
      simp [noFunTy, noFunTy_of_field A h.1, noFunTy_of_field B h.2]
    | _ => simp_all [Inox.Bridge.fieldTyN, noFunTy, noFunTyList]

private theorem noFunTyList_of_field {ns : List Id} :
    ∀ (Ts : List Ty), Inox.Bridge.fieldTyNL ns Ts = true → noFunTyList Ts = true
  | [], _ => by simp [noFunTyList]
  | T :: Ts, h => by
    simp only [Inox.Bridge.fieldTyNL, Bool.and_eq_true] at h
    simp only [noFunTyList, Bool.and_eq_true]
    exact ⟨noFunTy_of_field T h.1, noFunTyList_of_field Ts h.2⟩
end

/-- The types of the parameters of quantifiers have no functions. -/
private theorem noFunTy_of_binder {D : List Data} {S : List Sig} {x : Id} {T : Ty}
    (hB : QBinder D S x T) : noFunTy T = true := by
  have base : ∀ {U}, QBaseTy D U → noFunTy U = true := by
    intro U hb
    rcases hb with rfl | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, hs, -⟩
    · rfl
    · rfl
    · rfl
    · first | rfl
    · exact noFunTy_of_field U (Inox.Bridge.fieldTyN_of_top hs)
  have hrec : ∀ {U}, QBindTy D U → noFunTy U = true := by
    intro U hq
    induction hq with
    | base hb => exact base hb
    | set _ ih => simpa [noFunTy] using ih
    | map _ _ ihA ihB => simp [noFunTy, ihA, ihB]
    | real => rfl
  exact hrec hB.data

private theorem qTyped_toFunAny (inst : FunTyping) [FunCodes] {O : Oracle} {P : Program}
    {D : List Data} {T : Ty} (hD : noFunData D = true) (hT : noFunTy T = true)
    (h : @QTyped inst _ O P D T) : @QTyped FunTyping.any _ O P D T :=
  fun env u hv hn => h env u (hasV_ofFunAny inst D hD u T hT hv) hn

private theorem qGuarded_toFunAny (inst : FunTyping) [FunCodes] {G : Graph} {O : Oracle}
    {P : Program} {D : List Data} {env : Env} {x : Id} {T : Ty} {b : Expr}
    (hD : noFunData D = true) (hT : noFunTy T = true)
    (h : @QGuarded inst _ G O P D env x T b) : @QGuarded FunTyping.any _ G O P D env x T b := by
  obtain ⟨g, b', hb, hg⟩ := h
  refine ⟨g, b', hb, @GuardOk.mk FunTyping.any _ G O P D env x T g ?_ ?_⟩
  · intro u hu
    exact hg.total u (hasV_ofFunAny inst D hD u T hT hu)
  · intro u n hu he
    obtain ⟨v, h1, h2, h3⟩ := hg.typed u n (hasV_ofFunAny inst D hD u T hT hu) he
    exact ⟨v, h1, hasV_toFunAny inst D v T h2, h3⟩

private theorem forall₂_hasV_toFunAny (inst : FunTyping) (D : List Data) :
    ∀ {vs : List Value} {Ts : List Ty},
      List.Forall₂ (fun v T => (letI := inst; HasV D v T)) vs Ts →
      List.Forall₂ (fun v T => (letI := FunTyping.any; HasV D v T)) vs Ts
  | [], [], .nil => .nil
  | v :: _, T :: _, .cons h tl =>
    .cons (hasV_toFunAny inst D v T h) (forall₂_hasV_toFunAny inst D tl)

private theorem forall₂_hasV_ofFunAny (inst : FunTyping) (D : List Data) (hD : noFunData D = true) :
    ∀ {vs : List Value} {Ts : List Ty}, noFunTyList Ts = true →
      List.Forall₂ (fun v T => (letI := FunTyping.any; HasV D v T)) vs Ts →
      List.Forall₂ (fun v T => (letI := inst; HasV D v T)) vs Ts
  | [], [], _, .nil => .nil
  | v :: _, T :: _, hT, .cons h tl => by
    simp only [noFunTyList, Bool.and_eq_true] at hT
    exact .cons (hasV_ofFunAny inst D hD v T hT.1 h) (forall₂_hasV_ofFunAny inst D hD hT.2 tl)

private theorem envTy_toFunAny (inst : FunTyping) {D : List Data} {Γ : List (Id × Ty)} {env : Env}
    (h : @EnvTy inst D Γ env) : @EnvTy FunTyping.any D Γ env :=
  fun x T hx w hw => hasV_toFunAny inst D w T (h x T hx w hw)

private theorem progTy_toFunAny (inst : FunTyping) {G : Graph} {O : Oracle}
    {D : List Data} {S : List Sig} {P : Program} (hNF : noFunSigsCheck D S = true)
    (h : (letI := inst; ProgTy G O D S P)) : @ProgTy FunTyping.any _ G O D S P := by
  simp only [noFunSigsCheck, noFunSig, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hNF
  obtain ⟨hD, hS⟩ := hNF
  refine ⟨fun s hs => ⟨fun hp => ?_, (h.1 s hs).2⟩, h.2.1, fun s hs hf => ?_, ?_⟩
  · have hsn := hS s hs
    rcases (h.1 s hs).1 hp with ⟨happ, hb | hg | hfl⟩ | happ
    · exact .inl ⟨happ, .inl hb⟩
    · refine .inl ⟨happ, .inr (.inl ?_)⟩
      obtain ⟨g, hgn, hg⟩ := hg
      refine ⟨g, hgn, fun vs v hvs hv => ?_⟩
      have hvs' := forall₂_hasV_ofFunAny inst D hD
        (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') hvs
      have hr := hg vs v hvs' hv
      refine ⟨hasV_toFunAny inst D v s.ret hr.1, fun vs' v' hvs'2 heq hv' => ?_⟩
      have hvs2 := forall₂_hasV_ofFunAny inst D hD
        (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') hvs'2
      exact hr.2 vs' v' hvs2 heq hv'
    · refine .inl ⟨happ, .inr (.inr ?_)⟩
      obtain ⟨hr, hgn, hp, happ', hfl⟩ := hfl
      refine ⟨hr, hgn, hp, happ', fun f vs f' vs' h1 h2 => ?_⟩
      have h1' := forall₂_hasV_ofFunAny inst D hD
        (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') h1
      have h2' := forall₂_hasV_ofFunAny inst D hD
        (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') h2
      exact hfl f vs f' vs' h1' h2'
    · rw [happ.1] at hsn; simp at hsn
  · have hsn := hS s hs
    rw [hf] at hsn; simp at hsn
  · exact @ordOk_of_none FunTyping.any _ G S fun s hs => (hS s hs).1.1.2

private theorem intended_toFunAny (inst : FunTyping) {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env} {r : TermSteps}
    {M : SmtModel} (hNF : noFunSigsCheck D S = true)
    (h : (letI := inst; Inox.Rules.Intended G O P D S Γ env r M)) :
    @Inox.Rules.Intended FunTyping.any _ G O P D S Γ env r M := by
  simp only [noFunSigsCheck, noFunSig, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hNF
  obtain ⟨hD, hS⟩ := hNF
  have hcalls : ∀ m, @CallsOk FunTyping.any _ G O P D S m M := fun m => by
    refine ⟨fun s hs hp tenv vs v hvs hc => ?_, fun s hs ha => ?_, fun s hs hf => ?_⟩
    · have hsn := hS s hs
      have hvs' := forall₂_hasV_ofFunAny inst D hD
        (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') hvs
      exact (h.1.1 m).1 s hs hp tenv vs v hvs' hc
    · have hsn := hS s hs; rw [ha] at hsn; simp at hsn
    · have hsn := hS s hs; rw [hf] at hsn; simp at hsn
  have hpcalls : ∀ m, @PCallsOk FunTyping.any _ G O P D S m M := fun m s hs hp tenv vs b hvs ht => by
    have hsn := hS s hs
    have hvs' := forall₂_hasV_ofFunAny inst D hD
      (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') hvs
    exact (h.1.2.2 m) s hs hp tenv vs b hvs' ht
  have hcalled : ∀ c, @Called FunTyping.any _ G O P D S M c ↔
      (letI := inst; Called G O P D S M c) := fun c => by
    constructor <;> rintro ⟨s, hs, us, vs, hc, hus, hvs, hn⟩
    · have hsn := hS s hs
      have hvs' := forall₂_hasV_ofFunAny inst D hD
        (noFunTyList_of_all fun p hp' => hsn.1.2 p hp') hvs
      exact ⟨s, hs, us, vs, hc, hus, hvs', hn⟩
    · exact ⟨s, hs, us, vs, hc, hus, forall₂_hasV_toFunAny inst D hvs, hn⟩
  refine ⟨⟨hcalls, h.1.2.1, hpcalls⟩, fun st hst => ?_⟩
  have hsem := h.2 st hst
  cases st with
  | enables c bs =>
    simp only [Inox.Rules.SemOnly, Inox.Rules.StartMeans, Inox.Rules.callMeans] at hsem ⊢
    exact ⟨fun hc q hq hqc => (hcalled q.2).mpr (hsem.1 hc q hq hqc),
      fun hm => hsem.2 fun q hq hqc => (hcalled q.2).mp (hm q hq hqc)⟩
  | _ => exact hsem

private theorem holds_coveredITExt {G : Graph} {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (hTQ : O.TypingWF (linkProgram R r L)) [inst : Inox.Bridge.FunTyping]
    (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (hnd : (Inox.Rules.targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G (linkProgram R r L) (dataOf r) (sigsR r) s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b,
      a = (nm x, trT (dataOf r) T,
        tr (dataOf r) (sigsR r) ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b) ∧
      (QTyped O (linkProgram R r L) (dataOf r) T ∨
        QGuarded G O (linkProgram R r L) (dataOf r) (Env.Env [] bs) x T b) ∧
      QBinder (dataOf r) (sigsR r) x T ∧
      HasTy (dataOf r) (sigsR r)
        ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b .BooleanType ∧
      asmC G O (linkProgram R r L) (Env.Env [] bs) [.Param x T] b = some true)
    (hWv : WitsV G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
    (hbound : L.fnT.isEmpty = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (hAdt : L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (hin : Inox.Rules.intendedCheck r = true)
    (hRr : RrOk G O (linkProgram R r L) (dataOf r) (sigsR r) (resultRefsOf R r L))
    (hNA : resultRefsOf R r L ≠ [] → NoApp (sigsR r))
    (hRa : RaOk G O (linkProgram R r L) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L))
    {t : Term} {X : List SmtTerm}
    (ht : coveredITExt r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty (appRefsOf R r L) t X
      = true) :
    Inox.Rules.coveredITX r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) X t = true ∨
      ∀ assums, extend r.base r.fresh ⊆ assums →
        Holds (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) assums t := by
  have hallsAny : noFunSigsCheck (dataOf r) (sigsR r) = true → ∀ a ∈ (pathsOf r).alls,
      ∃ x T b, a = (nm x, trT (dataOf r) T,
        tr (dataOf r) (sigsR r) ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b) ∧
      (@QTyped FunTyping.any _ O (linkProgram R r L) (dataOf r) T ∨
        @QGuarded FunTyping.any _ G O (linkProgram R r L) (dataOf r) (Env.Env [] bs) x T b) ∧
      QBinder (dataOf r) (sigsR r) x T ∧
      HasTy (dataOf r) (sigsR r)
        ((x, T) :: varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) b .BooleanType ∧
      asmC G O (linkProgram R r L) (Env.Env [] bs) [.Param x T] b = some true := by
    intro hNF a ha
    obtain ⟨x, T, b, h1, h2, h3, h4⟩ := halls a ha
    simp only [noFunSigsCheck, Bool.and_eq_true] at hNF
    exact ⟨x, T, b, h1, h2.imp (qTyped_toFunAny inst hNF.1 (noFunTy_of_binder h3))
      (qGuarded_toFunAny inst hNF.1 (noFunTy_of_binder h3)), h3, h4⟩
  simp only [coveredITExt, Bool.or_eq_true, Bool.and_eq_true] at ht
  rcases ht with (((((hcov | hext) | ⟨hNF, hbi | hee⟩) | hoj) | heq) | hfr) | htag
  · exact .inl hcov
  · refine .inr fun assums hsub =>
      Inox.Rules.holds_extraRulesB hO hTQ hty hS_sig hP hEnv rfl rfl rfl hnd hbase hE
        halls hWv hext hsub
  · refine .inr fun assums hsub M hM hsat =>
      @Inox.Rules.holds_bodyInstNI G O (linkProgram R r L) (linkProgram R r L) (dataOf r) (sigsR r)
        hO hTQ hty hS_sig (progTy_toFunAny inst hNF hP) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L)) .NoFunctionEquality rfl
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (envTy_toFunAny inst hEnv) L.fnT.isEmpty hbound hAdt r rfl rfl rfl hnd hbase hE hEB
        (hallsAny hNF)
        M (intended_toFunAny inst hNF hM) assums hsub hsat t hbi
  · refine .inr fun assums hsub M hM hsat =>
      @Inox.Rules.holds_enablesEqB G O (linkProgram R r L) (dataOf r) (sigsR r)
        hO (linkProgram R r L) hTQ hty hS_sig (progTy_toFunAny inst hNF hP)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (envTy_toFunAny inst hEnv) r hnd hbase hE (hallsAny hNF) t hee assums hsub
        M (intended_toFunAny inst hNF hM) hsat
  · refine .inr fun assums hsub => Inox.Rules.holds_openJunctionB hty hoj hsub
  · have hlaws : Inox.Rules.EqLaws G O (linkProgram R r L) (dataOf r) (sigsR r) (eqIdsOf r) :=
      Inox.Rules.eqLaws_of_check hO hS_sig hP hEB (eqLawsCheck_eqIdsOf r)
    refine .inr fun assums hsub =>
      Inox.Rules.holds_equalityI hO hTQ hty hS_sig hP hEnv hnd hbase hE halls hlaws heq hsub
  · refine .inr fun assums hsub =>
      Inox.Rules.holds_factRulesWithB hO hTQ hty hS_sig hP hEnv hin rfl rfl rfl hbase hE hEB
        halls (eqs := r.equations) (extra := freeDefs (freeSigs r) (freeBodies R r L))
        (fe := .NoFunctionEquality) rfl hqs hRr hNA hbound hAdt hRa (invs := [])
        (fun _ _ h => by cases h) hfr hsub
  · exact .inr (holds_tagI hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hWv hbound hAdt hqs htot
      htag)

/-- `no_input_solution_rulesIT`, at a fixed input `R`. -/
theorem no_input_solution_rulesIT_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesITCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  simp only [rulesITCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hrules
  obtain ⟨⟨⟨hin, hwit⟩, hsk⟩, hall⟩ := hrules
  refine with_rulesIT_model hO hEC hRsp hty hsrc L hgL hplain hin hwit hsk hlink htyped hft hfnT hinst
    hit hTW hTQ hsol fun {G} {bs} hS_sig hP hEnv hnd hbase hE hEB halls hcx hWv hqs hRr hNA
    htot hAdt hRa _ hTysG hTV => ?_
  have hbound : L.fnT.isEmpty = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w := fun _ x A _ hx => htot x A hx
  have hfacts : FactsHoldExcept (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧
        True)
      (Inox.Rules.coveredITX r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
        (appRefsOf R r L) (typedVarsX R r L))
      (extend r.base r.fresh) r.facts := by
    have := Inox.Justified.factsHoldExcept_weaken
      (cov1 := Inox.Rules.coveredITX r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
        (appRefsOf R r L) (typedVarsX R r L))
      (cov2 := (coveredITExt r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
        (appRefsOf R r L) · (typedVarsX R r L)))
      (base := extend r.base r.fresh) (L := r.facts)
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ True)
      (fun t ht => by
        rcases holds_coveredITExt hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hWv
          hbound hAdt hqs htot hin hRr hNA hRa ht with hcov | hhold
        · exact .inl hcov
        · exact .inr fun assums hsub M hM hsat =>
            hhold assums (fun a ha => hsub a (List.mem_append_left _ ha)) M hM.1 hsat)
      [] r.facts (by simp) (by simpa using factsHoldExcept_of_all hall)
    simpa using this
  -- the typings of the variables of the query hold in the intended models
  have hX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → True →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ typedVarsX R r L, __smtx_model_eval M c = SmtValue.Boolean true :=
    fun M hM _ _ => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG hTV
      (hM.1.1 1) hM.1.2.1
  exact fun M hA => Inox.Rules.no_agreeing_model_of_rulesITK_nf sound hO hTQ hty hS_sig hP hEnv
    hAccept hr hcheck htrust hapart hin rfl rfl hbase hE hEB halls hcx rfl hWv rfl hqs hRr hNA
    (fun _ => rfl) hbound (fun ht => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt ht)) hRa (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) hX hfacts
    M hA trivial

/-- Where the input linked with the query (`linkCheck`) satisfies the generalized rules theorem
in the intended model (`rulesITCheck`), the input has no solution, whatever the interpretations of
its uninterpreted functions. -/
theorem no_input_solution_rulesIT {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesITCheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_rulesIT_at sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L
    hapart hplain (by rw [rulesITCheck_interps]; exact hrules) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit hTW (by rw [lp_interps]; exact hTQ) hgL

/-- `no_input_solution_rulesIT_sets`, at a fixed input `R`, using arbitrary-depth nested sets
(`setNestQs`). -/
theorem no_input_solution_rulesIT_sets_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesITSetCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ vs, ¬ InputSolution O R vs := by
  intro vs hsol
  simp only [rulesITSetCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hrules
  obtain ⟨⟨⟨hin, hwit⟩, hsk⟩, hall⟩ := hrules
  refine with_rulesIT_model hO hEC hRsp hty hsrc L hgL hplain hin hwit hsk hlink htyped hft hfnT hinst
    hit hTW hTQ hsol fun {G} {bs} hS_sig hP hEnv hnd hbase hE hEB halls hcx hWv hqs hRr hNA
    htot hAdt hRa hSetN hTysG hTV => ?_
  have hbound : L.fnT.isEmpty = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w := fun _ x A _ hx => htot x A hx
  let qs := setNestQs R (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) L
  have hqsN : ∀ q k y e, (q, k, y, e) ∈ qs →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q =
        some (Inox.SetTypings.setTyN k) :=
    fun _ _ _ _ hm => setNestQs_Γ hm
  have hfacts : FactsHoldExcept (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
      (Inox.Rules.coveredITNX r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
        (appRefsOf R r L) (typedVarsX R r L) qs)
      (extend r.base r.fresh) r.facts := by
    have := Inox.Justified.factsHoldExcept_weaken
      (cov1 := Inox.Rules.coveredITNX r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
        (appRefsOf R r L) (typedVarsX R r L) qs)
      (cov2 := coveredITExtSet R r L)
      (base := extend r.base r.fresh) (L := r.facts)
      (Good := Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
      (fun t ht => by
        simp only [coveredITExtSet, Inox.SetTypings.setJustCoveredN, Bool.or_eq_true] at ht
        rcases ht with ht | ht
        · rcases holds_coveredITExt hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hWv
            hbound hAdt hqs htot hin hRr hNA hRa ht with hcov | hhold
          · exact .inl (by simp [Inox.Rules.coveredITNX, Inox.SetTypings.setJustCoveredN, hcov])
          · exact .inr fun assums hsub => hhold assums fun a ha => hsub a (List.mem_append_left _ ha)
        · exact .inl (by simp [Inox.Rules.coveredITNX, Inox.SetTypings.setJustCoveredN, ht, qs]))
      [] r.facts (by simp) (by simpa using factsHoldExcept_of_all hall)
    simpa using this
  -- the typings of the variables of the query hold in the intended models
  have hX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ typedVarsX R r L, __smtx_model_eval M c = SmtValue.Boolean true :=
    fun M hM _ => typedVarsX_hold hO hTW (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hTysG hTV
      (hM.1.1 1) hM.1.2.1
  exact Inox.Rules.no_agreeing_model_of_rulesITN sound hO hTQ hty hS_sig hP hEnv hAccept hr hcheck
    htrust hapart hin rfl rfl hbase hE hEB halls hcx rfl hWv rfl hqs hRr hNA (fun _ => rfl)
    hbound hAdt hRa hqsN hSetN hX hfacts

/-- Where the input linked with the query (`linkCheck`) satisfies the generalized rules theorem
with arbitrary-depth nested sets of refined integers (`rulesITSetCheck`), the input has no
solution, whatever the interpretations of its uninterpreted functions. -/
theorem no_input_solution_rulesIT_sets {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hapart : apart (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true) (hrules : rulesITSetCheck R r L = true)
    {sk ms gd ps : Bool} (_hR : readInput certificate sk ms gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.tys.map (·.1)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps]
  exact no_input_solution_rulesIT_sets_at sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc L
    hapart hplain (by rw [rulesITSetCheck_interps]; exact hrules) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit hTW (by rw [lp_interps]; exact hTQ) hgL

end

/-! ## Gated lambda-capture and body-lambda bridge (`LamExtract`, `BodyLam`, `FRespectsGraph`) -/

section LambdaRules
set_option linter.concreteInstances false

/-- Syntactic check ensuring `L` adds no `appGraph` entries, so `appGraph` equals `noGraph`. -/
def noAppGraphCheck (L : Link) : Bool :=
  L.ψ.isEmpty && L.ψr.isEmpty && L.gt.isEmpty && L.wa.isEmpty &&
  L.υ.isEmpty && L.mg.isEmpty && L.cs.isEmpty && L.lm.isEmpty && L.fps.isEmpty && L.lc.isEmpty &&
  L.tys.isEmpty && L.gf.isEmpty

theorem appGraph_eq_noGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link)
    (C : Inox.Lowered.Codes) (D : List Data) (h : noAppGraphCheck L = true) :
    appGraph cd O R L C D = noGraph := by
  simp only [noAppGraphCheck, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hψ, hψr⟩, hgt⟩, hwa⟩, hυ⟩, hmg⟩, hcs⟩, hlm⟩, hfps⟩, hlc⟩, htys⟩, hgf⟩ := h
  funext g
  simp only [appGraph, Link.appTy, mergeGraph, typingGraph, gfGraph, hψ, hψr, hgt, hwa, hυ, hmg,
    hcs, hlm, hfps, hlc, htys, hgf, Option.map_none, Option.or_none, Option.bind_none,
    List.find?_nil, List.lookup_nil, List.any_nil, Bool.false_eq_true, ↓reduceIte, noGraph]

/-- When `G = noGraph`, `linkProgram R r L` has `NoExt`, yielding `Inox.FEquivalent.FRespects` via
`Inox.Rules.fRespects_noGraph` whenever the oracle preserves `WF` across `QEquiv.SQ`. -/
theorem fRespects_linkProgram_noGraph {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} (hTQ : O.TypingWF (linkProgram R r L))
    (hSQ : ∀ q q', QEquiv.SQ q q' → O.WF q → O.WF q') :
    Inox.FEquivalent.FRespects noGraph O (linkProgram R r L) :=
  Inox.Rules.fRespects_noGraph hO hRsp
    (Inox.Rules.extRespects_of_noExt hO hRsp rfl)
    (Inox.Rules.typesRespect_of_sq hTQ hSQ)

/-- The non-`AppInj` lambda rules (`lamFailsB`, `lamEqExtCapB`, `lamEqIntCapB`, `lamNeIntB`)
over capture sites `cs`, requiring no `FRespects`. -/
def lamCapINoUnfold (r : TermSteps) (D : List Data) (S : List Sig) (cs : List Inox.Rules.CapSite)
    (t : Term) : Bool :=
  let sites := cs.map (·.site)
  Inox.Rules.lamFailsB r D S sites t ||
  Inox.Rules.lamEqExtCapB r D cs t ||
  Inox.Rules.lamEqIntCapB r D cs t ||
  Inox.Rules.lamNeIntB r D sites t

/-- The non-`AppInj` lambda rules over lambda sites `sites`, requiring no `FRespects`. -/
def lamINoUnfold (r : TermSteps) (D : List Data) (S : List Sig) (sites : List Inox.Rules.LamSite)
    (t : Term) : Bool :=
  lamCapINoUnfold r D S (sites.map fun q => Inox.Rules.CapSite.mk q []) t

/-- Combined computable fact check extending `coveredITExtSet` with query-level extracted lambda
sites (`sitesOfLams0`, `extraRulesSitesB`) and function-body lambda capture sites
(`bodyCapSites0`, `lamCapI` / `lamCapINoUnfold`), gating `AppInj`-requiring `lamUnfoldB` on
`withUnfold`. -/
def coveredITExtLam (R : InputRead) (r : TermSteps) (L : Link) (withUnfold : Bool)
    (t : Term) : Bool :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let sites := Inox.Rules.sitesOfLams0 Γ r
  let bodyCs := Inox.Rules.bodyCapSites0 r
  Inox.SetTypings.setJustCoveredN r
    (Inox.SetTypings.nestZsOf (setNestQs R Γ L))
    (fun t =>
      coveredITExt r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty (appRefsOf R r L) t ||
      Inox.Rules.extraRulesSitesB r (dataOf r) sites t ||
      (if withUnfold then
         Inox.Rules.lamI r (dataOf r) (sigsR r) sites t ||
         Inox.Rules.lamCapI r (dataOf r) (sigsR r) bodyCs t
       else
         lamINoUnfold r (dataOf r) (sigsR r) sites t ||
         lamCapINoUnfold r (dataOf r) (sigsR r) bodyCs t)) t

/-- Variant of `rulesITSetCheck` extending coverage with query-level (`LamExtract`) and
function-body (`BodyLam`) lambda rules, gating `lamUnfoldB` (`AppInj`) on `withUnfold`. -/
def rulesITLamCheck (R : InputRead) (r : TermSteps) (L : Link) (withUnfold : Bool) : Bool :=
  Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    r.facts.all (coveredITExtLam R r L withUnfold)

/-- `rulesITLamCheck`, reading the certificate once rather than once for each fact. -/
def rulesITLamCheckOnce (R : InputRead) (r : TermSteps) (L : Link) (withUnfold : Bool) : Bool :=
  Inox.Rules.intendedCheck r && witFlag R r L &&
    (r.skolems.isEmpty || Inox.Justified.cxCheck R r L || Inox.Justified.cxVacCheck r) &&
    (let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
     let sites := Inox.Rules.sitesOfLams0 Γ r
     let bodyCs := Inox.Rules.bodyCapSites0 r
     let nzs := Inox.SetTypings.nestZsOf (setNestQs R Γ L)
     let Rf := L.refinements R
     let Rr := resultRefsOf R r L
     let typed := L.fnT.isEmpty
     let Ra := appRefsOf R r L
     let c := Inox.Rules.coverITX r Rf Rr typed Ra []
     let fo := noFunSigsCheck (dataOf r) (sigsR r)
     let k := Inox.Rules.ruleCtx r
     let ids := eqIdsOf r
     r.facts.all fun t =>
       Inox.SetTypings.setJustCoveredN r nzs
         (fun t =>
           coveredITExtWith c k fo ids r Rf Rr typed Ra t ||
           Inox.Rules.extraRulesSitesBP k r (dataOf r) sites t ||
           (if withUnfold then
              Inox.Rules.lamI r (dataOf r) (sigsR r) sites t ||
              Inox.Rules.lamCapI r (dataOf r) (sigsR r) bodyCs t
            else
              lamINoUnfold r (dataOf r) (sigsR r) sites t ||
              lamCapINoUnfold r (dataOf r) (sigsR r) bodyCs t)) t)

@[csimp] theorem rulesITLamCheck_eq_once : @rulesITLamCheck = @rulesITLamCheckOnce := by
  funext R r L withUnfold
  simp only [rulesITLamCheck, rulesITLamCheckOnce, coveredITExtWith_eq,
    ← Inox.Rules.extraRulesSitesB_eq_P]
  rfl

private theorem list_any_congr₂' {α : Type _} {f g : α → Bool} :
    ∀ {xs ys : List α}, List.Forall₂ (fun a b => f a = g b) xs ys → xs.any f = ys.any g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hab hrel => by
    simp only [List.any_cons, hab, list_any_congr₂' hrel]

theorem lamCapINoUnfold_skel_eq (r : TermSteps) (D : List Data) (S : List Sig)
    {cs1 cs2 : List Inox.Rules.CapSite} (hrel : List.Forall₂ Inox.Rules.CapSkel cs1 cs2)
    (t : Term) :
    lamCapINoUnfold r D S cs1 t = lamCapINoUnfold r D S cs2 t := by
  have hfails : Inox.Rules.lamFailsB r D S (cs1.map (·.site)) t =
      Inox.Rules.lamFailsB r D S (cs2.map (·.site)) t := by
    unfold Inox.Rules.lamFailsB Inox.Rules.lamFailsBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    simp only [List.any_map]
    exact list_any_congr₂' (hrel.imp fun {a b} ⟨hg, hc, heq, _⟩ => by
      simp [Inox.Rules.lamFailsSiteB, hg, hc, heq])
  have hne : Inox.Rules.lamNeIntB r D (cs1.map (·.site)) t =
      Inox.Rules.lamNeIntB r D (cs2.map (·.site)) t := by
    unfold Inox.Rules.lamNeIntB Inox.Rules.lamNeIntBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    congr 1
    simp only [List.any_map]
    exact list_any_congr₂' (hrel.imp fun {a b} ⟨hg1, _, heq1, _⟩ =>
      list_any_congr₂' (hrel.imp fun {c d} ⟨hg2, _, heq2, _⟩ => by
        simp [Inox.Rules.lamNeIntSiteB, hg1, hg2, heq1, heq2]))
  have heqExt : Inox.Rules.lamEqExtCapB r D cs1 t = Inox.Rules.lamEqExtCapB r D cs2 t := by
    unfold Inox.Rules.lamEqExtCapB Inox.Rules.lamEqExtCapBP
    dsimp only
    split <;> try rfl
    split <;> try rfl
    congr 1
    exact list_any_congr₂' (hrel.imp fun {a b} h1 =>
      list_any_congr₂' (hrel.imp fun {c d} h2 => by
        simp only [Inox.Rules.lamEqExtCapSiteB, Inox.Rules.fvsAgreeIn,
          h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2,
          Inox.Rules.capTerm]))
  have heqInt : Inox.Rules.lamEqIntCapB r D cs1 t = Inox.Rules.lamEqIntCapB r D cs2 t := by
    have hany : ∀ u1 u2 u3 u4,
        cs1.any (fun c1 => cs1.any fun c2 =>
          Inox.Rules.lamEqIntCapSiteB (Inox.Rules.pathsI r) D u1 u2 u3 u4 c1 c2) =
        cs2.any (fun c1 => cs2.any fun c2 =>
          Inox.Rules.lamEqIntCapSiteB (Inox.Rules.pathsI r) D u1 u2 u3 u4 c1 c2) := by
      intro u1 u2 u3 u4
      exact list_any_congr₂' (hrel.imp fun {a b} h1 =>
        list_any_congr₂' (hrel.imp fun {c d} h2 => by
          simp only [Inox.Rules.lamEqIntCapSiteB, Inox.Rules.fvsAgreeIn,
            Inox.Rules.eqsFromCapturesIn, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2.1, h2.2.2.1,
            h1.2.2.2, h2.2.2.2, Inox.Rules.capTerm]))
    unfold Inox.Rules.lamEqIntCapB Inox.Rules.lamEqIntCapBP
    dsimp only
    simp only [hany]
  simp only [lamCapINoUnfold, hfails, heqExt, heqInt, hne]

private theorem sameTermOrLamIn_skel_eq (r : TermSteps) (D : List Data)
    {s1 s2 : List Inox.Rules.LamSite}
    (hrel : List.Forall₂ (fun a b : Inox.Rules.LamSite =>
      a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq) s1 s2)
    (K : List (SmtTerm × Bool)) (prem : SmtTerm) (fuel : Nat) (u1 u2 : SmtTerm) :
    Inox.Rules.sameTermOrLamIn r D s1 K prem fuel u1 u2 =
      Inox.Rules.sameTermOrLamIn r D s2 K prem fuel u1 u2 := by
  unfold Inox.Rules.sameTermOrLamIn
  congr 1
  exact list_any_congr₂' (hrel.imp fun {a b} h1 =>
    list_any_congr₂' (hrel.imp fun {c d} h2 => by
      simp only [Inox.Rules.lamEqExtCapSiteB, Inox.Rules.fvsAgreeIn,
        h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2, Inox.Rules.capTerm]))

private theorem sites_skeleton_for₂ {Γ : List (Id × Ty)} {env1 env2 : Env} :
    ∀ {Λ : List (Id × Ty)} {acc1 acc2 : List Binding} {Lc : List Equation},
      List.Forall₂ (fun a b : Inox.Rules.LamSite =>
        a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq)
        ((lamEnvsFrom Γ env1 Λ acc1 Lc).map fun q => ⟨.Boolean true, q.2.1, q.2.2, q.1⟩)
        ((lamEnvsFrom Γ env2 Λ acc2 Lc).map fun q => ⟨.Boolean true, q.2.1, q.2.2, q.1⟩)
  | _, _, _, [] => .nil
  | _, _, _, _ :: _ => .cons ⟨rfl, rfl, rfl⟩ sites_skeleton_for₂

private theorem list_any_congr_mem {α : Type _} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.any_cons, h x List.mem_cons_self,
      list_any_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem sameLambdaSitesCore_skel_eq (r : TermSteps) (D : List Data)
    {s1 s2 : List Inox.Rules.LamSite}
    (hrel : List.Forall₂ (fun a b : Inox.Rules.LamSite =>
      a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq) s1 s2)
    (prem lhs rhs : SmtTerm) :
    Inox.Rules.sameLambdaSitesCore r D s1 prem lhs rhs =
      Inox.Rules.sameLambdaSitesCore r D s2 prem lhs rhs := by
  have hs : ∀ K fuel u1 u2,
      Inox.Rules.sameTermOrLamIn r D s1 K prem fuel u1 u2 =
        Inox.Rules.sameTermOrLamIn r D s2 K prem fuel u1 u2 :=
    fun K fuel u1 u2 => sameTermOrLamIn_skel_eq r D hrel K prem fuel u1 u2
  unfold Inox.Rules.sameLambdaSitesCore
  dsimp only
  congr 2
  rw [hs]
  congr 1
  refine list_any_congr_mem fun st _ => ?_
  cases st <;> dsimp only <;> simp only [hs]

theorem extraRulesSitesB_sitesOfLams_eq (r : TermSteps) (D : List Data)
    (Γ : List (Id × Ty)) (env : Env) (t : Term) :
    Inox.Rules.extraRulesSitesB r D (Inox.Rules.sitesOfLams Γ env r) t =
      Inox.Rules.extraRulesSitesB r D (Inox.Rules.sitesOfLams0 Γ r) t := by
  have hrel :
      List.Forall₂ (fun a b : Inox.Rules.LamSite =>
        a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq)
        (Inox.Rules.sitesOfLams Γ env r) (Inox.Rules.sitesOfLams0 Γ r) :=
    sites_skeleton_for₂
  have hs : Inox.Rules.sameLambdaSitesB r D (Inox.Rules.sitesOfLams Γ env r) t =
      Inox.Rules.sameLambdaSitesB r D (Inox.Rules.sitesOfLams0 Γ r) t := by
    unfold Inox.Rules.sameLambdaSitesB
    dsimp only
    congr 1
    split
    · split <;> first | exact sameLambdaSitesCore_skel_eq r D hrel _ _ _ | rfl
    · split <;> first | exact sameLambdaSitesCore_skel_eq r D hrel _ _ _ | rfl
  unfold Inox.Rules.extraRulesSitesB
  rw [hs]

private theorem capSkel_map_nil :
    ∀ {s1 s2 : List Inox.Rules.LamSite},
      List.Forall₂ (fun a b : Inox.Rules.LamSite =>
        a.guard = b.guard ∧ a.ctx = b.ctx ∧ a.eq = b.eq) s1 s2 →
      List.Forall₂ Inox.Rules.CapSkel
        (s1.map fun q => Inox.Rules.CapSite.mk q [])
        (s2.map fun q => Inox.Rules.CapSite.mk q [])
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h tl => .cons ⟨h.1, h.2.1, h.2.2, rfl⟩ (capSkel_map_nil tl)

theorem lamINoUnfold_sitesOfLams_eq (r : TermSteps) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (t : Term) :
    lamINoUnfold r D S (Inox.Rules.sitesOfLams Γ env r) t =
      lamINoUnfold r D S (Inox.Rules.sitesOfLams0 Γ r) t := by
  have hrel := sites_skeleton_for₂ (Γ := Γ) (env1 := env) (env2 := .Env [] [])
    (Λ := []) (acc1 := []) (acc2 := []) (Lc := lamsOf r)
  exact lamCapINoUnfold_skel_eq r D S (capSkel_map_nil hrel) t

theorem holds_lamCapINoUnfold {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (Inox.Rules.targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {cs : List Inox.Rules.CapSite}
    (hSiteEnv : Inox.Rules.SiteEnvOk D (cs.map (·.site)))
    (hSiteTys : Inox.Rules.SiteTysOk (cs.map (·.site)))
    {t : Term} (h : lamCapINoUnfold r D S cs t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := Inox.Bridge.FunCodes.classes;
     Holds (fun M => Inox.Rules.IntendedL G O P D S Γ env r (cs.map (·.site)) M ∧
       Inox.Rules.SiteVarsOk D (cs.map (·.site)) M ∧ Inox.Rules.CapVarsOk D cs M) assums t) := by
  let := Inox.Bridge.FunCodes.classes
  intro M ⟨hI, hSV, hCap⟩ hsat
  simp only [lamCapINoUnfold, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Inox.Rules.holds_lamFailsB hO hty hS hP hnd hbase hE hEB halls hSiteEnv h hsub
      M ⟨hI, hSV⟩ hsat
  · exact Inox.Rules.holds_lamEqExtCapB hty hnd hbase hE halls hSiteTys h hsub M ⟨hI, hCap⟩ hsat
  · exact Inox.Rules.holds_lamEqIntCapB hty hnd hbase hE halls hSiteTys h hsub M ⟨hI, hCap⟩ hsat
  · exact Inox.Rules.holds_lamNeIntB hty hnd hbase hE halls hSiteTys h hsub M hI hsat

theorem holds_lamINoUnfold {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} (hnd : (Inox.Rules.targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {sites : List Inox.Rules.LamSite}
    (hSiteEnv : Inox.Rules.SiteEnvOk D sites) (hSiteTys : Inox.Rules.SiteTysOk sites)
    {t : Term} (h : lamINoUnfold r D S sites t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := Inox.Bridge.FunCodes.classes;
     Holds (fun M => Inox.Rules.IntendedL G O P D S Γ env r sites M ∧
       Inox.Rules.SiteVarsOk D sites M) assums t) := by
  let := Inox.Bridge.FunCodes.classes
  intro M ⟨hI, hSV⟩ hsat
  have hCap := Inox.Rules.capVarsOk_of_sites hI.2 hSiteEnv hSV
  have hI' : Inox.Rules.IntendedL G O P D S Γ env r
      ((sites.map fun q => Inox.Rules.CapSite.mk q []).map (·.site)) M := by
    simpa [Function.comp_def] using hI
  have hSV' : Inox.Rules.SiteVarsOk D
      ((sites.map fun q => Inox.Rules.CapSite.mk q []).map (·.site)) M := by
    simpa [Function.comp_def] using hSV
  have hEnv' : Inox.Rules.SiteEnvOk D
      ((sites.map fun q => Inox.Rules.CapSite.mk q []).map (·.site)) := by
    simpa [Function.comp_def] using hSiteEnv
  have hTys' : Inox.Rules.SiteTysOk
      ((sites.map fun q => Inox.Rules.CapSite.mk q []).map (·.site)) := by
    simpa [Function.comp_def] using hSiteTys
  exact holds_lamCapINoUnfold hO hty hS hP hnd hbase hE hEB halls hEnv' hTys' h hsub
    M ⟨hI', hSV', hCap⟩ hsat

theorem holds_bodyLamCap_gated {G : Graph} {O : Oracle} {P PW : Program}
    {D : List Data} {S : List Sig} (hO : O.Sound) (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {withUnfold : Bool} (hF : withUnfold = true → Inox.FEquivalent.FRespects G O P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    (hΓVals : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v)
    {r : TermSteps} (hnd : (Inox.Rules.targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {specs : List Inox.Rules.BodyLamSpec} (hall : ∀ sp ∈ specs, sp.okB r D S Γ = true)
    {t : Term}
    (ht : (if withUnfold then Inox.Rules.lamCapI r D S (Inox.Rules.bodyCapSites0With Γ specs) t
           else lamCapINoUnfold r D S (Inox.Rules.bodyCapSites0With Γ specs) t) = true)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) :
    (letI := Inox.Bridge.FunCodes.classes;
     ∀ M, (hI : Inox.Rules.Intended G O P D S Γ env r M) →
       Inox.Rules.LamSites D S ((Inox.Rules.bodyCapSitesM hS hEnv hΓVals hI.1 hI specs).map (·.site)) M →
       Inox.Rules.SiteVarsOk D ((Inox.Rules.bodyCapSitesM hS hEnv hΓVals hI.1 hI specs).map (·.site)) M →
       Satisfies M assums →
       __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true) := by
  let := Inox.Bridge.FunCodes.classes
  cases withUnfold
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht
    intro M hI hLS hSV hsat
    have hsk := Inox.Rules.bodyCapSitesM_skel hS hEnv hΓVals hI.1 hI specs
    have hSE := Inox.Rules.bodyCapSitesM_siteEnvOk hS hEnv hΓVals hI.1 hI specs
    have hST := Inox.Rules.bodyCapSitesM_siteTysOk hS hEnv hΓVals hI.1 hI specs
    have hCap := Inox.Rules.bodyCapSitesM_capVarsOk hS hEnv hΓVals hI.1 hI hall
    rw [← lamCapINoUnfold_skel_eq r D S hsk t] at ht
    exact holds_lamCapINoUnfold hO hty hS hP hnd hbase hE hEB halls hSE hST ht hsub
      M ⟨⟨hI, hLS⟩, hSV, hCap⟩ hsat
  · simp only [↓reduceIte] at ht
    exact Inox.Rules.holds_bodyLamCap hO hTW hty hS hP (hF rfl) hEnv hΓVals hnd hbase hE hEB
      halls hall ht hsub

end LambdaRules

end Inox.Certify
