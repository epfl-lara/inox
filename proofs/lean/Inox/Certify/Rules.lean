/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Theorem
public import Inox.Rules.Typed
public import Inox.Rules.CxVacuous
public import Inox.Rules.LamExtract
public import Inox.Rules.Complete
public import Inox.Rules.CompleteMemo
public import Inox.Rules.CoverOnce
public import Inox.Rules.RulesOnce
public import Inox.Rules.CycleBlock
public import Inox.Rules.StepCalls
public import Inox.Rules.Silent
public import Inox.Rules.EqLawsCheck
public import Inox.Rules.FactRules
public import Inox.ClassCodes
public import Inox.ExtCoherent
public import Inox.Rules.FRespectsGraph
public import Inox.Reached.BodyInstN
public import Inox.Reached.CondAlls
public import Inox.AdtTypings.Sound
public import Inox.Joined
public import Inox.Joined.AppResults
public import Inox.Joined.TotalRules
public import Inox.Joined.PerLinkCheck
public import Inox.Joined.InstVal
public import Inox.Joined.UnintPred
public import Inox.Joined.ConstSelect
public import Inox.TypedTerms.PredCalls
public import Inox.Justified
public import Inox.Certify.Cover
public import Inox.Certify.LamTab
public import Inox.Certify.RealConsts
public import Inox.Certify.Witnesses
public import Inox.Certify.CodeArgs
public import Inox.Certify.CollWits
public import Inox.Rules.LamValues
public import Inox.Rules.FailOk
public import Inox.Rules.RefCall
public import Inox.Rules.RefFacts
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
# The rules theorem on an input

`no_input_solution_rules`: the input has no solution where the intended model of the steps exists
(`Inox.Rules.intendedCheck`), its counterexamples are ones or are vacuous (`cxsOk`), and each fact is covered in the intended model (`coveredITExt`) or follows
from the facts before it (`coverAll`). It composes `Inox.Joined.input_link_model_base` with
`Inox.Rules.no_agreeing_model_of_rulesITK_nf`.

The checks of the captures of lambdas have their soundness lemmas here, but no arm of `certify` uses
them yet.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Logos

set_option linter.unusedSectionVars false

variable [ByResults]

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

/-- What the checks of the facts know of the program besides the steps: whether its datatypes
have no refinements (`ProgPlain`), and the checks of the results of functions that no equation
defines (`Inox.Rules.ChecksOk`). -/
structure TagEnv where
  plain : Bool := false
  frees : Inox.Rules.ResultChecks := []
  /-- clauses about the typings of the terms of a list, true in the intended models -/
  typs : List SmtTerm → List SmtTerm := fun _ => []
  /-- the conditions under which the value of a term may not be one that the program gives a type,
  in several ways -/
  alts : Ty → SmtTerm → List (List SmtTerm) := fun _ _ => []
  /-- the term of whether the call of a function at terms has no value (`CallSpec`) -/
  call : Id → List SmtTerm → Option SmtTerm := fun _ _ => none
  /-- calls that have values where their guards hold -/
  vals : List (SmtTerm × SmtTerm) := []
  /-- equations of calls under their guards -/
  eqs : List SmtTerm := []

/-- What `te` says of the terms holds in the model `M`: the clauses `te.typs` and the equations `te.eqs`
are true, the calls `te.vals` have values, and one of
the conditions `te.alts` of a term is, or the program `P` gives the type to a value of the value of
the term. -/
structure TagEnv.Holds (te : TagEnv) [Inox.Bridge.FunTyping] (G : Graph) (O : Oracle)
    (P : Program) (D : List Data) (S : List Sig) (M : SmtModel) : Prop where
  typs : ∀ ks, ∀ c ∈ te.typs ks, __smtx_model_eval M c = SmtValue.Boolean true
  alts : ∀ T z w, FragTy D T → HasV D w T → NodupV D w → __smtx_model_eval M z = trV D w →
    ∀ A ∈ te.alts T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env, O.has_type P env u T = true
  vals : Inv G O P D S M te.vals
  eqs : ∀ c ∈ te.eqs, __smtx_model_eval M c = SmtValue.Boolean true

/-- The soundness of a check of facts: every fact that it accepts holds in the intended model of
the steps, under the hypotheses that `no_input_solution_rules_at` has of that model. -/
def TagSound (check : TermSteps → TagEnv → Term → Bool) : Prop :=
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
    (_halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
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
    {te : TagEnv}
    (_hpl : te.plain = true → ProgPlain (dataOf r) (linkProgram R r L))
    (_hfr : Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) te.frees)
    (_hcl : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) te.call)
    (_htyp : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {t : Term}, check r te t = true →
      ∀ assums, extend r.base r.fresh ⊆ assums →
        Holds (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) assums t

/-- A check of the facts that the template generator tags `tag` (the case that made the clause and
its role in it), with its soundness in the intended model. -/
structure TagCheck where
  tag : ClauseTag
  check : TermSteps → TagEnv → Term → Bool
  sound : TagSound check

/-- The terms of where the expressions of the query fail (`failO`), negated, by the terms `te.call` of
the failures of its calls: each expression of the query has a value in a solution, so the term of
where it has none is false. -/
def noFailClauses (r : TermSteps) (te : TagEnv) : List SmtTerm :=
  (queryEv r).map fun q =>
    .not (failO (dataOf r) (sigsR r) (fun f ts => (te.call f ts).getD (.Boolean false))
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q)

/-- The terms of where calls have no value (`CallSpec`) are false where they have one. -/
theorem callOk_of_spec [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {call : Id → List SmtTerm → Option SmtTerm}
    (h : CallSpec G O P D S call) :
    CallOk G O P D S fun f ts => (call f ts).getD (.Boolean false) := by
  intro s hs M hw hc ts vs tenv hvs hts hv
  cases ht : call s.name ts with
  | none => simp only [ht, Option.getD_none, __smtx_model_eval]
  | some t =>
    obtain ⟨b, hb, hiff⟩ := h s hs hw hc vs ts hvs hts tenv ht
    cases hiff.mpr hv
    simpa only [ht, Option.getD_some] using hb

/-- The clauses of `noFailClauses` hold where the expressions of the query have values. -/
theorem noFailClauses_hold [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {P : Program} {r : TermSteps} {env : Env}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O P n env q = .Ok v)
    {te : TagEnv} (hcl : CallSpec G O P (dataOf r) (sigsR r) te.call) {M : SmtModel}
    (hw : model_wf M) (hc : ∀ m, CallsOk G O P (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) :
    ∀ u ∈ noFailClauses r te, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  obtain ⟨⟨q', hqq⟩, hval⟩ := hqs q hq
  have hb := failO_q hO hty hS hP (callOk_of_spec hcl) hqq hE htot hw hc hV hval
  simp only [__smtx_model_eval, hb]
  rfl

/-- The clauses that the targets of `Enables` steps hold only where one of their blockers does, as
the intended models read them: the converses of the clauses of these steps. -/
def blockClauses (p : Paths) : List SmtTerm :=
  p.enab.filterMap fun q =>
    let c := Inox.TypedTerms.orAll q.2 (.not q.1)
    if q.2 ≠ [] ∧ __smtx_typeof q.1 = .Bool ∧ __smtx_typeof c = .Bool then some c else none

theorem blockClauses_hold (hty : LogosTyping) [Inox.Bridge.FunTyping] [FunCodes] {G : Graph}
    {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {p : Paths} {M : SmtModel} (hC : Ctx G O P D S Γ env p M) :
    ∀ c ∈ blockClauses p, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next hb =>
  cases hc
  obtain ⟨hne, hq1, hcT⟩ := hb
  refine Inox.TypedTerms.orAll_true hty hC.wf hcT ?_
  obtain ⟨b, hb1⟩ := eval_bool hty hC.wf hq1
  cases b
  · refine .inr ?_
    simp only [__smtx_model_eval, hb1]
    rfl
  · exact .inl (hC.enab q hq hne hb1)

/-- What the intended models make true before the facts: the base, the clauses of the steps, and the
converses of those of the `Enables` steps. -/
def ctxI (r : TermSteps) : List SmtTerm :=
  Inox.Rules.baseCtx r ++ blockClauses (Inox.Rules.pathsI r)

theorem eval_ctxI (hty : LogosTyping) [Inox.Bridge.FunTyping] [FunCodes] {G : Graph}
    {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {M : SmtModel} (hC : Ctx G O P D S Γ env (Inox.Rules.pathsI r) M)
    {assums : List Term} (hsat : Satisfies M assums) (hsub : extend r.base r.fresh ⊆ assums) :
    ∀ u ∈ ctxI r, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Inox.Rules.eval_baseCtx hsat hsub u hu
  · exact blockClauses_hold hty hC u hu

/-- A fact that follows from the clauses of the steps and of the base, and from the expressions of
the query having values (`noFailClauses`): such as the fact of the template of an expression of the
query that its failure literal is false (the tag `(root no-failure)`). -/
def noFailCheck (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  entailedBy [] (Inox.Rules.baseCtx r ++ noFailClauses r te) [] (__eo_to_smt t)

theorem holds_noFailCheck : TagSound noFailCheck := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv _ _ _ _ _ _ _ hqs htot te _ _ hcl _ t ht assums hsub M hM hsat
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Inox.Rules.eval_baseCtx hsat hsub u hu
  · exact noFailClauses_hold hO hty hS_sig hP hEnv htot hqs hcl hsat.1 hM.1.1 hM.1.2.1 u hu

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
  (Inox.Rules.callsI r).flatMap fun q =>
    if __smtx_typeof q.1 = .Bool then
      (funEqs r).filterMap (callNoFail (dataOf r) (sigsR r) q)
    else []

/-- A fact that follows from the clauses of the steps and of the base, and from the calls whose
instances start where they give values not failing (`callNoFailClauses`): such as the fact of the
rule `Unreachable` that the failure literal of the instance of a call that a start reaches is
false. -/
def callNoFailCheck (r : TermSteps) (_ : TagEnv) (t : Term) : Bool :=
  entailedBy [] (ctxI r ++ callNoFailClauses r) [] (__eo_to_smt t)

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
    · rw [fcall_bodyW hbody hn, hbs] at hres
      exact ⟨_, _, feval_wrapRefs_ok _ hres⟩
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
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ _ _ te _ _ _ _ t ht assums hsub M hM
    hsat
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact eval_ctxI hty hC hsat hsub u hu
  · simp only [callNoFailClauses, List.mem_flatMap] at hu
    obtain ⟨q, hq, hu⟩ := hu
    split at hu
    swap
    · simp at hu
    rename_i hc
    obtain ⟨e, he, heu⟩ := List.mem_filterMap.mp hu
    exact eval_callNoFail hO hty hS_sig hP (hEB e he) heu hsat.1 hM.1.1 hc
      (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hC q hq)

/-- A fact that follows from the clauses of the steps and of the base, and from the checks of the
results of the calls of the fact that the query reaches (`Inox.Rules.refFactClauses`): such as
the typing by truth of a call of a Boolean function whose result is a universal quantifier, at a
counterexample of the quantifier. -/
def refFactCheck (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  te.plain && dataCheck (dataOf r) &&
    entailedBy [] (ctxI r ++
      Inox.Rules.refFactClauses r (Inox.Rules.eqChecks r ++ te.frees) (__eo_to_smt t)) []
      (__eo_to_smt t)

theorem holds_refFactCheck : TagSound refFactCheck := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ _ _ te hpl hfr _ _ t ht
    assums hsub M hM hsat
  simp only [refFactCheck, Bool.and_eq_true] at ht
  obtain ⟨⟨hplain, hDc⟩, ht⟩ := ht
  have hcs : Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r)
      (Inox.Rules.eqChecks r ++ te.frees) := by
    intro s ws hsw
    rcases List.mem_append.mp hsw with hsw | hsw
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp hsw
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨(hEB e he).1, _, (hEB e he).2.1⟩
    · exact hfr s ws hsw
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hJ := Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hC
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact eval_ctxI hty hC hsat hsub u hu
  · exact Inox.Rules.eval_refFactClauses hO hTQ hty hS_sig hP (hpl hplain) hDc hcs hEnv hC hJ
      (fun st hst cl hcl => hsat.2 cl (hsub (clause_mem_extend hst hcl))) _ u hu

/-- The instances at the terms `ks` of a universal quantifier `q`, or of the quantifier that `q`
states under premises `(=> g1 (=> … q'))`, under the same premises. -/
def instsOf (ks : List SmtTerm) (q : SmtTerm) : List SmtTerm :=
  (match Inox.Rules.forallParts q with
    | some (s, T, b) => ks.filterMap fun k =>
      if (decide (__smtx_typeof k = T) && decide (T ≠ .None) && noVarB k && plainHead k &&
          noBinder b && decide (__smtx_typeof (substVar s T k b) = .Bool)) = true then
        some (substVar s T k b)
      else none
    | none => []) ++
  (match q with
    | .imp g q' => ((instsOf ks q').filter fun v =>
        decide (__smtx_typeof g = .Bool) && decide (__smtx_typeof q' = .Bool) &&
          decide (__smtx_typeof v = .Bool)).map (.imp g ·)
    | _ => [])

set_option linter.internalConstructors false in
theorem eval_instsOf (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) (ks : List SmtTerm) :
    ∀ q, __smtx_model_eval M q = .Boolean true →
      ∀ u ∈ instsOf ks q, __smtx_model_eval M u = .Boolean true
  | q, hq, u, hu => by
    unfold instsOf at hu
    rcases List.mem_append.mp hu with hu | hu
    · cases hf : Inox.Rules.forallParts q with
      | none => rw [hf] at hu; simp at hu
      | some p =>
        obtain ⟨s, T, b⟩ := p
        rw [hf] at hu
        obtain ⟨k, -, hu⟩ := List.mem_filterMap.mp hu
        split at hu
        swap
        · cases hu
        rename_i hk
        cases hu
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
        obtain ⟨⟨⟨⟨⟨hkT, hTn⟩, hkv⟩, hkp⟩, hb⟩, hty1⟩ := hk
        rw [Inox.Rules.forallParts_eq hf] at hq
        exact Inox.Fresh.forall_inst_term hty hkv hkp hkT hTn hb hty1 hwf hq
    · cases q with
      | imp g q' =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        obtain ⟨hv, hvb⟩ := List.mem_filter.mp hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvb
        obtain ⟨⟨hgB, hq'B⟩, hvB⟩ := hvb
        obtain ⟨bg, hbg⟩ := eval_bool hty hwf hgB
        obtain ⟨bq, hbq⟩ := eval_bool hty hwf hvB
        cases bg
        · simp only [__smtx_model_eval, hbg, hbq, __smtx_model_eval_imp, __smtx_model_eval_not,
            __smtx_model_eval_or, native_not, native_or]
          cases bq <;> rfl
        · have hq' : __smtx_model_eval M q' = .Boolean true := by
            obtain ⟨bq', hbq'⟩ := eval_bool hty hwf hq'B
            cases bq'
            · simp only [__smtx_model_eval, hbg, hbq', __smtx_model_eval_imp, __smtx_model_eval_not,
                __smtx_model_eval_or, native_not, native_or] at hq
              cases hq
            · exact hbq'
          have h := eval_instsOf hty hwf ks q' hq' v hv
          simp only [__smtx_model_eval, hbg, h, __smtx_model_eval_imp, __smtx_model_eval_not,
            __smtx_model_eval_or, native_not, native_or]
          rfl
      | _ => simp at hu

/-- The instances of the quantifiers that the base clauses and the steps state, under their
premises, at the terms of `t` and of the definitions of its symbols that mention no variable. -/
def baseInstClauses (r : TermSteps) (t : SmtTerm) : List SmtTerm :=
  (Inox.Rules.baseCtx r).flatMap
    (instsOf (Inox.Rules.groundsSmt (Inox.Rules.withDefs r 4 [t])))

/-- An instance of a quantifier that the query or a step states (`forall_inst_term`). -/
def forallBodyCheck (r : TermSteps) (_ : TagEnv) (t : Term) : Bool :=
  entailedBy [] (Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt t)) [] (__eo_to_smt t)

theorem holds_forallBodyCheck : TagSound forallBodyCheck := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ _ _ te hpl hfr _ _ t ht
    assums hsub M hM hsat
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  have hbc := Inox.Rules.eval_baseCtx hsat hsub
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hbc u hu
  obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
  exact eval_instsOf hty hsat.1 _ q (hbc q hq) u hu

/-- The terms of `t` and of the definitions of its symbols that mention no variable. -/
def instTerms (r : TermSteps) (t : SmtTerm) : List SmtTerm :=
  Inox.Rules.groundsSmt (Inox.Rules.withDefs r 4 [t])

/-- The instances at the terms `ks` of the bodies of the universal quantifiers that the query
assumes (`Paths.alls`). -/
def allInstClauses (r : TermSteps) (ks : List SmtTerm) : List SmtTerm :=
  (Inox.Rules.pathsI r).alls.flatMap fun a => ks.filterMap fun u =>
    if paramsB [(a.1, a.2.1)] [u] = true ∧ smtNoReal a.2.1 = true then
      some (substSmt (bindParams [(a.1, a.2.1)] [u]) a.2.2)
    else none

/-- Whether each value of the sort of the type `T` that the term `u` may have is that of a value of
Inox: every one is, but for the reals that aren't rational, and those of terms of `ratB` are, given the
constants `cs` that have rational values. -/
def valueB (cs : List SmtTerm) (D : List Data) (T : Ty) (u : SmtTerm) : Bool :=
  smtNoReal (trT D T) || (match T with
    | .RealType => ratB cs u
    | _ => false)

theorem value_of_valueB [Inox.Bridge.FunTyping] {cs : List SmtTerm} {D : List Data} {S : List Sig} (hD : DataOk D)
    {x : Id} {T : Ty} (hB : QBinder D S x T) {u : SmtTerm} (h : valueB cs D T u = true)
    {M : SmtModel} (hcs : ∀ c ∈ cs, RatV (__smtx_model_eval M c)) (hTy : __smtx_typeof_value (__smtx_model_eval M u) = trT D T) {uc : SmtUSortDom}
    (hc : __smtx_value_canonical uc (__smtx_model_eval M u) = true) :
    ∃ v, trV D v = __smtx_model_eval M u ∧ HasV D v T ∧ NodupV D v := by
  rcases Bool.or_eq_true _ _ ▸ h with hR | h
  · exact value_of_typeof hD hB hR hTy hc
  cases T <;> try cases h
  rcases ratB_ok hcs h with hv | ⟨n, hv⟩ | ⟨q, hv⟩ <;> rw [hv] at hTy ⊢
  · simp [__smtx_typeof_value, trT] at hTy
  · simp [__smtx_typeof_value, trT] at hTy
  · exact ⟨.RealV q.num q.den, by simp [trV, ratOf_num_den, native_rat_to_real], hasV_real_of q,
      by simp [NodupV]⟩

/-- The conditions under which one of the terms `us` may not be of the type of its parameter of `ps`,
in several ways: none for the types that every value of their sorts is of, and those of
`te.alts`. -/
def altsOf (te : TagEnv) : List (Id × Ty) → List SmtTerm → List (List SmtTerm)
  | p :: ps, u :: us => (if dataFree p.2 then [[]] else te.alts p.2 u).flatMap fun A =>
      (altsOf te ps us).map (A ++ ·)
  | [], [] => [[]]
  | _, _ => []

/-- One of the conditions of `altsOf` is true, or the values of the terms are those of values that
the program gives the types of the parameters. -/
theorem altsOf_hold [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {te : TagEnv} {M : SmtModel} (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P)
    (hte : te.Holds G O P D S M) {cs : List SmtTerm} (hcs : ∀ c ∈ cs, RatV (__smtx_model_eval M c)) :
    ∀ {ps : List (Id × Ty)} {us : List SmtTerm}, (∀ p ∈ ps, QBinder D S p.1 p.2) →
      (∀ q ∈ ps.zip us, valueB cs D q.1.2 q.2 = true) →
      List.Forall₂ (Typed M) (ptys D ps) (us.map (__smtx_model_eval M)) →
      ∀ A ∈ altsOf te ps us, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
        ∃ vs, List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env, O.has_type P env v p.2 = true) vs ps ∧
          vs.map (trV D) = us.map (__smtx_model_eval M)
  | [], [], _, _, _, _, _ => .inr ⟨[], .nil, rfl⟩
  | [], _ :: _, _, _, _, A, hA => by simp [altsOf] at hA
  | _ :: _, [], _, _, _, A, hA => by simp [altsOf] at hA
  | p :: ps, u :: us, hB, hR, hT, A, hA => by
    obtain ⟨⟨hTy, hcan⟩, hT⟩ := List.forall₂_cons.mp hT
    simp only [altsOf, List.mem_flatMap, List.mem_map] at hA
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := hA
    have hBp := hB p List.mem_cons_self
    obtain ⟨w, hw, hwT, hwn⟩ := value_of_valueB hD hBp (hR (p, u) List.mem_cons_self) hcs hTy hcan
    have hal : (∃ g ∈ A1, __smtx_model_eval M g = SmtValue.Boolean true) ∨
        ∃ v, trV D v = trV D w ∧ HasV D v p.2 ∧ ∀ env, O.has_type P env v p.2 = true := by
      split at hA1
      · next hf =>
        exact .inr ⟨w, rfl, hwT, fun env => hBp.typed_dataFree hO hD hPD hf env w hwT hwn⟩
      · exact hte.alts p.2 u w hBp.ty hwT hwn hw.symm A1 hA1
    rcases hal with ⟨g, hg, hgt⟩ | ⟨v, hv, hv'⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    rcases altsOf_hold hO hD hPD hte hcs (fun p hp => hB p (List.mem_cons_of_mem _ hp))
      (fun p hp => hR p (List.mem_cons_of_mem _ hp)) hT A2 hA2 with ⟨g, hg, hgt⟩ | ⟨vs, hvs, he⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
    · exact .inr ⟨v :: vs, .cons hv' hvs, by simp [he, hv, hw]⟩

/-- The term of the failure of the body `b`, where it can get stuck, by the terms `call` of the
failures of its calls (`failBodyP`, also under assumptions of propositions): none for a body that
can't, or whose failure has no term, or one with binders other than quantifiers. -/
def failsOf (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (b : Expr) : Option SmtTerm :=
  if safeB D S Γ b then none else
    (failBodyP D S call Γ b).filter fun ft => noBinder ft || quantOnly ft

/-- The constants that a quantifier is instantiated at where the terms of the fact have none of the
sort of a parameter: those that the steps define, and those of the facts. -/
def instConsts (r : TermSteps) (_ : Unit) : List SmtTerm :=
  (r.fresh.map fun st => __eo_to_smt st.const) ++
    r.facts.flatMap fun t => (Inox.Bridge.consts (__eo_to_smt t)).map fun (s, T) => .UConst s T

/-- The instances at the terms `ks` of the universal quantifiers that the query assumes under
conditions (`condAlls`), or that the paths don't read (`Paths.alls`), as those under an assumption, or
over several parameters, or over types that the program doesn't give to every value of their sorts,
such as datatypes with refined fields: each under its conditions, one
of which holds where the query doesn't assume the quantifier, and under those of `te.alts`, one of
which holds where the program doesn't give the type to the term, and those of `Inox.Rules.instC`, one
of which holds where the instance has no value, given the calls `te.vals`. -/
def altInstClauses (r : TermSteps) (te : TagEnv) (ks : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let F := dataCheck D
  let cs := ratConsts r
  (((queryEv r).flatMap condAlls).filter fun a => F && a.typed D S Γ &&
      !(a.conds.isEmpty && match a.ps with
      | [p] => dataFree p.2 && smtNoReal (trT D p.2) && (ks.any fun u => paramsB (ptys D [p]) [u]) &&
          (Inox.Rules.pathsI r).alls.any fun q => decide (q.2.2 = tr D S (a.ps ++ Γ) a.body)
      | _ => false)).flatMap fun a =>
      let G := a.guards D S Γ
      let b := tr D S (a.ps ++ Γ) a.body
      (instTuples ks (instConsts r) D a.ps).flatMap fun us =>
        let V := Inox.Rules.instC D S te.vals Γ a.ps a.body us
        if (paramsB (ptys D a.ps) us && (a.ps.zip us).all fun q => valueB cs D q.1.2 q.2) = true ∧
            !V.contains (.Boolean true) then
          (altsOf te a.ps us).filterMap fun A =>
            let c := Inox.TypedTerms.orAll ((V ++ (G ++ A)).filter (!Inox.TypedTerms.refuted ·))
              (substSmt (bindParams (ptys D a.ps) us) b)
            if __smtx_typeof c = .Bool then some c else none
        else []

/-- The instances of `altInstClauses` for the quantifiers whose bodies can get stuck, where the failure
of the body has a term (`failsOf`): each holds or its body fails there, as the quantifier skips these
instances. -/
def failInstClauses (r : TermSteps) (te : TagEnv) (ks : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let F := dataCheck D
  let cs := ratConsts r
  (((queryEv r).flatMap condAlls).filter fun a => F && a.typed D S Γ).flatMap fun a =>
    ((failsOf D S te.call (a.ps ++ Γ) a.body).toList).flatMap fun f =>
      let G := a.guards D S Γ
      let b := tr D S (a.ps ++ Γ) a.body
      (instTuples ks (instConsts r) D a.ps).flatMap fun us =>
        if (paramsB (ptys D a.ps) us && (a.ps.zip us).all (fun q => valueB cs D q.1.2 q.2) &&
            ((noBinder f || (quantOnly f && us.all noVarB)) &&
              (ptys D a.ps).all fun k => Inox.Fresh.avoidK k f)) = true then
          (altsOf te a.ps us).filterMap fun A =>
            let f := substSmt (bindParams (ptys D a.ps) us) f
            let c := Inox.TypedTerms.orAll ((G ++ A ++ [f]).filter (!Inox.TypedTerms.refuted ·))
              (substSmt (bindParams (ptys D a.ps) us) b)
            if __smtx_typeof c = .Bool then some c else none
        else []

/-- The applications in the clauses `C` of a function to the two sides of an equation of `ks` are equal
where the equation holds: what `C` has of the one says it of the other. -/
def congClauses (ks C : List SmtTerm) : List SmtTerm :=
  let as := (C.flatMap appTerms).eraseDups
  ks.flatMap fun
    | .eq a b =>
      if __smtx_typeof a ≠ .RegLan ∧ __smtx_typeof a ≠ .None then as.filterMap fun
        | .Apply f x =>
          if plainHead f && decide (x = a) && as.contains (.Apply f b) then
            some (.imp (.eq a b) (.eq (.Apply f a) (.Apply f b)))
          else none
        | _ => none
      else []
    | _ => []

theorem congClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    (ks C : List SmtTerm) :
    ∀ c ∈ congClauses ks C, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨k, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next a b =>
  split at hc
  swap
  · cases hc
  next ha =>
  obtain ⟨u, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next f x =>
  split at hc
  swap
  · cases hc
  next hf =>
  cases hc
  simp only [Bool.and_eq_true] at hf
  simp only [__smtx_model_eval]
  obtain ⟨e, he⟩ := eval_eq_bool' (__smtx_model_eval M a) (__smtx_model_eval M b)
  cases e with
  | false =>
    obtain ⟨e', he'⟩ := eval_eq_bool' (__smtx_model_eval M (.Apply f a))
      (__smtx_model_eval M (.Apply f b))
    rw [he, he']
    cases e' <;> rfl
  | true =>
    rw [eval_apply_plain M hf.1.1, eval_apply_plain M hf.1.1,
      Inox.TypedTerms.eval_eq_of_def hty hw ha.1 ha.2 he, Inox.Fresh.eval_eq_self,
      Inox.Fresh.eval_eq_self]
    rfl

/-- The comparison `t` with `b` in the place of the side `a`. -/
def cmpAt (a b : SmtTerm) : SmtTerm → Option SmtTerm
  | .lt x y => if smtBEq.beq x a then some (.lt b y) else if smtBEq.beq y a then some (.lt x b) else none
  | .leq x y => if smtBEq.beq x a then some (.leq b y) else if smtBEq.beq y a then some (.leq x b) else none
  | .gt x y => if smtBEq.beq x a then some (.gt b y) else if smtBEq.beq y a then some (.gt x b) else none
  | .geq x y => if smtBEq.beq x a then some (.geq b y) else if smtBEq.beq y a then some (.geq x b) else none
  | _ => none

theorem cmpAt_eval {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M a = __smtx_model_eval M b) {t u : SmtTerm} (hu : cmpAt a b t = some u) :
    __smtx_model_eval M t = __smtx_model_eval M u := by
  unfold cmpAt at hu
  split at hu
  all_goals
    first
    | cases hu
    | split at hu
      · next e =>
        cases hu
        cases (smtBEq_iff _ _).mp e
        simp only [__smtx_model_eval, h]
      split at hu
      · next e =>
        cases hu
        cases (smtBEq_iff _ _).mp e
        simp only [__smtx_model_eval, h]
      · cases hu

/-- The atoms of a clause. -/
def clauseAtoms : SmtTerm → List SmtTerm
  | .or a b | .and a b | .imp a b => clauseAtoms a ++ clauseAtoms b
  | .not a => clauseAtoms a
  | t => [t]

/-- The comparisons in the clauses `C` of an application are those of the term that an equation of `C`
says it equals, where the equation holds. -/
def cmpClauses (C : List SmtTerm) : List SmtTerm :=
  let as := (C.flatMap clauseAtoms).eraseDups
  let cs := as.filter fun
    | .lt .. | .leq .. | .gt .. | .geq .. => true
    | _ => false
  as.flatMap fun
    | .eq a b => match a with
      | .Apply _ _ =>
        if __smtx_typeof a ≠ .RegLan ∧ __smtx_typeof a ≠ .None then
          cs.filterMap fun t => (cmpAt a b t).map fun u => .imp (.eq a b) (.eq t u)
        else []
      | _ => []
    | _ => []

theorem cmpClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (C : List SmtTerm) :
    ∀ c ∈ cmpClauses C, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨k, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next a b =>
  split at hc
  swap
  · cases hc
  split at hc
  swap
  · cases hc
  next ha =>
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [__smtx_model_eval, __smtx_model_eval, __smtx_model_eval]
  obtain ⟨e, he⟩ := eval_eq_bool' (__smtx_model_eval M (.Apply _ _)) (__smtx_model_eval M b)
  cases e with
  | false =>
    obtain ⟨e', he'⟩ := eval_eq_bool' (__smtx_model_eval M t) (__smtx_model_eval M u)
    rw [he, he']
    cases e' <;> rfl
  | true =>
    rw [he, cmpAt_eval (Inox.TypedTerms.eval_eq_of_def hty hw ha.1 ha.2 he) hu,
      Inox.Fresh.eval_eq_self]
    rfl

/-- The equalities between the function values that the calls `J` apply, among the conditions of the
blockers of `r`, each as a clause that says that it implies itself. The typing of one side is then
one of the other where the two are equal (`Inox.Joined.eqPaths`): Inox instantiates the contract
of a function value at the arguments of each function value that it equals. -/
def sameFns (r : TermSteps) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let fs := (J.filterMap fun q => (smtArgs q.2).head?).eraseDups
  ((Inox.Rules.pathsI r).enab.flatMap fun q => q.2.flatMap clauseAtoms).eraseDups.filterMap fun
    | .eq a b => if a ≠ b ∧ fs.contains a ∧ fs.contains b then some (.imp (.eq a b) (.eq a b)) else none
    | _ => none

theorem sameFns_hold {r : TermSteps} {J : List (SmtTerm × SmtTerm)} {M : SmtModel} :
    ∀ c ∈ sameFns r J, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨t, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next a b =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hc
  obtain ⟨-, rfl⟩ := hc
  rw [__smtx_model_eval, __smtx_model_eval]
  obtain ⟨e, he⟩ := eval_eq_bool' (__smtx_model_eval M a) (__smtx_model_eval M b)
  rw [he]
  cases e <;> rfl

/-- The instances of `altInstClauses` hold where the query does. -/
theorem altInstClauses_hold [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (hTQ : O.TypingWF (linkProgram R r L)) (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    {te : TagEnv} {M : SmtModel}
    (hC : Ctx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
      (Inox.Rules.pathsI r) M)
    (hrc : ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c))
    (hte : te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M) (ks : List SmtTerm) :
    ∀ u ∈ altInstClauses r te ks, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
  obtain ⟨hB, hn, hb⟩ := CondAll.typed_of_check hS_sig.data (Bool.and_eq_true_iff.mp ht).1
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨hqt, n, v, hv⟩ := hqs q hq
  have hg := (condAlls_sound hO q hqt hv a ha).guards hO hty hS_sig hP.data
    (call_ty' hO hty hS_sig hP) hEnv hC.wf hC.calls hC.vars
  obtain ⟨us, -, hu⟩ := List.mem_flatMap.mp hu
  dsimp only at hu
  split at hu
  swap
  · cases hu
  rename_i hp
  obtain ⟨hp, hRT⟩ := (Bool.and_eq_true _ _).mp hp.1
  obtain ⟨A, hA, hu⟩ := List.mem_filterMap.mp hu
  split at hu
  swap
  · cases hu
  rename_i hbt
  cases hu
  refine Inox.TypedTerms.orAll_true hty hC.wf hbt
    (Or.imp_left Inox.TypedTerms.holds_not_refuted ?_)
  rcases hg with ⟨g, hg, hgt⟩ | hasm
  · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_left _ hg), hgt⟩
  rcases altsOf_hold hO hS_sig.data hP.data hte hrc hB (List.all_eq_true.mp hRT)
    (params_of_paramsB hty hC.wf hp).2 A hA with ⟨g, hg, hgt⟩ | ⟨vs, hvs, hv⟩
  · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), hgt⟩
  exact (Inox.Rules.eval_allsInstC hO hTQ hty hS_sig hP hEnv hC.wf hC.calls hC.vars hB hn hb halls.1
    hte.vals hasm hp hvs hv).imp_left Inox.Rules.Hit.left

/-- The instances of `failInstClauses` hold where the query does. -/
theorem failInstClauses_hold [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {bs : List Binding}
    (hTQ : O.TypingWF (linkProgram R r L)) (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    {te : TagEnv} {M : SmtModel}
    (hC : Ctx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
      (Inox.Rules.pathsI r) M)
    (hrc : ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c))
    (hte : te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    (hcl : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) te.call) (ks : List SmtTerm) :
    ∀ u ∈ failInstClauses r te ks, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨f, hf, hu⟩ := List.mem_flatMap.mp hu
  have hf := Option.mem_toList.mp hf
  unfold failsOf at hf
  split at hf
  · cases hf
  obtain ⟨hft, -⟩ := Option.filter_eq_some_iff.mp hf
  obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
  have hF := foData_of_check ((Bool.and_eq_true _ _).mp ht).1
  obtain ⟨hB, hn, hb⟩ := CondAll.typed_of_check hS_sig.data ht
  obtain ⟨q, hq, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨hqt, n, v, hv⟩ := hqs q hq
  have hg := (condAlls_sound hO q hqt hv a ha).guards hO hty hS_sig hP.data
    (call_ty' hO hty hS_sig hP) hEnv hC.wf hC.calls hC.vars
  obtain ⟨us, -, hu⟩ := List.mem_flatMap.mp hu
  split at hu
  swap
  · cases hu
  rename_i hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨hp, hRT⟩, hsub, hav⟩ := hp
  obtain ⟨A, hA, hu⟩ := List.mem_filterMap.mp hu
  dsimp only at hu
  split at hu
  swap
  · cases hu
  rename_i hbt
  cases hu
  refine Inox.TypedTerms.orAll_true hty hC.wf hbt
    (Or.imp_left Inox.TypedTerms.holds_not_refuted ?_)
  rcases hg with ⟨g, hg, hgt⟩ | hasm
  · exact .inl ⟨g, List.mem_append_left _ (List.mem_append_left _ hg), hgt⟩
  rcases altsOf_hold hO hS_sig.data hP.data hte hrc hB (List.all_eq_true.mp hRT)
    (params_of_paramsB hty hC.wf hp).2 A hA with ⟨g, hg, hgt⟩ | ⟨vs, hvs, hv⟩
  · exact .inl ⟨g, List.mem_append_left _ (List.mem_append_right _ hg), hgt⟩
  exact (eval_allsInst_or_failsP hO hTQ hty hS_sig hF hP hEnv hC.wf hC.calls hC.vars hB hn hb
    halls.1 hasm hp hvs hv hcl hft hsub (List.all_eq_true.mp hav)).symm.imp_left fun h =>
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩

/-- The equations `E` of the calls in the clauses `C`, and of those in the bodies of these calls, `n`
times over. -/
def eqsOf (E : List SmtTerm) : Nat → List SmtTerm → List SmtTerm
  | 0, _ => []
  | n + 1, C =>
    let ts := C.flatMap appTerms
    let H := E.filter fun
      | .imp _ (.eq x _) => ts.contains x
      | _ => false
    H ++ eqsOf (E.filter fun c => !H.contains c) n H

theorem mem_eqsOf {c : SmtTerm} : ∀ {n : Nat} {E C : List SmtTerm}, c ∈ eqsOf E n C → c ∈ E
  | 0, _, _, h => absurd h List.not_mem_nil
  | _ + 1, _, _, h => (List.mem_append.mp h).elim (fun h => (List.mem_filter.mp h).1)
      fun h => (List.mem_filter.mp (mem_eqsOf h)).1

/-- A term of the facts of the sort of each quantifier that the query assumes and that no term of `ks`
has: an instance doesn't mention the term that it is at where the body of the quantifier doesn't use
its parameter. -/
def otherTerms (r : TermSteps) (ks : List SmtTerm) : List SmtTerm :=
  (Inox.Rules.pathsI r).alls.filterMap fun a =>
    let ofSort (u : SmtTerm) : Bool := paramsB [(a.1, a.2.1)] [u]
    if ks.any ofSort then none
    else r.facts.findSome? fun t => (Inox.Rules.groundsSmt [__eo_to_smt t]).find? ofSort

/-- An instance of a quantifier that the query assumes, at any terms of the sorts of its parameters
(`eval_allInst`, `eval_allsInstC`), where the clauses `te.typs` of its terms conclude that they are of the type that
the quantifier ranges over, or the conditions `te.alts` do, up to the equations of its terms
(`congClauses`) and those of the calls of the instances and of
the query (`eqsOf`), and given that the query has values (`noFailClauses`) and that each value of a
datatype is of one of its constructors (`exhaustClauses`). -/
def allInstCheck (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  let ks0 := instTerms r (__eo_to_smt t)
  let ks := ks0 ++ otherTerms r ks0
  let I := altInstClauses r te ks ++ failInstClauses r te ks
  let C := allInstClauses r ks ++ te.typs ks ++ I ++ noFailClauses r te ++
    eqsOf te.eqs 3 (I ++ r.base.map (__eo_to_smt ·))
  -- also with the fields in place of their selections from constructions, as in the invariant of one
  let C := ctxI r ++ withSel (C ++ (congClauses ks C ++ exhaustClauses (dataOf r) C))
  -- or with the definitions of the steps in place, as that of a lambda that the instance creates
  entailedBy [] C [] (__eo_to_smt t) ||
    (!r.lifts.isEmpty && entailedBy [] (C.map (Inox.Rules.pathsI r).norm) []
      ((Inox.Rules.pathsI r).norm (__eo_to_smt t)))

theorem holds_allInstCheck : TagSound allInstCheck := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ hqs htot te hpl hfr hcl htyp t
    ht assums hsub M hM hsat
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hte := htyp M hM ⟨hsat.1, fun a ha => hsat.2 a (hsub ha)⟩
  dsimp only [allInstCheck] at ht
  rw [Bool.or_eq_true, Bool.and_eq_true] at ht
  refine have key := ?_
    ht.elim (fun ht => entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 key
      (fun _ h => absurd h List.not_mem_nil) ht) fun ht => by
    rw [← Inox.Rules.eval_norm hC hty]
    refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 (fun u hu => ?_)
      (fun _ h => absurd h List.not_mem_nil) ht.2
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (Inox.Rules.eval_norm hC hty v).trans (key v hv)
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact eval_ctxI hty hC hsat hsub u hu
  refine withSel_hold hty hsat.1 (fun u hu => ?_) u hu
  rcases List.mem_append.mp hu with hu | hu
  swap
  · exact (List.mem_append.mp hu).elim (congClauses_hold hty hsat.1 _ _ u)
      (eval_exhaustClauses hty hsat.1 hS_sig.data _ u)
  rcases List.mem_append.mp hu with hu | hu
  swap
  · exact hte.eqs u (mem_eqsOf hu)
  rcases List.mem_append.mp hu with hu | hu
  swap
  · exact noFailClauses_hold hO hty hS_sig hP hEnv htot hqs hcl hsat.1 hM.1.1 hM.1.2.1 u hu
  rcases List.mem_append.mp hu with hu | hu
  swap
  · exact (List.mem_append.mp hu).elim
      (altInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hC
        (ratConsts_ok hty hEnv htot hM hC) hte _ u)
      (failInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hC
        (ratConsts_ok hty hEnv htot hM hC) hte hcl _ u)
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨k, -, hu⟩ := List.mem_filterMap.mp hu
    split at hu
    swap
    · cases hu
    rename_i hp
    cases hu
    obtain ⟨x, T, b, rfl, hT, hB, hb, hsb, hasm⟩ := hC.alls.2 a ha
    exact eval_allInst hO hTQ hty hS_sig hP hEnv hC.wf hC.calls hC.vars hT hB hp.2 hb hsb halls.1
      hasm hp.1
  · exact hte.typs _ u hu

/-- The checks of the facts by the tags of their clauses. -/
def tagCheckList : List TagCheck :=
  [{ tag := some ("root", "no-failure"), check := noFailCheck, sound := holds_noFailCheck },
   { tag := none, check := callNoFailCheck, sound := holds_callNoFailCheck },
   { tag := some ("function-invocation", "typing-by-truth"), check := refFactCheck,
     sound := holds_refFactCheck },
   { tag := some ("forall", "body"), check := forallBodyCheck, sound := holds_forallBodyCheck },
   { tag := some ("function-invocation", "typing-by-truth"), check := allInstCheck,
     sound := holds_allInstCheck }]

/-- The dispatch of a fact by the tag of its clause: the checks of that tag first, then every check,
for facts that the generator doesn't tag or tags in a way that no check knows (so that a change of
the tags of the generator loses no fact). -/
def tagChecks (r : TermSteps) (te : TagEnv) (tag : ClauseTag) (t : Term) : Bool :=
  (tagCheckList.filter (·.tag == tag)).any (·.check r te t) || tagCheckList.any (·.check r te t)

/-- The fact `t` with the definitions of the local symbols of its instance in their place, a term
of which the translation is that of `t` with these (`substitutedE`). -/
def defForms (r : TermSteps) (t : Term) : List Term :=
  ((substitutedE r).filter fun q => q.1 == t && decide (__eo_to_smt q.2.2 = q.2.1)).map (·.2.2)

/-- The facts that a check of the tag of one of their clauses accepts, as they are or with the
definitions of their local symbols in place (`defForms`). -/
def tagI (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  (r.facts.zip r.tags).any fun (u, tag) => u == t &&
    (tagChecks r te tag t || (defForms r t).any (tagChecks r te tag))

theorem holds_tagI : TagSound tagI := by
  intro G O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls hbound hAdt hqs htot
    te hpl hfr hcl htyp t ht
  simp only [tagI, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ht
  obtain ⟨_, _, _, ht⟩ := ht
  have hT : ∀ {tag t}, tagChecks r te tag t = true → ∀ assums, extend r.base r.fresh ⊆ assums →
      Holds (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) assums t := by
    intro tag t ht
    simp only [tagChecks, List.any_eq_true, Bool.or_eq_true, List.mem_filter] at ht
    have : ∃ c ∈ tagCheckList, c.check r te t = true := by
      rcases ht with ⟨c, ⟨hc, _⟩, h⟩ | ⟨c, hc, h⟩ <;> exact ⟨c, hc, h⟩
    obtain ⟨c, _, hc⟩ := this
    exact c.sound hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hbound hAdt hqs htot hpl hfr hcl
      htyp hc
  rcases ht with ht | ⟨u, hu, ht⟩
  · exact hT ht
  intro assums hsub M hM hsat
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨hq, rfl, he⟩ := hq
  have h := hT ht assums hsub M hM hsat
  rw [he] at h
  exact (eval_of_substituted hty hsub hsat (substitutedE_sub hq)).trans h

/-- The checks of the refinements of their results that the bodies of the functions of the query
that no equation defines make (`Inox.Bridge.splitRefs`), for those whose calls the graph of the
link model doesn't answer (`Link.answers`). -/
def freeChecks (R : InputRead) (r : TermSteps) (L : Link) : Inox.Rules.ResultChecks :=
  ((freeSigs r).zip (freeBodies R r L)).filterMap fun (s, b) =>
    if !s.app && !s.fail && !L.answers s.name && !(Inox.Bridge.splitRefs b).1.isEmpty then
      some (s, (Inox.Bridge.splitRefs b).1)
    else none

/-- The typings of the terms of the query (`typedAll`), where the calls of `J` have values under their
guards. -/
def typedWith (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List (List SmtTerm × Inox.TypedTerms.TRef) :=
  typedAll R r L J (codeFailTerms r L (linkVals R r L J) ((lamTab R r L).run.map (·.code)))
    (lamRefs R r L) [] [] (defClauses r J)

/-- Whether a call of `J` is `c`, under a guard that says no more than that none of the conditions `G`
holds. -/
def knownUnder (J : List (SmtTerm × SmtTerm)) (G : List SmtTerm) (c : SmtTerm) : Bool :=
  let N := SmtTerm.Boolean true :: G.map Inox.Rules.negOf
  J.any fun q => decide (q.2 = c) && (Inox.TypedTerms.andParts q.1).all N.contains

/-- `Q`, without the calls that are also there under fewer conditions. -/
def leastCalls (Q : List (List SmtTerm × SmtTerm)) : List (List SmtTerm × SmtTerm) :=
  Q.filter fun (G, c) => !Q.any fun (G', c') =>
    decide (c' = c) && decide (G'.length < G.length) && G'.all G.contains

/-- The calls, other than those of `J`, that the predicates of the typings of the terms go through
(`Inox.TypedTerms.leafCalls`): the applications of function values, and the calls of the functions with
equations. They have values where the terms are typed, as the predicates hold there. -/
def typedCalls (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let Q := ((Inox.TypedTerms.leafCalls R.sorts (Inox.TypedTerms.linkPredCalls R r L)
    (Inox.TypedTerms.dropRefuted (typedWith R r L J))).filter fun (G, c) =>
      (appCallIn R L D S c || (defEqIn es D c).isSome) && !knownUnder J G c).eraseDups
  (leastCalls Q).map fun (G, c) => (Inox.Rules.guardOf G, c)

/-- The calls `J`, whose values the steps give, with those that need no step: those of `totalK`, the
applications of lambdas at the arguments of the calls `C` whose
bodies have values with them (`Inox.Rules.lamValues`), and those that the predicates of the typings go
through (`typedCalls`), `n` times over. -/
def valuesIter (R : InputRead) (r : TermSteps) (L : Link) (qf : List Inox.Rules.LamCode)
    (C : List SmtTerm) : Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, J => J
  | n + 1, J =>
    let J' := J ++ totalK R r L (lamRefs R r L) J
    let B := (Inox.Rules.lamValues (Inox.Rules.pathsI r) (dataOf r) (sigsR r) qf J' C).filter
      (fun q => !J'.contains q) ++ typedCalls R r L J'
    if B.isEmpty then J' else valuesIter R r L qf C n (J' ++ B)

/-- The calls that have values where their guards hold: those that the steps
and the bodies of the lambdas give (`Inox.Rules.callsI`, `Inox.Rules.lamCalls`,
`Inox.Rules.stepCalls`), those that lift lambdas (`liftCalls`), and those that need no step
(`valuesIter`). -/
def valuesOf (R : InputRead) (r : TermSteps) (L : Link) : List (SmtTerm × SmtTerm) :=
  let qf := (lamTab R r L).fail
  let J0 := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) (lamTab R r L).run
    (Inox.Rules.callsI r)
  let C := if qf.isEmpty then [] else
    (let D := dataOf r
    (Inox.Rules.clauseCalls r fun c => qf.any fun q => decide (smtHead c = q.head D)).map
      Prod.snd).eraseDups
  let D := dataOf r
  let S := sigsR r
  valuesIter R r L qf C 4
    ((J0 ++ Inox.Rules.stepCalls r (appCallIn R L D S) J0) ++ liftCalls R r L)

theorem typedWith_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedWith { R with interps := is } r L J = typedWith R r L J := by
  simp only [typedWith, linkVals_interps, lamRefs_interps, lamTab_interps, typedAll_interps]

theorem typedCalls_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedCalls { R with interps := is } r L J = typedCalls R r L J := by
  simp only [typedCalls, typedWith_interps, Inox.TypedTerms.linkPredCalls_interps]
  rfl

theorem valuesIter_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (qf : List Inox.Rules.LamCode) (C : List SmtTerm) :
    ∀ n J, valuesIter { R with interps := is } r L qf C n J = valuesIter R r L qf C n J
  | 0, _ => rfl
  | n + 1, J => by simp only [valuesIter, totalK_interps, lamRefs_interps, typedCalls_interps, valuesIter_interps R is r L qf C n]

theorem valuesOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    valuesOf { R with interps := is } r L = valuesOf R r L := by
  simp only [valuesOf, valuesIter_interps, lamTab_interps, liftCalls_interps]
  rfl

/-- The calls of `valuesIter` have values where their guards hold, where those that `totalK`,
`Inox.Rules.lamValues` and `typedCalls` add to ones that do have some. -/
theorem inv_valuesIter {R : InputRead} {r : TermSteps} {L : Link} {qf : List Inox.Rules.LamCode}
    {C : List SmtTerm} {Good : List (SmtTerm × SmtTerm) → Prop}
    (hK : ∀ J, Good J → Good (J ++ totalK R r L (lamRefs R r L) J))
    (hL : ∀ J, Good J → ∀ p, Good (J ++ (Inox.Rules.lamValues (Inox.Rules.pathsI r) (dataOf r)
      (sigsR r) qf J C).filter p))
    (hT : ∀ J J', Good J → Good J' → Good (J' ++ typedCalls R r L J)) :
    ∀ n J, Good J → Good (valuesIter R r L qf C n J)
  | 0, _, h => h
  | n + 1, J, h => by
    simp only [valuesIter]
    split
    · exact hK J h
    · rw [← List.append_assoc]
      exact inv_valuesIter hK hL hT n _ (hT _ _ (hK J h) (hL _ (hK J h) _))

/-- The calls of `typedCalls` have values where their guards hold and the typings do. -/
theorem inv_typedCalls [FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {J : List (SmtTerm × SmtTerm)}
    (hgs : Inox.TypedTerms.GHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (typedWith R r L J)) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (typedCalls R r L J) := by
  intro q hq hg
  obtain ⟨⟨Gs, c⟩, hm, rfl⟩ := List.mem_map.mp hq
  have hm := (List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_filter.mp hm).1)).1
  exact (Inox.TypedTerms.leafCalls_ok hO hTW codesT_plain.repTyped
    (Inox.TypedTerms.linkPredCalls_ok hO hRsp hTW hty hsrc hP hL hM hw)
    (Inox.TypedTerms.dropRefuted_ok hty hw hgs) _ hm).resolve_left
      fun ⟨g, hgm, hgt⟩ => Inox.Rules.guardOf_sound hg g hgm hgt

/-- What the conclusions of the typings of the query read (`knownBuild`), with the calls that have values
(`valuesOf`), the applications of codes that have none, and the lambdas. -/
def typsC (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.BuildSig :=
  let J := valuesOf R r L
  knownBuild R r L (linkVals R r L J) (typedWith R r L J)

theorem typsC_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typsC { R with interps := is } r L = typsC R r L := by
  simp only [typsC, valuesOf_interps, linkVals_interps, typedWith_interps, knownBuild_interps]

/-- The equations of the calls `J`, which have values, with the bodies of their functions (`defClauses`,
`freeClauses`), also for the names that the steps give to these (`viaClauses`), and the refinements of
the results of these calls (`callFacts`). -/
def callEqsAt (J : List (SmtTerm × SmtTerm)) (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let E := defClauses r J ++
    freeClauses (freeFns R r L) (dataOf r) (sigsR r) (linkVals R r L J) J (J.map Prod.snd).eraseDups
  E ++ (viaClauses (Inox.Rules.baseCtx r) E ++
    (J.flatMap (callFacts (dataOf r) (sigsR r) (callDefs r (freeFns R r L)) false)).eraseDups)

/-- `callEqsAt` of the calls of `valuesOf`. -/
def callEqs (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  callEqsAt (valuesOf R r L) R r L

/-- The clauses of `C` that call a symbol at one of the terms `ks`. -/
def callsAt (C ks : List SmtTerm) : List SmtTerm :=
  C.filter fun c => (appTerms c).any fun
    | .Apply (.UConst _ _) z => ks.contains z
    | _ => false

/-- What the tag checks know of the program of the link: its clauses about the typings of terms are those
that conclude them (`typsX`), and those that the typings of the terms of the query give
(`typedAppsX`). -/
def teOf (R : InputRead) (r : TermSteps) (L : Link) : TagEnv :=
  let J := valuesOf R r L
  let A := typedAppsX R r L J (codeFailTerms r L (linkVals R r L J) ((lamTab R r L).run.map (·.code))) []
    (typedWith R r L J)
  { plain := (L.refinements R).isEmpty, frees := freeChecks R r L,
    typs := fun ks => typsXD R r L (typsC R r L) ks ++ callsAt A ks,
    alts := linkAlts R r L (linkVals R r L J), vals := J, call := codeFailCall R r L,
    eqs := callEqs R r L }

/-- The bodies of the functions without equations whose calls the graph doesn't answer have the
checks that `freeChecks` reads off them. -/
theorem checksOk_freeChecks {G : Graph} {R : InputRead} {r : TermSteps} {L : Link}
    (hsrc : sourceCheck r = true) (hAns : ∀ g, L.answers g = false → G g = none) :
    Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) (freeChecks R r L) := by
  intro s ws h
  obtain ⟨⟨s', b⟩, hp, he⟩ := List.mem_filterMap.mp h
  simp only at he
  split at he
  · next hc =>
    cases he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hA, hFl⟩, hans⟩, -⟩ := hc
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    obtain ⟨⟨⟨⟨hD', hS'⟩, -⟩, -⟩, -⟩ := hsrc'
    have hb := hasBody_free (sigOk_of_check (dataOk_of_check hD') (foData_of_check hD') hS').nodup hp
      (by simp [hA, hFl]) (hAns _ hans)
    refine ⟨List.mem_append_right _ (List.of_mem_zip hp).1, (Inox.Bridge.splitRefs b).2, hb.1, ?_⟩
    rw [Inox.Bridge.wrapRefs_splitRefs]
    exact hb.2
  · cases he

/-- The facts covered by `Inox.Rules.coveredITX`, `Inox.Rules.extraRulesB` (`Dispatched`,
`SameLambda`, `Witness`), N-ary/refined body instantiation (`Inox.Rules.bodyInstNI`), open-junction
completeness (`Inox.Rules.openJunctionB`), equality-aware enables (`Inox.Rules.enablesEqB`),
computable structural equality laws (`Inox.Rules.equalityI`), and path-sensitive ADT/refinement/
assumption/unreachable/root/uninterpreted-call rules (`Inox.Rules.factRulesWithB`, currently with
`invs := []`), and the rules about the lambdas of `T` (`Inox.Rules.lamFactsB`), at the
calls that have values (`TagEnv.vals`). -/
def coveredITExt (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm) (T : Inox.Rules.LamTab) (t : Term) (te : TagEnv := { plain := Rf.isEmpty }) :
    Bool :=
  Inox.Rules.coveredITX r Rf typed X t ||
  Inox.Rules.extraRulesB r X t ||
  (Inox.Rules.bodyInstNI r Rf typed t || Inox.Rules.enablesEqB r t) ||
  Inox.Rules.openJunctionB r t ||
  Inox.Rules.equalityI r (eqIdsOf r) t ||
  Inox.Rules.lamFactsB r (Inox.Rules.pathsI r)
    (Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run te.vals)
    (dataOf r) (sigsR r) T t ||
  Inox.Rules.factRulesWithB r Rf typed [] t ||
  tagI r te t

/-- The terms `ks`, and the applications of constructors among the terms `ts` that hold one of them, up
to `n` deep. -/
def holdersOf (ts : List SmtTerm) : Nat → List SmtTerm → List SmtTerm
  | 0, ks => ks
  | n + 1, ks =>
    let new := ts.filter fun t => !ks.contains t && (Inox.TypedTerms.spineC t).any (·.2.any ks.contains)
    if new.isEmpty then ks else holdersOf ts n (ks ++ new)

/-- The terms at which `witInsts` instantiates the quantifiers: the function values of `ws`, and the
tuples and the constructions of the script that hold these (`holdersOf`). -/
def witHolders (r : TermSteps) (ws : List Inox.TypedTerms.ArgWit) : List SmtTerm :=
  let ks := (ws.map (·.t.z)).eraseDups
  if ks.isEmpty then [] else holdersOf (scriptTerms r) 8 ks

/-- The arguments of the applications in the instances of the bodies of quantifiers that are of the
datatypes of the typing symbols of the link: a quantifier over such a type is guarded by the symbol. -/
def guardedArgs (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let Ts := (sigsR r).flatMap fun s =>
    if L.tys.any (·.1 == s.name) then s.params.map fun p => trT D p.2 else []
  if Ts.isEmpty then [] else
  let ts := (r.facts.zip r.tags).flatMap fun (t, tag) =>
    if tag == some ("forall", "body") then Inox.Rules.groundsSmt [__eo_to_smt t] else []
  (ts.eraseDups.flatMap smtArgs).eraseDups.filter fun u => match __smtx_typeof u with
    | .Datatype n d => Ts.any fun T => decide (T = .Datatype n d)
    | _ => false

/-- The instances of the quantifiers that the query assumes (`altInstClauses`, `failInstClauses`) at the
function values of `witsOf`, and at the data that holds these (`witHolders`): such a function value is
of its type or the certificate names arguments where it isn't, and the first case needs the instance. The clauses `X` say what the applications to
these arguments are, and `cmpClauses` compares them. Also those at `guardedArgs`, whose typings may follow
from others, such as that of a list from those of its tail and of its head. -/
def witInsts (R : InputRead) (r : TermSteps) (L : Link) (X : List SmtTerm) : List SmtTerm :=
  let zs := witHolders r (witsOf R r L)
  let ks := (zs ++ guardedArgs r L).eraseDups
  if ks.isEmpty then [] else
  altInstClauses r (teOf R r L) ks ++ (failInstClauses r (teOf R r L) ks ++
    if zs.isEmpty then [] else cmpClauses X)

/-- The clauses that hold in the intended models of the query, whatever the facts: the typings of its
variables, of its lambdas and of the applications of function values that have values
(`typedAppsX`), also through the equations of the calls that have values, with the arguments where
function values aren't of their types and the elements
and the keys where sets and maps aren't, the equations of the
calls that have values under total functions (`callEqs`), the converses of those of the terms of the typing symbols
(`typsX`), what the failures of the applications of codes are (`codeFailClauses`), also at arguments
that are function values (`codeArgClauses`), the fields of the applications of constructors that the
script says terms equal to (`selClauses`), and what makes the
values of its variables witnesses where the check of its witnesses accepts them (`witFlag`), the
values of the selections from constant maps (`constSelects`), that the targets of the `Enables` steps
hold only where a blocker does (`blockClauses`), the instances of the quantifiers of the query at
the function values that may not be of their types (`witInsts`), that the expressions of the query
have values (`noFailClauses`), and which of the lambdas that the query names are equal (`lamEqX`). Each is also there with the fields in
place of their selections from constructions (`withSel`). -/
def intendedX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let J := valuesOf R r L
  let V := linkVals R r L J
  let B := codeFailTerms r L V ((lamTab R r L).run.map (·.code))
  let ws := witsOf R r L
  let gs := typedAll R r L J B (lamRefs R r L) ws (collsOf R r L) (defClauses r J) (sameFns r J)
  let T := typedAppsX R r L J B ws gs
  let F := codeFailClauses R r L V J (lamTab R r L).run
  withSel <| T ++
    (callEqs R r L ++
      (typsXD R r L (knownBuild R r L V gs)
        ((symCalls r).flatMap smtArgs ++ witHolders r ws ++ guardedArgs r L).eraseDups ++
        (F ++ (selClauses r ++ (witClausesV r (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (witFlag R r L) ++
          constSelects R r L V (r.facts.map __eo_to_smt)))))) ++
    (blockClauses (Inox.Rules.pathsI r) ++ (noFailClauses r (teOf R r L) ++
      (witInsts R r L (T ++ F) ++ (codeArgClauses R r L J gs ws ++ lamEqX R r L))))

theorem callEqs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    callEqs { R with interps := is } r L = callEqs R r L := by
  simp only [callEqs, callEqsAt, valuesOf_interps, linkVals_interps]
  rfl

theorem teOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    teOf { R with interps := is } r L = teOf R r L := by
  unfold teOf
  simp only [refs_interps, typsC_interps, linkAlts_interps, valuesOf_interps,
    linkVals_interps, callEqs_interps,
    lamTab_interps, typedWith_interps, typedAppsX_interps]
  rfl

theorem intendedX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    intendedX { R with interps := is } r L = intendedX R r L := by
  simp only [intendedX, typedAppsX_interps, typedAll_interps, codeArgClauses_interps, valuesOf_interps,
    linkVals_interps, typsXD_interps, knownBuild_interps, witFlag_interps, lamRefs_interps, witsOf_interps, collsOf_interps, lamTab_interps,
    codeFailClauses_interps, witInsts, teOf_interps, constSelects_interps, callEqs_interps, lamEqX_interps]

/-- The quantifiers of the counterexamples are ones that the query assumes (`Paths.alls`): they
hold in the models that agree with a solution (`eval_allForall`), whatever their instances. -/
def cxAllsCheck (r : TermSteps) : Bool :=
  r.skolems.all fun (_, _, q, _) => match __eo_to_smt q with
    | .not (.exists s _ _) => (pathsOf r).alls.any fun a =>
      paramsB [(a.1, a.2.1)] [.Var s a.2.1] && smtNoReal a.2.1 &&
        decide (__eo_to_smt q = .not (.exists s a.2.1 (.not
          (substSmt (bindParams [(a.1, a.2.1)] [.Var s a.2.1]) a.2.2))))
    | _ => false

/-- The clauses that hold in the intended models of `r` where the symbols that the query doesn't
constrain are read as false (`Inox.Rules.silentClauses`). -/
def silentX (r : TermSteps) : List SmtTerm :=
  Inox.Rules.silentClauses (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r

/-- What the failures of the applications of the lambdas of the query are, by the terms of the failures
of their bodies (`Inox.Rules.lamFailClauses`). -/
def lamFailX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let T := lamTab R r L
  Inox.Rules.lamFailClauses r (Inox.Rules.pathsI r)
    (Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run (teOf R r L).vals)
    (dataOf r) (sigsR r) T.fail

/-- Whether the steps of `r` are those of the certificate (`closedCheck`), about symbols that the
query doesn't have (`apart`), the intended model of these steps exists, its
counterexamples are ones (`cxsOk`, `cxAllsCheck`), and each fact is covered in it (`coveredITExt`) or follows from the
clauses that hold in it, where the symbols that the query doesn't constrain are false (`silentX`), with
the failures of the applications of lambdas (`lamFailX`), and the facts before it (`coverAll`). -/
def rulesCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheck r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    (cxsOk R r L || cxAllsCheck r) &&
    coverAll r true (intendedX R r L ++ silentX r ++ lamFailX R r L)
      (coveredITExt r (L.refinements R) L.fnT.isEmpty
        (intendedX R r L) (lamTab R r L) · (teOf R r L))

/-- `coveredITExt`, given what `coveredITX` reads from the certificate (`c`), what the rule
recognizers read of it (`k`), `eqIdsOf r` (`ids`)
and the calls that have values (`TagEnv.vals`), also in the bodies of the lambdas of `T` (`Jl`). The rules
about lambdas come first: the others search longer for such facts. -/
def coveredITExtWith (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (ids : List Id)
    (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term)
    (te : TagEnv := { plain := Rf.isEmpty }) : Bool :=
  Inox.Rules.lamFactsB r k.p Jl k.D k.S T t ||
  c.covers r t ||
  Inox.Rules.extraRulesBP k r t ||
  (Inox.Rules.bodyInstNIP k Rf typed t || Inox.Rules.enablesEqBC k r t) ||
  Inox.Rules.openJunctionB r t ||
  Inox.Rules.equalityIP k ids t ||
  Inox.Rules.factRulesWithB r Rf typed [] t ||
  tagI r te t

theorem coveredITExtWith_eq (r : TermSteps) (Rf : List Refinement)
    (typed : Bool) (X : List SmtTerm) (T : Inox.Rules.LamTab) (t : Term)
    (te : TagEnv := { plain := Rf.isEmpty }) :
    coveredITExtWith (Inox.Rules.coverITX r Rf typed X) (Inox.Rules.ruleCtx r X)
      (eqIdsOf r) r Rf typed T
      (Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run te.vals) t te =
      coveredITExt r Rf typed X T t te := by
  simp only [coveredITExtWith, Inox.Rules.coverITX_covers, coveredITExt,
    ← Inox.Rules.extraRulesB_eq_P, ← Inox.Rules.bodyInstNI_eq_P r X,
    ← Inox.Rules.enablesEqB_eq_P r X, ← Inox.Rules.equalityI_eq_P r X]
  simp only [Inox.Rules.ruleCtx, Bool.or_assoc]
  simp only [Bool.or_left_comm (Inox.Rules.lamFactsB _ _ _ _ _ _ _)]

/-- `coveredITExtWith` without what `CoverIT.coversChain` covers. -/
def coveredITExtFirst (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (ids : List Id)
    (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) : Bool :=
  Inox.Rules.lamFactsB r k.p Jl k.D k.S T t ||
  c.coversFirst r t ||
  Inox.Rules.extraRulesBP k r t ||
  (Inox.Rules.bodyInstNIP k Rf typed t || Inox.Rules.enablesEqBC k r t) ||
  Inox.Rules.openJunctionB r t ||
  Inox.Rules.equalityIP k ids t ||
  Inox.Rules.factRulesWithB r Rf typed [] t ||
  tagI r te t

theorem coveredITExtFirst_or (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (ids : List Id)
    (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) :
    (coveredITExtFirst c k ids r Rf typed T Jl t te || c.coversChain r t) =
      coveredITExtWith c k ids r Rf typed T Jl t te := by
  simp only [coveredITExtFirst, coveredITExtWith, Inox.Rules.CoverIT.covers_eq]
  ac_rfl

/-- `teOf`, given what `valuesOf` reads from the certificate. -/
def teOfWith (J : List (SmtTerm × SmtTerm)) (R : InputRead) (r : TermSteps)
    (L : Link) : TagEnv :=
  let V := linkVals R r L J
  let B := codeFailTerms r L V ((lamTab R r L).run.map (·.code))
  let gs := typedAll R r L J B (lamRefs R r L) [] [] (defClauses r J)
  let c := knownBuild R r L V gs
  let A := typedAppsX R r L J B [] gs
  { plain := (L.refinements R).isEmpty, frees := freeChecks R r L,
    typs := fun ks => typsXD R r L c ks ++ callsAt A ks,
    alts := linkAlts R r L V, vals := J, call := codeFailCall R r L, eqs := callEqsAt J R r L }

/-- `intendedX`, given what `valuesOf` and `teOf` read from the certificate. -/
def intendedXWith (J : List (SmtTerm × SmtTerm)) (te : TagEnv) (R : InputRead)
    (r : TermSteps) (L : Link) : List SmtTerm :=
  let V := linkVals R r L J
  let T := (lamTab R r L).run
  let B := codeFailTerms r L V (T.map (·.code))
  let ws := witsOf R r L
  let zs := witHolders r ws
  let as := guardedArgs r L
  let ks := (zs ++ as).eraseDups
  let gs := typedAll R r L J B (lamRefs R r L) ws (collsOf R r L) (defClauses r J) (sameFns r J)
  let A := typedAppsX R r L J B ws gs
  let F := codeFailClauses R r L V J T
  withSel <| A ++
    (te.eqs ++
      (typsXD R r L (knownBuild R r L V gs) ((symCalls r).flatMap smtArgs ++ zs ++ as).eraseDups ++
        (F ++ (selClauses r ++ (witClausesV r (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (witFlag R r L) ++
          constSelects R r L V (r.facts.map __eo_to_smt)))))) ++
    (blockClauses (Inox.Rules.pathsI r) ++ (noFailClauses r te ++
      ((if ks.isEmpty then [] else altInstClauses r te ks ++ (failInstClauses r te ks ++
          if zs.isEmpty then [] else cmpClauses (A ++ F))) ++
        (codeArgClauses R r L J gs ws ++ lamEqX R r L))))

theorem teOfWith_eq (R : InputRead) (r : TermSteps) (L : Link) :
    teOfWith (valuesOf R r L) R r L = teOf R r L := rfl

theorem intendedXWith_eq (R : InputRead) (r : TermSteps) (L : Link) :
    intendedXWith (valuesOf R r L) (teOf R r L) R r L = intendedX R r L := rfl

/-- What `k` makes of the clauses that hold in the intended models (`intendedX`, `silentX`, `lamFailX`) and of the check
whether a rule covers a fact (`coveredITExt`), which read the certificate once rather than once for each fact,
split into what is asked first (`coveredITExtFirst`) and last (`CoverIT.coversChain`). -/
def withCovered {α : Type} (R : InputRead) (r : TermSteps) (L : Link)
    (k : List SmtTerm → (Term → Bool) → (Term → Bool) → α) : α :=
  let Rf := L.refinements R
  let typed := L.fnT.isEmpty
  let J := valuesOf R r L
  let te := teOfWith J R r L
  let X := intendedXWith J te R r L
  let c := Inox.Rules.coverITX r Rf typed X
  let rc := Inox.Rules.ruleCtx r X
  let ids := eqIdsOf r
  let T := lamTab R r L
  let Jl := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run te.vals
  k (X ++ silentX r ++ Inox.Rules.lamFailClauses r (Inox.Rules.pathsI r) Jl (dataOf r) (sigsR r) T.fail)
    (fun t => coveredITExtFirst c rc ids r Rf typed T Jl t te) (c.coversChain r)

/-- `rulesCheck`, reading the certificate once rather than once for each fact. -/
def rulesCheckOnce (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheck r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    (cxsOk R r L || cxAllsCheck r) && withCovered R r L (coverAllLast r true)

omit [ByResults] in
@[csimp] theorem rulesCheck_eq_once : @rulesCheck = @rulesCheckOnce := by
  funext _ R r L
  simp only [rulesCheck, rulesCheckOnce, withCovered, coverAllLast_eq, coveredITExtFirst_or, teOfWith_eq,
    intendedXWith_eq, coveredITExtWith_eq, lamFailX]

theorem rulesCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    rulesCheck { R with interps := is } r L = rulesCheck R r L := by
  simp only [rulesCheck, intendedX_interps, lamFailX, lamTab_interps, teOf_interps]
  rfl

section
set_option linter.concreteInstances false

theorem with_rulesIT_model_base {O : Oracle} (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link) (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r)
    (hplain : predsCheck (linkQuants R r L) r = true)
    (hsk : ((r.skolems = [] ∨ Inox.Justified.cxCheck R r L = true) ∨
      Inox.Justified.cxVacCheck r = true) ∨ cxAllsCheck r = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    [PerLink O R L]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) {vs : List Value} (hWI : WitFIn O R L vs)
    (hsol : InputSolution O R vs)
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
      AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls →
      (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        model_wf M →
        (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
        Inox.Justified.CxOk r M) →
      (witFlag R r L = true → WitsV G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
        ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w) →
      (L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)) →
    Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys →
    LinkTruth O R r L G →
    Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
      (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G) →
    (∀ g, L.answers g = false → G g = none) →
    (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M →
      (lamTab R r L).Means G O (linkProgram R r L) (dataOf r) (sigsR r) M ∧
        (∀ all, ∀ q ∈ lamCodeFailsOf all R r L,
          q.FailsIn (CodeArgs O R L all) G O (linkProgram R r L) (dataOf r) (sigsR r) M) ∧
        Inox.Rules.LamsEq (lamNames R r L) (refPairs R r L) M) →
    (∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      FnRefsOk (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (lamRefsD R r L) ∧
      Inox.Bridge.Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (liftCalls R r L)) →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      ¬ Satisfies M r.base) :
    False := by
  have ⟨_, bs0, hbs0, _⟩ := hsol
  obtain ⟨G, vs', ⟨hG, hU, hGd, hT, hWv, ⟨L', -, hGL, hTysG, hTr, hTVs, hLams⟩, hSS, hS⟩, hAns⟩ :=
    input_link_model_base_free hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hWI hsol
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
    fun e he => ⟨sigOf e, (hEB e he).1, (hEB e he).prop, Inox.Bridge.refsOf e, Inox.Bridge.bodyOf e, (hEB e he).2.1,
      (hEB e he).2.2.1, (hEB e he).2.2.2.1, (hEB e he).2.2.2.2.1⟩
  have hPQ := predQuants_of_check (L.refinements R) hD hF
    (extra := freeDefs (freeSigs r) (freeBodies R r L)) (fe := .NoFunctionEquality)
    hS' hE' hG (freeSigs_prop r) (by simp only [predsCheck, Bool.and_eq_true] at hplain; exact hplain.1.1)
  obtain ⟨hvs, bs, hbs, hsol'⟩ := hS
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs' bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  have hqP_all : ∀ q ∈ queryOf r.tuples (appIds r) r.query, q ∈ plainQuery r := fun q hq => by
    exact List.mem_filter.mpr ⟨hq, queryQ_of_predsCheck hplain q hq⟩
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
    rcases mem_queryEv hq with ⟨hq, hf⟩ | ⟨q0, hq0, ha, hi⟩
    swap
    · obtain ⟨n, hn⟩ := hqhP q0 hq0
      obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hi
      exact ⟨⟨q', inferQ_sound hD hF _ _ _ _ hq'⟩, n, _, atomsQ_qh hn q ha⟩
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
    rcases hsk with ((hnil | hcxChk) | hvac) | hcxA
    · intro M _ _ _ c k q ψ hm
      rw [hnil] at hm
      cases hm
    · intro M hM hwf _
      exact Inox.Justified.cxOk_of_free hty hcxChk (hSS bs hbs) hwf hM.1
    · intro M _ hwf hb
      exact Inox.Justified.cxOk_of_vac hty hwf hvac hb
    · intro M hM hwf _ c k q ψ hm _
      have halls := allBodies_ok hO hS_sig.data hP.data
        (guardsOk_mono (hGd (Env.Env [] bs)) hgL) hsolP
      have hq := List.all_eq_true.mp hcxA _ hm
      simp only at hq
      split at hq
      · rename_i s _ _ _
        obtain ⟨a, ha, hq⟩ := List.any_eq_true.mp hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨⟨hp, hRT⟩, hq⟩ := hq
        obtain ⟨x, T, b, rfl, hT, hB, hb, hsb, hasm⟩ := halls a ha
        rw [hq]
        exact eval_allForallAs hO hTQ hty hS_sig hP hEnv hwf hM.1.1 hM.1.2.1 hT hB hRT hb hsb
          (envBd_of_bind hbs) hasm hp
      · cases hq
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨M0, hM0⟩ := Smtm.model_wf_nonvacuous
  have hN := wf_varsModel hS_sig.data hM0 hvs
  let M := Model.star (defs (dataOf r) (sigsR r))
    (interpP G O (linkProgram R r L) (dataOf r) (sigsR r)) M0 cd
    (varsModel (dataOf r) M0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) vs')
  have hw := wf_star (defs (dataOf r) (sigsR r))
    (interpP G O (linkProgram R r L) (dataOf r) (sigsR r)) M0 cd hM0 hN rfl
  have hcalls := fun m => callsOk_starP hO hty hS_sig hP cd hM0 hN rfl m
  have hpcalls := fun m => pcallsOk_star_of hO hty hS_sig hP
    (quantsAgree_link hO hTW hS_sig) hPB hPQ cd hM0 hN rfl m
  have hvars := varsOk_starP (G := G) (O := O) (P := linkProgram R r L) hΓ M0 cd hbs []
  exact k hS_sig hP hEnv hbase hE hEB ⟨envBd_of_bind hbs, allBodies_ok hO hS_sig.data hP.data (guardsOk_mono (hGd (Env.Env [] bs)) hgL) hsolP⟩ hcx (hWv bs hbs) hsolP
    (fun x A hx => Inox.Bridge.bind_lookup_val _ _ _ hbs x A hx)
    (fun hfn => Inox.AdtTypings.adtOk_of_forall₂ (hT hfn) hbs) hTysG hTr (hTVs bs hbs)
    hAns
    (fun M hM hw => ⟨lamTab_means hO hRsp hTW hGL hLams hinst hty hS_sig hP hEB hbs hEnv hw hM.1.1
      hM.1.2.1, fun all => lamCodeFailsOf_ok all hO hRsp hTW hGL hLams hty hS_sig hP hEB hbs hEnv hw
        hM.1.1 hM.1.2.1, lamNames_eq hO hTW hLams hty hS_sig hP hbs hEnv hw hM.1.1 hM.1.2.1⟩)
    (fun M hw hM => ⟨lamRefsD_hold hO hRsp hTW hTr.interps (cloSorts_link hlink) hLams hty hS_sig hD' hP hbs hEnv hw hM.1 hM.2.1,
      inv_liftCalls hO hLams hty hS_sig hD' hP hbs hEnv hw hM.1 hM.2.1⟩)
    M ⟨hcalls, hvars, hpcalls⟩
    ⟨hw, base_true_of_plainBase hO hty hsrc (plainBase_of_predsCheck hplain) hG hU hvs hbs hsolQR hw ⟨hcalls, hvars⟩⟩

private theorem with_rulesIT_model {O : Oracle} (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link) (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r)
    (hplain : predsCheck (linkQuants R r L) r = true)
    (hin : Inox.Rules.intendedCheck r = true)
    (hsk : ((r.skolems = [] ∨ Inox.Justified.cxCheck R r L = true) ∨
      Inox.Justified.cxVacCheck r = true) ∨ cxAllsCheck r = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    [PerLink O R L]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) {vs : List Value} (hWI : WitFIn O R L vs)
    (hsol : InputSolution O R vs)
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
      AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls →
      (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        model_wf M →
        (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
        Inox.Justified.CxOk r M) →
      (witFlag R r L = true → WitsV G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
        ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w) →
      (L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)) →
    Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys →
    LinkTruth O R r L G →
    Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
      (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L G) →
    (∀ g, L.answers g = false → G g = none) →
    (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M →
      (lamTab R r L).Means G O (linkProgram R r L) (dataOf r) (sigsR r) M ∧
        (∀ all, ∀ q ∈ lamCodeFailsOf all R r L,
          q.FailsIn (CodeArgs O R L all) G O (linkProgram R r L) (dataOf r) (sigsR r) M) ∧
        Inox.Rules.LamsEq (lamNames R r L) (refPairs R r L) M) →
    (∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      FnRefsOk (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (lamRefsD R r L) ∧
      Inox.Bridge.Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (liftCalls R r L)) →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      ¬ Satisfies M r.base) :
    False := by
  have hnd : (Inox.Rules.targetsOf r.fresh).Nodup := by
    simp only [Inox.Rules.intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact hin.1
  exact with_rulesIT_model_base hO hEC hRsp hty hsrc L hgL hplain hsk hlink htyped hft hfnT
    hinst hit hTW hTQ hWI hsol fun {G} {bs} hS_sig hP hEnv => k (G := G) (bs := bs) hS_sig hP hEnv hnd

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
    (halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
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
    (C : Inox.Rules.RulesCtx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r
      (L.refinements R)) {T : Inox.Rules.LamTab}
    (hT : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M →
      T.Means G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {K : SmtModel → Prop} {X : List SmtTerm}
    (hX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → K M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hFC : Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) (freeChecks R r L))
    (hCl : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) (codeFailCall R r L))
    (hBt : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      (teOf R r L).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {t : Term} (ht : coveredITExt r (L.refinements R) L.fnT.isEmpty
      X T t (teOf R r L) = true) :
    Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty
      X t = true ∨
      ∀ assums, (∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
        a ∈ assums) →
        Holds (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
          assums t := by
  simp only [coveredITExt, Bool.or_eq_true] at ht
  rcases ht with ((((((hcov | hext) | hbi | hee) | hoj) | heq) | hlam) | hfr) | htag
  pick_goal 7
  · exact .inr fun _ hsub M hM => Inox.Rules.holds_lamFactsB C (fun M hM hs => (hBt M hM hs).vals) hT hlam hsub M hM.1
  pick_goal 2
  · exact .inr fun assums hs => Inox.Rules.holds_extraRulesB hO hTQ hty hS_sig hP hEnv hnd hbase hE
      halls hX hext fun a ha => hs a (List.mem_append_left _ ha)
  -- the other rules read the clauses of the steps only
  all_goals refine Or.imp_right (fun h assums hs M hM =>
    h assums (fun a ha => hs a (List.mem_append_left _ ha)) M hM.1) (b := ∀ assums,
      extend r.base r.fresh ⊆ assums → Holds (Inox.Rules.Intended G O (linkProgram R r L) (dataOf r)
        (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
          assums t) ?_
  · exact .inl hcov
  · refine .inr fun assums hsub M hM hsat =>
      Inox.Rules.holds_bodyInstNI hO hTQ hty hS_sig hP (Rf := L.refinements R) (eqs := r.equations)
        (extra := freeDefs (freeSigs r) (freeBodies R r L)) (fe := .NoFunctionEquality) rfl
        hEnv (typed := L.fnT.isEmpty) hbound hAdt rfl rfl rfl hnd hbase hE hEB halls hM hsub hsat hbi
  · refine .inr fun assums hsub M hM hsat =>
      Inox.Rules.holds_enablesEqB hO hTQ hty hS_sig hP hEnv rfl rfl hnd hbase hE hEB halls hee hsub
        M hM hsat
  · refine .inr fun assums hsub => Inox.Rules.holds_openJunctionB hty hoj hsub
  · have hlaws : Inox.Rules.EqLaws G O (linkProgram R r L) (dataOf r) (sigsR r) (eqIdsOf r) :=
      Inox.Rules.eqLaws_of_check hO hS_sig hP hEB (eqLawsCheck_eqIdsOf r)
    refine .inr fun assums hsub =>
      Inox.Rules.holds_equalityI hO hTQ hty hS_sig hP hEnv rfl rfl hnd hbase hE hEB halls hlaws heq hsub
  · refine .inr fun assums hsub =>
      Inox.Rules.holds_factRulesWithB hO hTQ hty hS_sig hP hEnv hin rfl rfl rfl hbase hE hEB
        halls (eqs := r.equations) (extra := freeDefs (freeSigs r) (freeBodies R r L))
        (fe := .NoFunctionEquality) rfl hqs hbound hAdt (invs := [])
        (fun _ _ h => by cases h) hfr hsub
  · have hpl : (teOf R r L).plain = true →
        ProgPlain (dataOf r) (linkProgram R r L) := by
      intro h
      simp only [teOf, List.isEmpty_iff] at h
      simp only [linkProgram, h, programWithR_nil]
      exact progPlain_programWith _ _ _
    exact .inr (holds_tagI hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hbound hAdt hqs htot
      hpl hFC hCl hBt htag)

/-- `no_input_solution_rules`, at a fixed input `R`. -/
theorem no_input_solution_rules_at {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : predsCheck (linkQuants R r L) r = true) (hrules : rulesCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    [PerLink O R L]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r) :
    ∀ vs, WitFIn O R L vs → ¬ InputSolution O R vs := by
  intro vs hWI hsol
  simp only [rulesCheck, cxsOk, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hrules
  obtain ⟨⟨⟨⟨hcheck, hin⟩, hapart⟩, hsk⟩, hall⟩ := hrules
  refine with_rulesIT_model hO hEC hRsp hty hsrc L hgL hplain hin hsk hlink htyped hft hfnT hinst
    hit hTW hTQ hWI hsol fun {G} {bs} hS_sig hP hEnv hnd hbase hE hEB halls hcx hWv hqs
    htot hAdt hTysG hTr hTV hAns hLam hLr => ?_
  have hFC := checksOk_freeChecks (R := R) hsrc hAns
  have hFr := freeOk_freeFns (R := R) hsrc hAns
  have hbound : L.fnT.isEmpty = true → ∀ x A, flatTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w := fun _ x A _ hx => htot x A hx
  have hC : Inox.Rules.RulesCtx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r
      (L.refinements R) :=
    { sound, hO, hTW := ⟨_, hTQ⟩, hty, hS := hS_sig, hP, hEnv
      hAccept := ⟨certificate, checked, hAccept, hassums⟩
      hcheck, htrust, hapart, hin, hDr := rfl, hSr := rfl, hbase, hE, hEB, halls, hcx, hΓr := rfl
      hpw := ⟨_, _, _, rfl⟩, hqs }
  -- the terms have the values that `linkVals` says
  have hVls : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M → ValsHold G O R r L M := fun M hM hw =>
    valsHold hO hty hsrc hP hTr hw hM.1.1 hEnv hM.1.2.1 htot
  -- the typings of the terms hold in the intended models, where calls have values
  have hGs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
      Inox.TypedTerms.GHold (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (typedWith R r L J) :=
    fun M hM hsat J hJ =>
      typedAll_ok hO hRsp hTW hty hsrc (ctorInj_link hlink) hP hTysG hTr hTV hM.1 hsat hit
        (hVls M hM hsat.1) hJ (codeFailTerms_ok hTr hM.1.1 (hVls M hM hsat.1 _ hJ))
        (hLr M hsat.1 hM.1).1.refs (ws := []) (fun _ h => absurd h List.not_mem_nil)
        (es := []) (fun _ h => absurd h List.not_mem_nil)
        (defClauses_hold hO hty hS_sig hP
          (Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls) hJ)
        (F := []) (fun _ h => absurd h List.not_mem_nil)
  -- the calls of `valuesOf` have values in the intended models
  have hVal : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (valuesOf R r L) := by
    intro M hM hsat
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    refine inv_valuesIter (Good := Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M)
      (fun J hJ => inv_totalK hO hRsp hTW hty hsrc (ctorInj_link hlink) hP hEB hFr hTysG hTr hTV
        hM.1 hsat hit (hVls M hM hsat.1) (hLr M hsat.1 hM.1).1.refs hJ)
      (fun J hJ p => inv_append hJ fun q hq => Inox.Rules.inv_lamValues hC hctx hJ
        (hLam M hM hsat.1).1.fails _ q (List.mem_filter.mp hq).1)
      (fun J J' hJ hJ' => inv_append hJ' (inv_typedCalls hO hRsp hTW hty hsrc hP hTr hM.1 hsat.1
        (hGs M hM hsat J hJ))) _ _ ?_
    exact inv_append (Inox.Rules.inv_stepCalls hO hTQ hty hS_sig hP hEnv hctx
      (Inox.Rules.inv_lamCalls hC hctx
        (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hctx)
        (hLam M hM hsat.1).1.runs) (appCall R r L)) (hLr M hsat.1 hM.1).2
  -- the equations of the calls that have values hold in the intended models
  have hEqs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) → ∀ c ∈ callEqs R r L,
        __smtx_model_eval M c = SmtValue.Boolean true := by
    intro M hM hsat c hc
    have hE : ∀ c ∈ defClauses r (valuesOf R r L) ++
        freeClauses (freeFns R r L) (dataOf r) (sigsR r) (linkVals R r L (valuesOf R r L))
          (valuesOf R r L) ((valuesOf R r L).map Prod.snd).eraseDups,
        __smtx_model_eval M c = SmtValue.Boolean true := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact defClauses_hold hO hty hS_sig hP
          (Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls) (hVal M hM hsat) c hc
      · exact freeClauses_hold hO hty (foData_of_source hsrc) hS_sig hP hFr hsat.1 hM.1.1
          (hVls M hM hsat.1 _ (hVal M hM hsat)) (hVal M hM hsat) _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hE c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact viaClauses_hold hty hsat.1 (Inox.Rules.eval_baseCtx hsat fun _ h => h) hE c hc
    · exact callFacts_hold hO hty (foData_of_source hsrc) hS_sig hP hsat.1 hM.1.1
        (defOk_callDefs (foData_of_source hsrc) hS_sig hEB hFr)
        (hVal M hM hsat) false c (List.mem_eraseDups.mp hc)
  -- the clauses and the conditions that conclude the typings of terms hold in the intended models
  have hBt : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      (teOf R r L).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M :=
    fun M hM hsat => ⟨fun ks c hc => (List.mem_append.mp hc).elim
        (typsX_hold hO hRsp hTW hit hty hsrc hP hTysG hTr hM.1 hsat.1 hTV
          (hVls M hM hsat.1 _ (hVal M hM hsat))
          (hGs M hM hsat _ (hVal M hM hsat)) ks c)
        fun hc => typedAppsX_hold hO hRsp hTW hty hsrc hP hTysG hTr hM.1 hsat (hVls M hM hsat.1)
          (hVal M hM hsat) (codeFailTerms_ok hTr hM.1.1 (hVls M hM hsat.1 _ (hVal M hM hsat)))
          (ws := []) (fun _ h => absurd h List.not_mem_nil) (hGs M hM hsat _ (hVal M hM hsat)) c
          (List.mem_filter.mp hc).1,
      fun _ _ _ hFT hwT hwn hz =>
        linkAlts_hold hO hTW hty hsrc hP hTysG hTr hM.1 hsat.1
          (hVls M hM hsat.1 _ (hVal M hM hsat)) hFT hwT hwn hz,
      hVal M hM hsat, hEqs M hM hsat⟩
  -- the typings of the variables of the query and the clauses of its witnesses hold in the intended
  -- models that take the arguments where function values aren't of their types
  have hCl := codeFailCall_spec hO hty hsrc hS_sig hP hTr hTQ hTysG hEB hAns
  have hX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      WitsOk O R r L (witsOf R r L) M → CollsOk O R r L (collsOf R r L) M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ intendedX R r L, __smtx_model_eval M c = SmtValue.Boolean true := by
    intro M hM hK hK' hsat
    refine withSel_hold hty hsat.1 fun c hc => ?_
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    obtain ⟨hLm, hLf, hLq⟩ := hLam M hM hsat.1
    have hJ := hVal M hM hsat
    have hBs := codeFailTerms_ok hTr hM.1.1 (hVls M hM hsat.1 _ hJ)
      (zs := (lamTab R r L).run.map (·.code))
    have hgs := typedAll_ok hO hRsp hTW hty hsrc (ctorInj_link hlink) hP hTysG hTr hTV hM.1 hsat hit
      (hVls M hM hsat.1) hJ hBs (hLr M hsat.1 hM.1).1.refs hK hK'
      (defClauses_hold hO hty hS_sig hP hctx hJ) (sameFns_hold (r := r) (J := valuesOf R r L))
    rcases List.mem_append.mp hc with hc | hc
    swap
    · rcases List.mem_append.mp hc with hc | hc
      · exact blockClauses_hold hty hctx c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact noFailClauses_hold hO hty hS_sig hP hEnv htot hqs hCl hsat.1 hM.1.1 hM.1.2.1 c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · rcases List.mem_append.mp hc with hc | hc
        · exact codeArgClauses_ok hO hRsp hTW hty hsrc hS_sig hP hTysG hTr hsat.1 hM.1
            (hVls M hM hsat.1 _ hJ) hCl (hLf false) hgs hK c hc
        · exact Inox.Rules.lamEqClauses_hold hty hsat.1 hLq c hc
      unfold witInsts at hc
      simp only at hc
      split at hc
      · cases hc
      exact (List.mem_append.mp hc).elim
        (altInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hctx
          (ratConsts_ok hty hEnv htot hM hctx) (hBt M hM hsat) _ c)
        fun hc => (List.mem_append.mp hc).elim
          (failInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hctx
          (ratConsts_ok hty hEnv htot hM hctx) (hBt M hM hsat) hCl _ c)
          (fun hc => by
            split at hc
            · cases hc
            · exact cmpClauses_hold hty hsat.1 _ c hc)
    rcases List.mem_append.mp hc with hc | hc
    · exact typedAppsX_hold hO hRsp hTW hty hsrc hP hTysG hTr hM.1 hsat (hVls M hM hsat.1) hJ hBs hK hgs c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hEqs M hM hsat c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact typsX_hold hO hRsp hTW hit hty hsrc hP hTysG hTr hM.1 hsat.1 hTV
        (hVls M hM hsat.1 _ hJ) hgs _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact codeFailClauses_ok hO hty hsrc hS_sig hP hTr hsat.1 hM.1.1
        (hVls M hM hsat.1 _ hJ) hJ
        hCl hLm.runs (hLf true) c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact selClauses_hold hty hsat.1 c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact witClausesV_sound hEnv hM.1 hWv c hc
    · exact constSelects_hold hty hsat.1 (hM.1.1 2) hTr.consts (hVls M hM hsat.1 _ hJ) _ c hc
  -- the models also read the symbols that the query doesn't constrain as false everywhere
  let K : SmtModel → Prop := fun M => (WitsOk O R r L (witsOf R r L) M ∧
      CollsOk O R r L (collsOf R r L) M) ∧
    Inox.Rules.Silent (Inox.Rules.silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M
  have hfacts : FactsHoldExcept (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧
        K M)
      (Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty
        (intendedX R r L))
      (extend r.base r.fresh) r.facts := by
    have hfacts' := coverAll_sound (cx := true) hty
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
      (fun _ M hM hsat => hcx M hM.1 hsat.1 fun a ha => hsat.2 a (base_subset_extend _ _ ha))
      (fun M hM hsat c hc => (List.mem_append.mp hc).elim
        (fun hc => (List.mem_append.mp hc).elim (hX M hM.1 hM.2.1.1 hM.2.1.2 hsat c)
          (Inox.Rules.silentClauses_hold hty hsat.1 hM.2.2 c))
        (Inox.Rules.holds_lamFailClauses hC hM.1 (hLam M hM.1 hsat.1).1 hsat (hVal M hM.1 hsat) c)) hall
    have := Inox.Justified.factsHoldExcept_weaken
      (cov1 := Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty
        (intendedX R r L))
      (cov2 := (coveredITExt r (L.refinements R) L.fnT.isEmpty
        (intendedX R r L) (lamTab R r L) · (teOf R r L)))
      (base := extend r.base r.fresh) (L := r.facts)
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
      (fun t ht => by
        rcases holds_coveredITExt hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls
          hbound hAdt hqs htot hin hC (fun M hM hw => (hLam M hM hw).1)
          (K := K) (fun M hM hK => hX M hM hK.1.1 hK.1.2) hFC hCl hBt ht with hcov | hhold
        · exact .inl hcov
        · exact .inr fun assums hsub M hM hsat =>
            hhold assums hsub M hM hsat)
      [] r.facts rfl (by rw [List.append_nil]; exact hfacts')
    simpa using this
  -- a model of the query takes these arguments and reads these symbols so
  intro M hA hsat
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  obtain ⟨M1, hA1, hsat1, hQ⟩ :=
    Inox.Rules.exists_silent hA hsat fun p hp => (List.mem_filter.mp hp).2
  obtain ⟨M', hA', hK, hsat', hQ'⟩ := wits_model hO hTW (dataOk_of_check hsrc'.1.1.1.1) hTr.typed
    (ws := witCands R r L (witNames r) (witTerms R r L)) (fun w hw M hM hwf hok => by
      have hr := fun t (ht : t ∈ typedRefs R r L ++ lamRefs R r L) => (List.mem_append.mp ht).elim
        (Inox.TypedTerms.queryRefs_hold (tot := R.total) hO hTW
          (fun h => by simp [Inox.Semantics.partialFns, h]) hTV hM.2.1 (fun _ => rfl) _ _)
        ((hLr M hwf hM).1.refs _)
      obtain ⟨p, hp, ht, he⟩ := witCands_mem w hw
      have hE : ∃ E, Inox.TypedTerms.CtxOk (dataOf r) O R.program (L.sig R).cmap
          (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M [] w.ctx E := by
        rcases he with he | ⟨t, ht, hte, he⟩
        · exact ⟨[], by rw [he]; exact trivial⟩
        · obtain ⟨E, hE, -⟩ := hr t (witTerms_refs ▸ ht)
          exact ⟨E, by rw [he, ← hte]; exact hE⟩
      rcases ht with ⟨ht, hd, hy⟩ | ⟨ht, hd, hte, hT⟩
      swap
      · exact witRef_of_typed hO hTW hok hd (hr p.1 (witTerms_refs ▸ List.mem_map_of_mem hp)) ht hte hT hE
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hp
        exact Inox.TypedTerms.witRef_of_ref hTW hok hd hy (ht ▸ hr t (List.mem_append_left _ htm)) hE
      · exact (hLr M hwf hM).1.wit hTW hok hp ht hd hy hE) hA1 hsat1 hQ
  obtain ⟨M', hA', hK, hK', hsat', hQ'⟩ := colls_model hO hTW (dataOk_of_check hsrc'.1.1.1.1) hTr.typed.inj.1 (es := collCands r L)
    hA' hK hsat' hQ'
  exact Inox.Rules.no_agreeing_model_of_rulesITK_nf sound hO hTQ hty hS_sig hP hEnv
    hAccept hassums hcheck htrust hapart hin rfl rfl hbase hE hEB halls hcx rfl rfl hqs
    (fun _ => rfl) hbound (fun ht => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt ht)) (K := K)
    (fun st hst s T hc M v h => ⟨⟨witsOk_keeps st hst s T hc M v h.1.1, collsOk_keeps st hst s T hc M v h.1.2⟩,
      Inox.Rules.silent_keeps st hst s T hc M v h.2⟩)
    (fun M hM hK => hX M hM hK.1.1 hK.1.2) hfacts M' hA' ⟨⟨hK, hK'⟩, hQ'⟩ hsat'

mutual
theorem compOk_interps (R : InputRead) (is : List Interpretation) :
    ∀ T : Ty, InputRead.compOk { R with interps := is } T = R.compOk T
  | .RefinementType _ T _ => by simp only [InputRead.compOk, compOk_interps R is T]
  | .SigmaType ps U => by
    simp only [InputRead.compOk, compsOk_interps R is ps, compOk_interps R is U]
  | .TupleType Ts => by simp only [InputRead.compOk, compOkAll_interps R is Ts]
  | .FunctionType _ _ | .PiType _ _ => by simp only [InputRead.compOk]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _
  | .ADTType _ _ | .PropType => by simp only [InputRead.compOk]; rfl
theorem compsOk_interps (R : InputRead) (is : List Interpretation) :
    ∀ ps : List Param, InputRead.compsOk { R with interps := is } ps = R.compsOk ps
  | [] => by simp only [InputRead.compsOk]
  | .Param _ T :: ps => by
    simp only [InputRead.compsOk, compOk_interps R is T, compsOk_interps R is ps]
theorem compOkAll_interps (R : InputRead) (is : List Interpretation) :
    ∀ Ts : List Ty, InputRead.compOkAll { R with interps := is } Ts = R.compOkAll Ts
  | [] => by simp only [InputRead.compOkAll]
  | T :: Ts => by
    simp only [InputRead.compOkAll, compOk_interps R is T, compOkAll_interps R is Ts]
end

/-- `InputRead.funTysOk` doesn't read the interpretations of the input. -/
theorem funTysOk_interps (R : InputRead) (is : List Interpretation) :
    InputRead.funTysOk { R with interps := is } = R.funTysOk := by
  simp only [InputRead.funTysOk, compOk_interps]
  rfl

/-- Where the input linked with the query (`linkCheck`) satisfies the rules theorem
in the intended model (`rulesCheck`), the input has no solution whose values are as the link says of
the arguments where function values differ (`WitFIn`), whatever the interpretations of its
uninterpreted functions. -/
theorem no_input_solution_rules {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : predsCheck (linkQuants R r L) r = true) (hrules : rulesCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r)
    (hRes : ByResults.on → ∀ is : List Interpretation, ResultsOk O { R with interps := is }.program)
    (hPL : perLinkOk R L = true) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, WitFIn O { R with interps := is } L vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have : PerLink O { R with interps := is } L := perLink_of_check hO hTW (fun on => hRes on is) (by
    rw [perLinkOk_interps]; exact hPL)
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 := funTysOk_interps R is
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps, invLowFnA_interps]
  have e5 : linkQuants { R with interps := is } r L = linkQuants R r L := by
    unfold linkQuants; rw [refs_interps]
  exact no_input_solution_rules_at sound hO hEC hRsp hty hAccept hassums htrust hsrc L
    (by rw [e5]; exact hplain) (by rw [rulesCheck_interps]; exact hrules) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit hTW (by rw [lp_interps]; exact hTQ) hgL

end

end Inox.Certify
