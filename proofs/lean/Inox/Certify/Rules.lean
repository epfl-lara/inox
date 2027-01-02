/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.NodupTwin
public import Inox.Joined.Chosen
public import Inox.Rules.LamBodyClauses
public import Inox.Uniq
public import Inox.Rules.Theorem
public import Inox.Rules.Typed
public import Inox.Rules.CxVacuous
public import Inox.Rules.LamExtract
public import Inox.Rules.Complete
public import Inox.Rules.CompleteMemo
public import Inox.Rules.CoverOnce
public import Inox.Rules.RulesIndexed
public import Inox.Rules.CycleBlock
public import Inox.Rules.StepCalls
public import Inox.Rules.PredUnfold
public import Inox.Rules.NestedQuants
public import Inox.Rules.Silent
public import Inox.Rules.EqLawsCheck
public import Inox.Rules.FailLevels
public import Inox.Rules.FactRules
public import Inox.ClassCodes
public import Inox.ExtCoherent
public import Inox.Rules.FRespectsGraph
public import Inox.Reached.BodyInstN
public import Inox.Reached.CondAlls
public import Inox.Bridge.StuckTerm
public import Inox.AdtTypings.Sound
public import Inox.Joined
public import Inox.Joined.AppResults
public import Inox.Joined.ArgCalls
public import Inox.Joined.TotalRules
public import Inox.Joined.PerLinkCheck
public import Inox.Joined.InstVal
public import Inox.Joined.InstTypings
public import Inox.Joined.UnintPred
public import Inox.Joined.ConstSelect
public import Inox.TypedTerms.PredCalls
public import Inox.Justified
public import Inox.Certify.Cover
public import Inox.Rules.Coverage.CongruenceCxCheck
public import Inox.Certify.LamShare
public import Inox.Certify.RealConsts
public import Inox.Certify.Witnesses
public import Inox.Certify.CodeArgs
public import Inox.Certify.FailDefaults
public import Inox.Certify.CollWits
public import Inox.Certify.PredX
public import Inox.Rules.ExhaustOnce
public import Inox.Rules.LamValues
public import Inox.Rules.LamDerived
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
open Inox.Rules (RatV ratB ratB_ok)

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

/-- The equations of `funEqs r` whose calls are unfolded: not marked `answered`. -/
def unfoldedEqs (r : TermSteps) : List Equation := (funEqs r).filter fun e => !e.answered

/-- Computably extracts the maximal subset of defining equations in `r` that pass structural
equality-law checking (`Inox.Rules.eqLawsCheck`), among those whose calls are unfolded. -/
def eqIdsOf (r : TermSteps) : List Id :=
  let cands := ((unfoldedEqs r).map fun e => (Inox.Bridge.sigOf e).name).eraseDups
  eqCandIdsGo (cands.length + 1) (dataOf r) (sigsR r) (unfoldedEqs r) cands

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
    Inox.Rules.eqLawsCheck (dataOf r) (sigsR r) (unfoldedEqs r) (eqIdsOf r) = true :=
  eqLawsCheck_eqCandIdsGo _ (dataOf r) (sigsR r) (unfoldedEqs r) _ (Nat.lt_succ_self _)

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
  /-- functions that have values at all values of the same SMT values, where they have one at some -/
  resp : List Id := []
  /-- equations of calls under their guards -/
  eqs : List SmtTerm := []
  /-- the equalities of the lambdas that the terms of clauses create with those of the query, and what
  they need -/
  lams : List SmtTerm → List SmtTerm := fun _ => []
  /-- functions that hold of every value, whose calls the bodies of the quantifiers may assume -/
  syms : List Id := []
  /-- what holds of terms that have the values of ones of their types, whatever these are, as the typings that all
  values of their sorts have -/
  free : List (SmtTerm × Ty) → List SmtTerm := fun _ => []
  /-- the terms that the lambdas that the query names by some terms capture, where quantifiers may be instantiated too -/
  caps : List SmtTerm → List SmtTerm := fun _ => []
  /-- types whose values the model tells from the others of their sorts (`Inox.Rules.ValsAt`) -/
  sorts : List Ty := []
  /-- constants that the steps give values of these types, as `Inox.Rules.valAt` tells them -/
  chosen : List (Id × Ty) := []

/-- What `te` says of the terms holds in the model `M`: the clauses `te.typs` and `te.lams` and the
equations `te.eqs` are true, the calls `te.vals` have values, the functions `te.syms` hold of every value, as do the
clauses `te.free` of the terms in every model that the calls agree with, the symbols of `Inox.Rules.valAt` have
the values of the types `te.sorts`, the constants `te.chosen` have values of their types, and one of
the conditions `te.alts` of a term is, or the program `P` gives the type to a value of the value of
the term. -/
structure TagEnv.Holds (te : TagEnv) [Inox.Bridge.FunTyping] (G : Graph) (O : Oracle)
    (P : Program) (D : List Data) (S : List Sig) (M : SmtModel) : Prop where
  typs : ∀ ks, ∀ c ∈ te.typs ks, __smtx_model_eval M c = SmtValue.Boolean true
  alts : ∀ T z w, FragTy D T → HasV D w T → NodupV D w → __smtx_model_eval M z = trV D w →
    ∀ A ∈ te.alts T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env, O.has_type P env u T = true
  vals : Inv G O P D S M te.vals
  resp : Inox.Rules.RespOk G O P D S te.resp
  eqs : ∀ c ∈ te.eqs, __smtx_model_eval M c = SmtValue.Boolean true
  lams : ∀ C, ∀ c ∈ te.lams C, __smtx_model_eval M c = SmtValue.Boolean true
  syms : ∀ g ∈ te.syms, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true)
  free : ∀ zs {N : SmtModel}, model_wf N → (∀ m, CallsOk G O P D S m N) →
    (∀ z ∈ zs, ∃ w, HasV D w z.2 ∧ __smtx_model_eval N z.1 = trV D w) →
    ∀ c ∈ te.free zs, __smtx_model_eval N c = SmtValue.Boolean true := by intro _ _ _ _ _ _ h; cases h
  sorts : ∀ T ∈ te.sorts, FragTy D T → Inox.Rules.ValsAt O P D T M := by intro _ h; cases h
  chosen : ∀ x T, te.chosen.lookup x = some T →
    ∃ v, __smtx_model_eval M (.UConst (nm x) (trT D T)) = trV D v ∧ HasV D v T := by intro _ _ h; cases h

/-- A call of a predicate of `S` on arguments of the fragment, which holds. -/
def PredHolds (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (env : Env) (g : Expr) : Prop :=
  ∃ s args, g = .FunctionInvocation s.name [] args ∧ findSig S s.name = some s ∧ s.prop = true ∧
    args.length = s.params.length ∧ (∀ p ∈ args.zip (s.params.map Prod.snd), HasTy D S Γ p.1 p.2) ∧
    ∃ n, ftruth G O P n env g = .Ok true

/-- A call that `isPredCall` accepts, and that holds, is of `PredHolds`. -/
theorem predHolds_of {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} (hD : DataOk D) (hF : FoData D) {g : Expr}
    (hg : isPredCall D S Γ g = true) (h : ∃ n, ftruth G O P n env g = .Ok true) :
    PredHolds G O P D S Γ env g := by
  cases g <;> try (simp [isPredCall] at hg; done)
  case FunctionInvocation f tps args =>
  cases tps with
  | cons _ _ => simp [isPredCall] at hg
  | nil =>
    simp only [isPredCall] at hg
    split at hg
    · next s hs =>
      simp only [Bool.and_eq_true] at hg
      obtain ⟨-, rfl⟩ := findSig_spec hs
      obtain ⟨hl, hargs⟩ := inferArgs_sound hD hF S Γ args _ hg.2
      exact ⟨s, args, rfl, hs, hg.1, by simpa using hl, hargs, h⟩
    · cases hg

/-- The soundness of a check of facts: every fact that it accepts holds in the intended model of
the steps, under the hypotheses that `no_input_solution_rules_at` has of that model. -/
def TagSound (check : TermSteps → TagEnv → Term → Bool) : Prop :=
  ∀ {G : Graph} [G.Reads] {O : Oracle} (_hO : O.Sound) (_hty : LogosTyping)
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
    (_hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e)
    (_hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (_halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
    (_hbound : L.fnT.isEmpty = true → ∀ x A, Inox.Bridge.fixedTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (_hAdt : L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (_hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (_hqp : ∀ g ∈ queryPreds r, PredHolds G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) g)
    (_htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    {te : TagEnv} {K : SmtModel → Prop}
    (_hpl : te.plain = true → ProgPlain (dataOf r) (linkProgram R r L))
    (_hfr : Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) te.frees)
    (_hcl : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) te.call)
    (_htyp : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → K M →
      Satisfies M (extend r.base r.fresh) →
      te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {t : Term}, check r te t = true →
      ∀ assums, extend r.base r.fresh ⊆ assums →
        Holds (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M) assums t

/-- A check of the facts that the template generator tags `tag` (the case that made the clause and
its role in it), with its soundness in the intended model. -/
structure TagCheck where
  tag : ClauseTag
  check : TermSteps → TagEnv → Term → Bool
  sound : TagSound check

/-- A call of a predicate that holds makes its term true in the models where the calls of the
functions and of the predicates and the variables agree. -/
theorem predHolds_eval [Inox.Bridge.FunTyping] [FunCodes] {G : Graph} [G.Reads] {O : Oracle}
    (hO : O.Sound) (hty : LogosTyping) {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} (hS : SigOk D S) (hP : ProgTy G O D S P) (hE : EnvTy D Γ env)
    {g : Expr} (h : PredHolds G O P D S Γ env g) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hpc : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    __smtx_model_eval M (tr D S Γ g) = .Boolean true := by
  obtain ⟨s, args, rfl, hs, hp, hl, hargs, n, ht⟩ := h
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ rfl, fevalA] at ht
  cases hvs : feval_listA (asmC G O P) G O P n env args with
  | Ok vs =>
    rw [hvs] at ht
    have hmem := (findSig_spec hs).1
    obtain ⟨hvsT, hvsM⟩ := ev_list hE args (s.params.map Prod.snd) vs (by simpa using hl)
      (fun p hp => ev hO hty hS hP.data (call_ty' hO hty hS hP n) (hargs p hp)) hvs
    simp only [tr, hs, trs_eq]
    rw [eval_spine M _ _ rfl, hvsM M hw (hc n) hV]
    exact hpc n s hmem hp _ vs true hvsT ht
  | Stuck => rw [hvs] at ht; cases ht
  | OutOfFuel => rw [hvs] at ht; cases ht

/-- The terms of where the expressions of the query fail (`failO`), negated, by the terms `te.call` of
the failures of its calls: each expression of the query has a value in a solution, so the term of
where it has none is false; and the terms of the calls of predicates that hold where the query does
(`queryPreds`). -/
def noFailClauses (r : TermSteps) (te : TagEnv) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let call := te.call
  ((queryEv r).map fun q => SmtTerm.not (failO D S (fun f ts => (call f ts).getD (.Boolean false)) Γ q)) ++
    (queryPreds r).map (tr D S Γ)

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

/-- The clauses of `noFailClauses` hold where the expressions of the query have values and the
calls of predicates of `queryPreds` hold. -/
theorem noFailClauses_hold [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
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
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hqp : ∀ g ∈ queryPreds r, PredHolds G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env g)
    (hpc : ∀ m, PCallsOk G O P (dataOf r) (sigsR r) m M) :
    ∀ u ∈ noFailClauses r te, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  swap
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    exact predHolds_eval hO hty hS hP hE (hqp g hg) hw hc hpc hV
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
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv _ _ _ _ _ _ _ hqs hqp htot te _ _ _ hcl _ t ht assums hsub M ⟨hM, hK⟩ hsat
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 ?_
    (fun _ h => absurd h List.not_mem_nil) ht
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact Inox.Rules.eval_baseCtx hsat hsub u hu
  · exact noFailClauses_hold hO hty hS_sig hP hEnv htot hqs hcl hsat.1 hM.1.1 hM.1.2.1 hqp hM.1.2.2 u hu

/-- The terms that `c` says are equal, if their sort is one of values that the equality of SMT tells apart. -/
def eqOf (c : SmtTerm) : Option (SmtTerm × SmtTerm) :=
  (Inox.Rules.asEq c).filter fun q =>
    decide (__smtx_typeof q.2 ≠ .None) && decide (__smtx_typeof q.2 ≠ .RegLan)

theorem eval_eqOf (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {c : SmtTerm}
    {q : SmtTerm × SmtTerm} (hq : eqOf c = some q) (h : __smtx_model_eval M c = SmtValue.Boolean true) :
    __smtx_model_eval M q.1 = __smtx_model_eval M q.2 := by
  obtain ⟨hq, ht⟩ := Option.filter_eq_some_iff.mp hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  rw [Inox.Rules.asEq_eq hq] at h
  refine Inox.Bridge.eval_eq_true_eq h fun r hr => ht.2 ?_
  rw [← (hty.1 M _ hwf ht.1).1, hr]
  rfl

/-- For each of the terms `ns`, one of those that the equalities `X` say equal to it: the constant that a
step of the certificate defines as one of them, or the first. -/
def eqReps (r : TermSteps) (ns X : List SmtTerm) : List (SmtTerm × SmtTerm) :=
  let es := X.filterMap eqOf
  let ds := (extend r.base r.fresh).filterMap fun t => eqOf (__eo_to_smt t)
  ns.filterMap fun x =>
    match ds.find? fun d => decide (d.2 = x) || es.any fun q => decide (q.1 = x) && decide (q.2 = d.2) with
    | some d => some (x, d.1)
    | none => (es.find? fun q => decide (q.1 = x) || decide (q.2 = x)).bind fun q =>
      if q.2 = x then some (x, q.1) else none

theorem eqReps_hold {r : TermSteps} {ns X : List SmtTerm} {M : SmtModel} (hty : LogosTyping)
    (hsat : Satisfies M (extend r.base r.fresh))
    (hX : ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ p ∈ eqReps r ns X, __smtx_model_eval M p.2 = __smtx_model_eval M p.1 := by
  have hq : ∀ q ∈ X.filterMap eqOf, __smtx_model_eval M q.1 = __smtx_model_eval M q.2 := by
    intro q hq
    obtain ⟨c, hc, hq⟩ := List.mem_filterMap.mp hq
    exact eval_eqOf hty hsat.1 hq (hX c hc)
  intro p hp
  obtain ⟨x, -, hp⟩ := List.mem_filterMap.mp hp
  split at hp
  · rename_i d hd
    cases hp
    have hmem := List.mem_of_find?_eq_some hd
    obtain ⟨t, ht, hdt⟩ := List.mem_filterMap.mp hmem
    have h1 := eval_eqOf hty hsat.1 hdt (hsat.2 t ht)
    have hc := List.find?_some hd
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨q, hqm, h2, h3⟩
    · rw [h1, hc]
    · rw [h1, ← h3, ← hq q hqm, h2]
  · obtain ⟨q, hqm, hp⟩ := Option.bind_eq_some_iff.mp hp
    split at hp
    swap
    · cases hp
    rename_i h2
    cases hp
    rw [hq q (List.mem_of_find?_eq_some hqm), h2]

/-- The equalities `X` of the lambdas that the query names `ns`, with what the starts of calls say of the
bodies of their functions (`callNoFailClauses`), where one term is in place of those that are equal
(`eqReps`): these bodies can write several lambdas that are equal, of which the query names one. -/
def lamEqCalls (r : TermSteps) (ns X : List SmtTerm) : List SmtTerm :=
  let ρ := eqReps r ns X
  if ρ.isEmpty then X else X ++ (callNoFailClauses r).filterMap fun c =>
    let c' := replT ρ c
    if c' = c then none else some c'

theorem lamEqCalls_hold {r : TermSteps} {ns X : List SmtTerm} {M : SmtModel} (hty : LogosTyping)
    (hsat : Satisfies M (extend r.base r.fresh))
    (hX : ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hC : ∀ c ∈ callNoFailClauses r, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ lamEqCalls r ns X, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold lamEqCalls at hc
  simp only at hc
  split at hc
  · exact hX c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hX c hc
  obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
  split at hc <;> cases hc
  rw [eval_replT (eqReps_hold hty hsat hX)]
  exact hC u hu

/-- The fact says that what its premise makes known is false. -/
def failFact : SmtTerm → Bool
  | .imp _ (.not _) => true
  | _ => false

/-- A fact that follows from the clauses of the steps and of the base, and from the calls whose
instances start where they give values not failing (`callNoFailClauses`): such as the fact of the
rule `Unreachable` that the failure literal of the instance of a call that a start reaches is
false. The arguments of the call can be constants that the steps define, as the representatives of
quotient values are: the second test puts their definitions in place. -/
def callNoFailCheck (r : TermSteps) (_ : TagEnv) (t : Term) : Bool :=
  entailedBy [] (ctxI r ++ callNoFailClauses r) [] (__eo_to_smt t) ||
    failFact (__eo_to_smt t) && !(callNoFailClauses r).isEmpty &&
      entailedBy [] ((Inox.Rules.pathsI r).normAll (ctxI r ++ callNoFailClauses r)) []
        ((Inox.Rules.pathsI r).norm (__eo_to_smt t))

/-- A clause of `callNoFail` holds where its start means that its call gives a value. -/
theorem eval_callNoFail {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    [Inox.Bridge.FunTyping] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {call : Id → List SmtTerm → SmtTerm} (hcall : CallOk G O P D S call)
    {q : SmtTerm × SmtTerm} {e : Equation} {u : SmtTerm} (hEB : EqBody G O P D S e)
    (h : callNoFail call D S q e = some u) {M : SmtModel} (hwf : model_wf M)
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
    obtain ⟨m, w, hm, -⟩ := hbody.unfold vs hvs n v hres bs hbs
    exact ⟨_, _, feval_wrapRefs_ok _ hm⟩
  have hf := failO_ok hO hty hS hP hcall hbty hE htot hwf' (fun m => hcallsT m (hC m))
    (hVgen bs hbs) hval
  have hev : __smtx_model_eval M (substSmt (bindParams (ptys D (sigOf e).params) (smtArgs q.2))
      (failO D S call (sigOf e).params (Inox.Bridge.bodyOf e))) =
      .Boolean false := by
    rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hus']
    exact hf
  simp only [__smtx_model_eval, hbq, hev]
  rfl

/-- The clauses of `callNoFailClauses` hold in the intended models. -/
theorem callNoFailClauses_hold {G : Graph} [G.Reads] {O : Oracle} [Inox.Bridge.FunTyping] (hO : O.Sound)
    {P PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) {r : TermSteps} {Γ : List (Id × Ty)} {env : Env}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hEnv : EnvTy (dataOf r) Γ env) (hEB : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {M : SmtModel}
    (hM : Inox.Rules.Intended G O P (dataOf r) (sigsR r) Γ env r M)
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M) (hwf : model_wf M) :
    ∀ u ∈ callNoFailClauses r, __smtx_model_eval M u = .Boolean true := by
  intro u hu
  simp only [callNoFailClauses, List.mem_flatMap] at hu
  obtain ⟨q, hq, hu⟩ := hu
  split at hu
  swap
  · simp at hu
  rename_i hc
  obtain ⟨e, he, heu⟩ := List.mem_filterMap.mp hu
  exact eval_callNoFail hO hty hS hP callOk_false (hEB e he) heu hwf hM.1.1 hc
    (Inox.Rules.inv_callsI hO hTW hty hS hP hEnv rfl rfl hEB hM hC q hq)

/-- The clauses of `callNoFailClauses` for the functions whose bodies apply codes of function values: these
applications don't fail either where the call gives a value (`appFail`). -/
def codeNoFailClauses (r : TermSteps) (nf : List (Id × Id)) : List SmtTerm :=
  let ps := failPairsOf (sigsR r) nf
  if ps.isEmpty then [] else
  (Inox.Rules.callsI r).flatMap fun q =>
    if __smtx_typeof q.1 = .Bool then
      (funEqs r).filterMap fun e =>
        let c := callNoFail (appFail (dataOf r) ps) (dataOf r) (sigsR r) q e
        if c = callNoFail (fun _ _ => .Boolean false) (dataOf r) (sigsR r) q e then none else c
    else []

/-- The clauses of `codeNoFailClauses` hold in the intended models. -/
theorem codeNoFailClauses_hold {G : Graph} [G.Reads] {O : Oracle} [Inox.Bridge.FunTyping] (hO : O.Sound)
    {P PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping) {r : TermSteps} {Γ : List (Id × Ty)} {env : Env}
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hEnv : EnvTy (dataOf r) Γ env) (hEB : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {M : SmtModel}
    (hM : Inox.Rules.Intended G O P (dataOf r) (sigsR r) Γ env r M)
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M) (hwf : model_wf M)
    {nf : List (Id × Id)} (hnf : ∀ p ∈ nf, NoAnswer G p.1 p.2) :
    ∀ u ∈ codeNoFailClauses r nf, __smtx_model_eval M u = .Boolean true := by
  intro u hu
  unfold codeNoFailClauses at hu
  simp only at hu
  split at hu
  · cases hu
  obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
  split at hu
  swap
  · cases hu
  rename_i hc
  obtain ⟨e, he, heu⟩ := List.mem_filterMap.mp hu
  split at heu
  · cases heu
  exact eval_callNoFail hO hty hS hP (appFail_ok hS (saysFail_of (failPairsOf_ok hnf))) (hEB e he) heu hwf hM.1.1 hc
    (Inox.Rules.inv_callsI hO hTW hty hS hP hEnv rfl rfl hEB hM hC q hq)

theorem holds_callNoFailCheck : TagSound callNoFailCheck := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ _ _ _ te _ _ _ _ _ t ht assums hsub M ⟨hM, hK⟩
    hsat
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  simp only [callNoFailCheck, Bool.or_eq_true] at ht
  refine have key := ?_
    ht.elim (fun ht => entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 key
      (fun _ h => absurd h List.not_mem_nil) ht) fun ht => by
    rw [Bool.and_eq_true] at ht
    rw [← Inox.Rules.eval_norm hC hty]
    refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 (fun u hu => ?_)
      (fun _ h => absurd h List.not_mem_nil) ht.2
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (Inox.Rules.eval_norm hC hty v).trans (key v hv)
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact eval_ctxI hty hC hsat hsub u hu
  · exact callNoFailClauses_hold hO hTQ hty hS_sig hP hEnv hEB hM hC hsat.1 u hu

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
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ _ _ _ te _ hpl hfr _ _ t ht
    assums hsub M ⟨hM, hK⟩ hsat
  simp only [refFactCheck, Bool.and_eq_true] at ht
  obtain ⟨⟨hplain, hDc⟩, ht⟩ := ht
  have hcs : Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r)
      (Inox.Rules.eqChecks r ++ te.frees) := by
    intro s ws hsw
    rcases List.mem_append.mp hsw with hsw | hsw
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp hsw
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨he, ha⟩ := List.mem_filter.mp he
      exact ⟨(hEB e he).1, _, (hEB e he).hasBodyW (by simpa using ha)⟩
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
  entailedBy [] (Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt t)) [] (__eo_to_smt t) ||
    Inox.Rules.Coverage.unitFact (Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt t)) (__eo_to_smt t)

theorem holds_forallBodyCheck : TagSound forallBodyCheck := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ _ _ _ te _ hpl hfr _ _ t ht
    assums hsub M ⟨hM, hK⟩ hsat
  have hall : ∀ u ∈ Inox.Rules.baseCtx r ++ baseInstClauses r (__eo_to_smt t),
      __smtx_model_eval M u = .Boolean true := by
    have hbc := Inox.Rules.eval_baseCtx hsat hsub
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hbc u hu
    obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
    exact eval_instsOf hty hsat.1 _ q (hbc q hq) u hu
  unfold forallBodyCheck at ht
  rcases Bool.or_eq_true_iff.mp ht with ht | ht
  · exact entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 hall
      (fun _ h => absurd h List.not_mem_nil) ht
  · exact Inox.Rules.Coverage.unitFact_sound hty hsat.1 hall ht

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

/-- A type of the scalars whose values hold no other values. -/
def scalarTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

mutual
/-- A type of tuples of scalars and of such tuples, at any depth: its values hold no collections,
and the reals among their components may be irrational in Logos. -/
def scalarTup : Ty → Bool
  | .TupleType Ts => scalarTups Ts
  | _ => false
/-- `scalarTy` or `scalarTup` of each type. -/
def scalarTups : List Ty → Bool
  | [] => true
  | T :: Ts => (scalarTy T || scalarTup T) && scalarTups Ts
end

theorem nodupV_scalar [Inox.Bridge.FunTyping] {D : List Data} {v : Value} {T : Ty} (h : scalarTy T = true)
    (hv : HasV D v T) : NodupV D v := by
  cases T <;> simp only [scalarTy, Bool.false_eq_true] at h <;> cases v <;>
    simp_all [HasV, NodupV]

mutual
/-- The values of the types of `scalarTup` have no repeated elements, as they have none. -/
theorem nodupV_scalarTup [Inox.Bridge.FunTyping] {D : List Data} : ∀ {v : Value} {T : Ty}, scalarTup T = true →
    HasV D v T → NodupV D v
  | .TupleV vs, T, h, hv => by
    cases T with
    | TupleType Ts =>
      simp only [scalarTup] at h
      simp only [HasV] at hv
      simpa only [NodupV] using nodupVs_scalarTups h hv.2
    | _ => simp_all [scalarTup]
  | .IntV _, _, h, hv | .BoolV _, _, h, hv | .RealV _ _, _, h, hv | .BVV _ _ _, _, h, hv
  | .StringV _, _, h, hv | .CharV _, _, h, hv | .UnitV, _, h, hv | .FPV _ _ _, _, h, hv
  | .RoundingModeV _, _, h, hv | .GenericV _ _, _, h, hv | .ClosureV _ _ _, _, h, hv
  | .PropV _ _, _, h, hv => by simp [NodupV]
  | .ADTV _ _ _, T, h, hv | .SetV _ _, T, h, hv | .BagV _ _, T, h, hv | .MapV _ _ _ _, T, h, hv => by
    cases T <;> simp_all [scalarTup, HasV]
/-- `nodupV_scalarTup` of each component. -/
theorem nodupVs_scalarTups [Inox.Bridge.FunTyping] {D : List Data} : ∀ {vs : List Value} {Ts : List Ty}, scalarTups Ts = true →
    HasVs D vs Ts → NodupVs D vs
  | [], _, _, _ => by simp [NodupVs]
  | _ :: _, [], _, hv => by simp [HasVs] at hv
  | v :: vs, T :: Ts, h, hv => by
    simp only [scalarTups, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [HasVs] at hv
    simp only [NodupVs]
    exact ⟨h.1.elim (fun h1 => nodupV_scalar h1 hv.1) (fun h1 => nodupV_scalarTup h1 hv.1),
      nodupVs_scalarTups h.2 hv.2⟩
end

/-- The constants of the variables of `Γ` are the translations of values of their types. -/
def ValsOk [Inox.Bridge.FunTyping] (D : List Data) (Γ : List (Id × Ty)) (M : SmtModel) : Prop :=
  ∀ x T, Γ.lookup x = some T →
    ∃ v, __smtx_model_eval M (.UConst (nm x) (trT D T)) = trV D v ∧ HasV D v T

theorem valsOk_of [Inox.Bridge.FunTyping] {D : List Data} {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hEnv : EnvTy D Γ env) (htot : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hV : VarsOk D Γ env M) : ValsOk D Γ M := fun x T hl => by
  obtain ⟨w, hw⟩ := htot x T hl
  exact ⟨w, hV x T hl w hw, hEnv x T hl w hw⟩

/-- The constants of the variables of `Γ` and of those of `Δ` are the translations of values of their types. -/
theorem ValsOk.append [Inox.Bridge.FunTyping] {D : List Data} {Γ Δ : List (Id × Ty)} {M : SmtModel}
    (hΓ : ValsOk D Γ M) (hΔ : ValsOk D Δ M) : ValsOk D (Γ ++ Δ) M := fun x T hl => by
  rw [List.lookup_append] at hl
  cases h : Γ.lookup x with
  | some U => rw [h] at hl; cases hl; exact hΓ x _ h
  | none => rw [h] at hl; exact hΔ x T hl

/-- The term `u` is the constant of a variable of `Γ` of the type `T`, of any type: its value is
the translation of one of `T` (`ValsOk`), whatever reals it holds. -/
def varTupB (D : List Data) (Γ : List (Id × Ty)) (T : Ty) (u : SmtTerm) : Bool :=
  Γ.any fun (x, _) => decide (u = .UConst (nm x) (trT D T)) && match Γ.lookup x with
    | some T' => Inox.Lowered.tyEq 100 T' T
    | none => false

/-- Whether each value of the sort of the type `T` that the term `u` may have is that of a value of
Inox: every one is, but for the reals that aren't rational, and those of terms of `ratB` are, given the
constants `cs` that have rational values, as are those of the constants of variables of `Γ`, of
any type (`varTupB`). -/
def valueB (cs : List SmtTerm) (Γ : List (Id × Ty)) (D : List Data) (T : Ty) (u : SmtTerm) : Bool :=
  smtNoReal (trT D T) || (match T with
    | .RealType => ratB cs u
    | _ => false) || varTupB D Γ T u

theorem value_of_valueB [Inox.Bridge.FunTyping] {cs : List SmtTerm} {Γ : List (Id × Ty)} {D : List Data} {S : List Sig} (hD : DataOk D)
    {x : Id} {T : Ty} (hB : QBinder D S x T) {u : SmtTerm} (h : valueB cs Γ D T u = true)
    {M : SmtModel} (hcs : ∀ c ∈ cs, RatV (__smtx_model_eval M c)) (hvo : ValsOk D Γ M)
    (hTy : __smtx_typeof_value (__smtx_model_eval M u) = trT D T) {uc : SmtUSortDom}
    (hc : __smtx_value_canonical uc (__smtx_model_eval M u) = true) :
    ∃ v, trV D v = __smtx_model_eval M u ∧ HasV D v T ∧ NodupV D v := by
  unfold valueB at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  swap
  · -- the constant of a variable of tuples
    unfold varTupB at h
    obtain ⟨⟨y, _⟩, -, hy⟩ := List.any_eq_true.mp h
    obtain ⟨hu, hl⟩ := Bool.and_eq_true_iff.mp hy
    have hu := of_decide_eq_true hu
    cases hlk : Γ.lookup y with
    | none => rw [hlk] at hl; cases hl
    | some T' =>
      rw [hlk] at hl
      cases Inox.Lowered.tyEq_eq _ _ _ hl
      obtain ⟨v, hv, hvT⟩ := hvo y _ hlk
      obtain ⟨w, hw, hwT, hwn⟩ := Inox.Bridge.nodupTwin hD hvT
      exact ⟨w, by rw [hu, hv, hw], hwT, hwn⟩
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
    (hte : te.Holds G O P D S M) {cs : List SmtTerm} (hcs : ∀ c ∈ cs, RatV (__smtx_model_eval M c))
    {Γ : List (Id × Ty)} (hvo : ValsOk D Γ M) :
    ∀ {ps : List (Id × Ty)} {us : List SmtTerm}, (∀ p ∈ ps, QBinder D S p.1 p.2) →
      (∀ q ∈ ps.zip us, valueB cs Γ D q.1.2 q.2 = true) →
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
    obtain ⟨w, hw, hwT, hwn⟩ := value_of_valueB hD hBp (hR (p, u) List.mem_cons_self) hcs hvo hTy hcan
    have hal : (∃ g ∈ A1, __smtx_model_eval M g = SmtValue.Boolean true) ∨
        ∃ v, trV D v = trV D w ∧ HasV D v p.2 ∧ ∀ env, O.has_type P env v p.2 = true := by
      split at hA1
      · next hf =>
        exact .inr ⟨w, rfl, hwT, fun env => hBp.typed_dataFree hO hD hPD hf env w hwT hwn⟩
      · exact hte.alts p.2 u w hBp.ty hwT hwn hw.symm A1 hA1
    rcases hal with ⟨g, hg, hgt⟩ | ⟨v, hv, hv'⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, hgt⟩
    rcases altsOf_hold hO hD hPD hte hcs hvo (fun p hp => hB p (List.mem_cons_of_mem _ hp))
      (fun p hp => hR p (List.mem_cons_of_mem _ hp)) hT A2 hA2 with ⟨g, hg, hgt⟩ | ⟨vs, hvs, he⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, hgt⟩
    · exact .inr ⟨v :: vs, .cons hv' hvs, by simp [he, hv, hw]⟩

/-- The term of the failure of the body `b`, where it can get stuck, by the terms `call` of the
failures of its calls (`failBodyP`, also under assumptions of propositions): none for a body that
can't, or whose failure has no term, or one with binders other than quantifiers. Where a call has
no such term, as that of a recursive function, it is the term of where the body gets stuck
(`stuckT`). -/
def failsOf (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) (b : Expr) : Option SmtTerm :=
  if safeB D S Γ b then none else
    (failBodyP D S call Γ b <|> stuckT D S call Γ b).filter fun ft => noBinder ft || quantOnly ft

/-- The constants that a quantifier is instantiated at where the terms of the fact have none of the
sort of a parameter: those that the steps define, and those of the facts. -/
def instConsts (r : TermSteps) (_ : Unit) : List SmtTerm :=
  (r.fresh.map fun st => __eo_to_smt st.const) ++
    r.facts.flatMap fun t => (Inox.Bridge.consts (__eo_to_smt t)).map fun (s, T) => .UConst s T

/-- The universal quantifiers that the query assumes (`condAlls`), without the calls of `te.syms` that their
bodies assume. -/
def queryAlls (r : TermSteps) (te : TagEnv) : List CondAll :=
  ((queryEv r).flatMap condAlls).map (·.dropSyms te.syms)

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
  ((queryAlls r te).filter fun a => F && a.typed D S Γ &&
      !(te.syms.isEmpty && a.conds.isEmpty && match a.ps with
      | [p] => dataFree p.2 && smtNoReal (trT D p.2) && (ks.any fun u => paramsB (ptys D [p]) [u]) &&
          (Inox.Rules.pathsI r).alls.any fun q => decide (q.2.2 = tr D S (a.ps ++ Γ) a.body)
      | _ => false)).flatMap fun a =>
      let G := a.guards D S Γ
      let b := tr D S (a.ps ++ Γ) a.body
      (instTuples ks (instConsts r) D a.ps).flatMap fun us =>
        let V := Inox.Rules.instC D S te.vals te.resp Γ a.ps a.body us
        if (paramsB (ptys D a.ps) us && (a.ps.zip us).all fun q => valueB cs (Γ ++ te.chosen) D q.1.2 q.2) = true ∧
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
  ((queryAlls r te).filter fun a => F && a.typed D S Γ).flatMap fun a =>
    ((failsOf D S te.call (a.ps ++ Γ) a.body).toList).flatMap fun f =>
      let G := a.guards D S Γ
      let b := tr D S (a.ps ++ Γ) a.body
      (instTuples ks (instConsts r) D a.ps).flatMap fun us =>
        if (paramsB (ptys D a.ps) us && (a.ps.zip us).all (fun q => valueB cs (Γ ++ te.chosen) D q.1.2 q.2) &&
            ((noBinder f || (quantOnly f && us.all noVarB)) &&
              (ptys D a.ps).all fun k => Inox.Fresh.avoidK k f)) = true then
          (altsOf te a.ps us).filterMap fun A =>
            let f := substSmt (bindParams (ptys D a.ps) us) f
            let c := Inox.TypedTerms.orAll ((G ++ A ++ [f]).filter (!Inox.TypedTerms.refuted ·))
              (substSmt (bindParams (ptys D a.ps) us) b)
            if __smtx_typeof c = .Bool then some c else none
        else []

/-- What the terms of propositions (`Inox.Rules.lit`) take from the checks: the terms of the failures of
Booleans (`failBodyP`, `failsOf`), and the terms `ks` for the parameters of quantifiers, with the conditions
of `te.alts`. -/
def litEnv (r : TermSteps) (te : TagEnv) (ks : List SmtTerm) : Inox.Rules.LitEnv :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let cs := ratConsts r
  let valB := fun T => te.sorts.any (tyBeq T) && bindsTy D T && Inox.Joined.closedIn 100 [] T
  { D, S, Γ
    fail := fun Δ e => if safeB D S Δ e then none else failBodyP D S te.call Δ e
    stuck := failsOf D S te.call
    full := fun T => (te.plain || dataFree T) &&
      (smtNoReal (trT D T) || (valB T && (Inox.Rules.someV D 20 T).isSome))
    insts := fun ps => (instTuples ks (instConsts r) D ps).flatMap fun us =>
      if (paramsB (ptys D ps) us && (ps.zip us).all (fun q => valueB cs (Γ ++ te.chosen) D q.1.2 q.2) &&
          us.all noVarB) = true then
        (altsOf te ps us).filterMap fun A =>
          if (A.all fun g => noVarB g && decide (__smtx_typeof g = .Bool)) = true then some (A, us) else none
      else []
    preds := true
    typs := te.free, vals := valB }

/-- The terms that the conjunction `t` joins. -/
def conjs : SmtTerm → List SmtTerm
  | .and a b => conjs a ++ conjs b
  | t => [t]

/-- The quantifiers that the steps of `r` give counterexamples, each as the negation of an existential
quantifier, which comes with the literal of the instance. -/
def literalQuants (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  (Inox.Rules.skolemQuants r).filterMap fun (q, ψ) => match __eo_to_smt q with
    | .not (.exists s T b) => some (.exists s T b, __eo_to_smt ψ)
    | _ => none

/-- What the quantifiers that the query assumes say where their bodies are propositions, which may have
quantifiers of their own: their instances at the terms `ks`, each under the conditions of its quantifier,
with those of the nested quantifiers that hold, and with the literals of the counterexamples of those that
fail in their places (`Inox.Rules.lit_ok`, `Inox.Rules.readQs_ok`), with the constants of `rationalDefs` for the
numbers that they are. -/
def nestedInstClauses (r : TermSteps) (te : TagEnv) (ks : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qs := (queryAlls r te).filter fun a => infer D S (a.ps ++ Γ) a.body ≠ some .bool
  if qs.isEmpty || !dataCheck D then [] else
  let K := litEnv r te ks
  let Q := literalQuants r
  let ρ := rationalDefs r
  qs.flatMap fun a =>
    let G := a.guards D S Γ
    (conjs (Inox.Rules.lit K true [] [] (.Forall (a.ps.map fun p => .Param p.1 p.2) a.body))).filterMap fun c =>
      let c := Inox.TypedTerms.orAll (G.filter (!Inox.TypedTerms.refuted ·)) 
        (Inox.Rules.foldQuots ρ (Inox.Rules.readQs 8 Q true 8 c))
      if __smtx_typeof c = .Bool then some c else none

/-- The instances at the terms `ks` of the universal quantifiers that the bodies of the functions of the
calls `callsI` and `te.vals`, those of the bodies of lambdas included, assume (`qasmsC`), with the terms of the arguments of the call for the parameters: each
under the guard of the call and the conditions of the quantifier, under those of `te.alts`, one of which
holds where the program doesn't give the type to the term, and where the body of the quantifier can get
stuck, unless it fails there (`failsOf`). -/
def bodyInstClauses (r : TermSteps) (te : TagEnv) (ks : List SmtTerm) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let es := quantEqs r
  if es.isEmpty || !dataCheck D then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let cs := ratConsts r
  ((Inox.Rules.callsI r ++ te.vals).filter fun q => es.any (fun e => smtHead (lhsOf e) == smtHead q.2) &&
      decide (__smtx_typeof q.1 = .Bool)).eraseDups.flatMap fun q =>
    (es.filter fun e => smtHead (lhsOf e) == smtHead q.2 && paramsB e.params (smtArgs q.2) &&
      (smtArgs q.2).all noVarB).flatMap fun e =>
    ((qasmsC D S (sigOf e).params (bindParams e.params (smtArgs q.2)) (bodyOf e)).filter fun a =>
      formulaCheck D S a.2.ctx (.Forall a.2.ps a.2.q)).flatMap fun (G, a) =>
    let ps := paramPairs a.ps
    let b := tr D S (ps ++ a.ctx) a.q
    let fs := if safeB D S (ps ++ a.ctx) a.q then [[]] else
      ((failsOf D S te.call (ps ++ a.ctx) a.q).filter fun f =>
        noBinder f && (ptys D ps).all fun k => Inox.Fresh.avoidK k f).toList.map ([·])
    fs.flatMap fun f => (instTuples ks (instConsts r) D ps).flatMap fun us =>
      if (paramsB (ptys D ps) us && (ps.zip us).all (fun q => valueB cs (Γ ++ te.chosen) D q.1.2 q.2) &&
          us.all fun u => noBinder u && decide (substSmt a.σ u = u)) = true then
        let at' (t : SmtTerm) := substSmt (bindParams (ptys D ps) us) t
        if noBinder (at' b) && f.all (noBinder <| at' ·) then
          (altsOf te ps us).filterMap fun A =>
            let c := Inox.TypedTerms.orAll ((.not q.1 :: (G ++ A ++ f.map fun t =>
              substSmt a.σ (at' t))).filter (!Inox.TypedTerms.refuted ·)) (substSmt a.σ (at' b))
            if __smtx_typeof c = .Bool then some c else none
        else []
      else []

/-- The applications in the clauses `C` of a function to the two sides of an equation of `ks` are equal
where the equation holds: what `C` has of the one says it of the other. -/
def congClauses (ks C : List SmtTerm) : List SmtTerm :=
  let as := (C.flatMap appTerms).uniqT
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
  let as := (C.flatMap clauseAtoms).uniqT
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
  let fs := (J.filterMap fun q => (smtArgs q.2).head?).uniqT
  ((Inox.Rules.pathsI r).enab.flatMap fun q => q.2.flatMap clauseAtoms).uniqT.filterMap fun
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

/-- The query assumes the quantifiers of `queryAlls`. -/
theorem queryAlls_ok [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {r : TermSteps} {bs : List Binding} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n (Env.Env [] bs) q = .Ok v)
    {te : TagEnv} (hsy : ∀ g ∈ te.syms, ∀ v m, 1 ≤ m → fcall G O P m g [] [] [v] = .Ok (.BoolV true)) :
    ∀ a ∈ queryAlls r te, a.Ok G O P D S Γ (Env.Env [] bs) := by
  intro a ha
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, hq, ha'⟩ := List.mem_flatMap.mp ha'
  obtain ⟨hqt, n, v, hv⟩ := hqs q hq
  exact (condAlls_sound hO q hqt hv a' ha').dropSyms hO hsy

/-- The instances of `altInstClauses` hold where the query does. -/
theorem altInstClauses_hold [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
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
    (hvo : ValsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) M)
    (hte : te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M) (ks : List SmtTerm) :
    ∀ u ∈ altInstClauses r te ks, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
  obtain ⟨hB, hn, hb⟩ := CondAll.typed_of_check hS_sig.data (Bool.and_eq_true_iff.mp ht).1
  have hg := (queryAlls_ok hO hqs hte.syms a ha).guards hO hty hS_sig hP.data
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
  rcases altsOf_hold hO hS_sig.data hP.data hte hrc (hvo.append hte.chosen) hB (List.all_eq_true.mp hRT)
    (params_of_paramsB hty hC.wf hp).2 A hA with ⟨g, hg, hgt⟩ | ⟨vs, hvs, hv⟩
  · exact .inl ⟨g, List.mem_append_right _ (List.mem_append_right _ hg), hgt⟩
  exact (Inox.Rules.eval_allsInstC hO hTQ hty hS_sig hP hEnv hC.wf hC.calls hC.vars hB hn hb halls.1
    hte.vals hte.resp hasm hp hvs hv).imp_left Inox.Rules.Hit.left

/-- The instances of `failInstClauses` hold where the query does. -/
theorem failInstClauses_hold [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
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
    (hvo : ValsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) M)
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
  have hg := (queryAlls_ok hO hqs hte.syms a ha).guards hO hty hS_sig hP.data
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
  rcases altsOf_hold hO hS_sig.data hP.data hte hrc (hvo.append hte.chosen) hB (List.all_eq_true.mp hRT)
    (params_of_paramsB hty hC.wf hp).2 A hA with ⟨g, hg, hgt⟩ | ⟨vs, hvs, hv⟩
  · exact .inl ⟨g, List.mem_append_left _ (List.mem_append_right _ hg), hgt⟩
  exact (eval_allsInst_or hO hTQ hty hS_sig hF hP hEnv hC.wf hC.calls hC.vars hB hn hb
    halls.1 hasm hp hvs hv hcl hft hsub (List.all_eq_true.mp hav)).symm.imp_left fun h =>
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩

theorem conjs_true {M : SmtModel} : ∀ {t : SmtTerm}, __smtx_model_eval M t = .Boolean true →
    ∀ c ∈ conjs t, __smtx_model_eval M c = .Boolean true := by
  intro t
  induction t using conjs.induct with
  | case1 a b iha ihb =>
    intro h c hc
    rw [conjs] at hc
    simp only [__smtx_model_eval] at h
    obtain ⟨x, y, hx, hy⟩ := Inox.Rules.bool2_inv (by simp) h
    have h := (Inox.Rules.ev_and hx hy).symm.trans (by simpa only [__smtx_model_eval] using h)
    simp only [SmtValue.Boolean.injEq, Bool.and_eq_true] at h
    exact (List.mem_append.mp hc).elim (iha (h.1 ▸ hx) c) (ihb (h.2 ▸ hy) c)
  | case2 t h =>
    intro ht c hc
    rw [conjs] at hc
    · cases List.mem_singleton.mp hc
      exact ht
    · assumption

theorem literalQuants_hold (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hw : model_wf M)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true) :
    ∀ q ∈ literalQuants r, ∃ b, __smtx_model_eval M q.1 = .Boolean b ∧
      __smtx_model_eval M q.2 = .Boolean !b := by
  intro q hq
  obtain ⟨⟨q0, ψ⟩, hp, hq⟩ := List.mem_filterMap.mp hq
  obtain ⟨b, h1, h2⟩ := Inox.Rules.skolemQuants_hold hty hw hcl _ hp
  dsimp only at h1 h2 hq
  split at hq
  · next s T t he =>
    cases hq
    obtain ⟨c, hc⟩ := Inox.Rules.exists_bool M s T t
    rw [he, Inox.Rules.ev_not hc] at h1
    cases h1
    exact ⟨c, hc, h2⟩
  · cases hq

/-- What `litEnv` takes from the checks is so. -/
theorem litEnv_ok [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {P : Program} {r : TermSteps} {env : Env} (hTQ : O.TypingWF P)
    (hS : SigOk (dataOf r) (sigsR r)) (hF : FoData (dataOf r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    {te : TagEnv} {M : SmtModel} (hw : model_wf M)
    (hA : Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hrc : ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c))
    (hvo : ValsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) M)
    (hte : te.Holds G O P (dataOf r) (sigsR r) M) (hpl : te.plain = true → ProgPlain (dataOf r) P)
    (hcl : CallSpec G O P (dataOf r) (sigsR r) te.call) (ks : List SmtTerm) :
    (litEnv r te ks).Ok G O P M where
  fail := by
    intro Δ e f h hf env N hE hB hw hc hV
    simp only [litEnv] at hf h hE hc hV
    split at hf
    · cases hf
    exact failBodyP_spec hO hty hTQ hS hF hP hcl _ (Nat.lt_succ_self _) h hE hB hw hc hV hf
  stuck := by
    intro Δ e f h hf env N hE hB hw hc hV m hm
    simp only [litEnv] at hf h hE hc hV
    unfold failsOf at hf
    split at hf
    · cases hf
    obtain ⟨hf, -⟩ := Option.filter_eq_some_iff.mp hf
    cases hp : failBodyP (dataOf r) (sigsR r) te.call Δ e with
    | some g =>
      rw [hp] at hf
      cases hf
      obtain ⟨b, hb, hi⟩ := failBodyP_spec hO hty hTQ hS hF hP hcl _ (Nat.lt_succ_self _) h hE hB hw hc hV hp
      cases b
      · exact absurd (hi.mp rfl) (not_val_of_stuck hO hm)
      · exact hb
    | none =>
      rw [hp] at hf
      exact stuckT_true hO hty hS hP hE hB hw hc hV hF hcl hB h hm hf
  full := by
    intro T h
    simp only [litEnv, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨h.2.imp_right fun h => ?_, fun v hT hQ hv hn env => ?_⟩
    · obtain ⟨hv, hs⟩ := h
      obtain ⟨v, hs⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨by simpa only [litEnv, Bool.and_eq_true] using hv, v,
        Inox.Rules.someV_ok hS.data _ (Inox.Rules.bindsTy_frag hF hv.1.2) hs⟩
    rcases h.1 with h | h
    · exact (hQ.has_type_iff hO hS.data hP.data (hpl h) hT env v).mpr ⟨hv, hn⟩
    · exact hQ.typed_free hO hS.data hP.data hT h env v hv hn
  insts := by
    intro ps hB i hi
    simp only [litEnv] at hi hB ⊢
    obtain ⟨us, -, hi⟩ := List.mem_flatMap.mp hi
    split at hi
    swap
    · cases hi
    next hc =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hnv⟩ := hc
    obtain ⟨A, hA, hi⟩ := List.mem_filterMap.mp hi
    split at hi
    swap
    · cases hi
    next hg =>
    cases hi
    refine ⟨hp, List.all_eq_true.mp hnv, fun g hgA => ?_, altsOf_hold hO hS.data hP.data hte hrc (hvo.append hte.chosen) hB
      (List.all_eq_true.mp hv) (params_of_paramsB hty hw hp).2 A hA⟩
    simpa using List.all_eq_true.mp hg g hgA
  preds := fun _ => hA.2.2
  typs := hte.free
  closed := by
    intro T h
    simp only [litEnv, Bool.and_eq_true] at h
    exact h.2

/-- The clauses of `nestedInstClauses` hold where the query does. -/
theorem nestedInstClauses_hold [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {P : Program} {r : TermSteps} {bs : List Binding}
    (hTQ : O.TypingWF P) (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O P n (Env.Env [] bs) q = .Ok v)
    {te : TagEnv} {M : SmtModel} (hw : model_wf M)
    (hA : Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M)
    (hsat : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true)
    (hrc : ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c))
    (hvo : ValsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) M)
    (hte : te.Holds G O P (dataOf r) (sigsR r) M) (hpl : te.plain = true → ProgPlain (dataOf r) P)
    (hcl : CallSpec G O P (dataOf r) (sigsR r) te.call) (ks : List SmtTerm) :
    ∀ u ∈ nestedInstClauses r te ks, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  unfold nestedInstClauses at hu
  dsimp only at hu
  split at hu
  · cases hu
  next hD =>
  have hF : FoData (dataOf r) := foData_of_check (by
    cases h : dataCheck (dataOf r)
    · simp [h] at hD
    · rfl)
  obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨ha, -⟩ := List.mem_filter.mp ha
  obtain ⟨c, hc, hu⟩ := List.mem_filterMap.mp hu
  split at hu
  swap
  · cases hu
  next hbt =>
  cases hu
  refine Inox.TypedTerms.orAll_true hty hw hbt (Or.imp_left Inox.TypedTerms.holds_not_refuted ?_)
  refine ((queryAlls_ok hO hqs hte.syms a ha).guards hO hty hS hP.data
    (call_ty' hO hty hS hP) hEnv hw hA.1 hA.2.1).imp_right fun hasm => ?_
  have hK := litEnv_ok hO hty hTQ hS hF hP hw hA hrc hvo hte hpl hcl ks
  have hpl : Inox.Rules.Place G O P (litEnv r te ks) M bs [] [] [] [] M :=
    { binders := by simp, nodup := by simp, params := rfl, typed := .nil, vals := rfl,
      bound := by simp [bind_all], terms := by simp, wf := hw, calls := hA.1, vars := hA.2.1,
      preds := fun _ => hA.2.2, same := fun _ _ => rfl,
      valued := fun T hT => by
        simp only [litEnv, Bool.and_eq_true, List.any_eq_true] at hT
        obtain ⟨⟨⟨U, hU, he⟩, hb⟩, -⟩ := hT
        cases tyBeq_eq _ _ he
        exact hte.sorts _ hU (Inox.Rules.bindsTy_frag hF hb) }
  have hev := Inox.Rules.lit_ok hO hTQ hty (K := litEnv r te ks) hS hF hP hK hEnv htot _
    (Nat.lt_succ_self _) hpl (m := 0) (pol := true)
    (e := .Forall (a.ps.map fun p => .Param p.1 p.2) a.body) (by
      rw [ftruthA]
      simp only [Inox.Rules.envAt, append_env]
      rw [hasm])
  have h1 := conjs_true hev c hc
  rw [Inox.Rules.eval_foldQuots (rationalDefs_hold hty hw hsat)]
  exact Inox.Rules.readQs_ok hty hw (literalQuants_hold hty hw hsat) 8 c true h1

/-- The instances of `bodyInstClauses` hold where the calls have values. -/
theorem bodyInstClauses_hold [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound)
    (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link}
    (hTQ : O.TypingWF (linkProgram R r L)) (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    {te : TagEnv} {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (Inox.Rules.callsI r))
    (hrc : ∀ c ∈ ratConsts r, RatV (__smtx_model_eval M c))
    (hvo : ValsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) M)
    (hte : te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    (hcl : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) te.call) (ks : List SmtTerm) :
    ∀ u ∈ bodyInstClauses r te ks, __smtx_model_eval M u = SmtValue.Boolean true := by
  intro u hu
  unfold bodyInstClauses at hu
  dsimp only at hu
  split at hu
  · cases hu
  next hD =>
  have hF : FoData (dataOf r) := foData_of_check (by
    cases h : dataCheck (dataOf r)
    · simp [h] at hD
    · rfl)
  obtain ⟨q, hq, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨hq, hqt⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hq)
  have hqt := (Bool.and_eq_true_iff.mp hqt).2
  replace hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (Inox.Rules.callsI r ++ te.vals) :=
    inv_append hJ hte.vals
  obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨he, hem⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hem
  obtain ⟨⟨hhead, hparams⟩, hnv⟩ := hem
  obtain ⟨⟨Gs, a⟩, ha, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨ha, hfc⟩ := List.mem_filter.mp ha
  obtain ⟨f, hf, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨us, -, hu⟩ := List.mem_flatMap.mp hu
  split at hu
  swap
  · cases hu
  next hp =>
  split at hu
  swap
  · cases hu
  next hnb =>
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp hnb
  obtain ⟨⟨hp, hRT⟩, hus⟩ := hp
  obtain ⟨hnb, hnf⟩ := hnb
  obtain ⟨A, hA, hu⟩ := List.mem_filterMap.mp hu
  dsimp only at hu
  split at hu
  swap
  · cases hu
  next hbt =>
  cases hu
  refine Inox.TypedTerms.orAll_true hty hw hbt (Or.imp_left Inox.TypedTerms.holds_not_refuted ?_)
  by_cases hg : __smtx_model_eval M q.1 = SmtValue.Boolean true
  swap
  · obtain ⟨bg, hbg⟩ := eval_bool hty hw (of_decide_eq_true hqt)
    refine .inl ⟨_, List.mem_cons_self, ?_⟩
    cases bg with
    | true => exact absurd hbg hg
    | false =>
      rw [__smtx_model_eval, hbg]
      rfl
  rcases qasmsC_of_called hO hty hS_sig hP (hEB e (List.mem_filter.mp he).1) hw hc (hJ q hq hg) hnv hhead
    hparams _ ha with ⟨g, hg, hgt⟩ | ⟨bs, hC, hasm⟩
  · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hg)), hgt⟩
  obtain ⟨ctx, σ, aps, b⟩ := a
  obtain ⟨ps, rfl, hB, hn, hb⟩ : ∃ ps, aps = ps.map (fun p => Param.Param p.1 p.2) ∧
      (∀ p ∈ ps, QBinder (dataOf r) (sigsR r) p.1 p.2) ∧
      (ps.map Prod.fst).Nodup ∧ HasTy (dataOf r) (sigsR r) (ps ++ ctx) b .BooleanType := by
    have := formula_sound hS_sig.data hF (sigsR r) _ _ hfc
    generalize hf : Expr.Forall aps b = f at this
    cases this with
    | leaf h => subst hf; cases h
    | @forall_ x T b hB hb =>
      cases hf
      exact ⟨[(x, T)], rfl, by simpa using hB, by simp, hb⟩
    | @foralls ps b _ hB hn hb =>
      cases hf
      exact ⟨ps, rfl, hB, hn, hb⟩
  simp only [paramPairs_map] at hf hp hRT hnb hnf hA ⊢
  rcases altsOf_hold hO hS_sig.data hP.data hte hrc (hvo.append hte.chosen) hB hRT
    (params_of_paramsB hty hw hp).2 A hA with ⟨g, hg, hgt⟩ | ⟨vs, hvs, hv⟩
  · exact .inl ⟨g, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hg)), hgt⟩
  have hs := fun (t : SmtTerm) h => eval_subst (fun e h => (hC.subst e h).1) M t h
  replace hv : vs.map (trV (dataOf r)) = us.map (__smtx_model_eval (setConsts M (bindingValues M σ))) := by
    rw [hv]
    refine List.map_congr_left fun u hu => ?_
    rw [← hs u (hus u hu).1, (hus u hu).2]
  rw [hs _ hnb]
  split at hf
  · next hsb =>
    exact .inr (eval_allsInst hO hTQ hty hS_sig hP hC.ty hC.wf hC.calls hC.vars hB hn hb hsb hC.bound hasm
      hp hvs hv)
  obtain ⟨ft, hft, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hft, hav⟩ := Option.filter_eq_some_iff.mp (Option.mem_toList.mp hft)
  obtain ⟨hnt, hav⟩ := (Bool.and_eq_true _ _).mp hav
  unfold failsOf at hft
  split at hft
  · cases hft
  refine (eval_allsInst_or hO hTQ hty hS_sig hF hP hC.ty hC.wf hC.calls hC.vars hB hn hb
    hC.bound hasm hp hvs hv hcl (Option.filter_eq_some_iff.mp hft).1 (by rw [hnt]; rfl)
    (List.all_eq_true.mp hav)).symm.imp_left fun h => ?_
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
  rw [hs _ (hnf ft (List.mem_singleton_self _))]
  exact h

/-- The equations `E` of the calls in the clauses `C`, and of those in the bodies of these calls, `n`
times over. -/
def eqsOf (E : List SmtTerm) : Nat → List SmtTerm → List SmtTerm
  | 0, _ => []
  | n + 1, C =>
    let ts := Std.HashSet.ofList (C.flatMap appTerms)
    let H := E.partition fun
      | .imp _ (.eq x _) => ts.contains x
      | _ => false
    H.1 ++ eqsOf H.2 n H.1

theorem mem_eqsOf {c : SmtTerm} : ∀ {n : Nat} {E C : List SmtTerm}, c ∈ eqsOf E n C → c ∈ E
  | 0, _, _, h => absurd h List.not_mem_nil
  | _ + 1, _, _, h => by
    simp only [eqsOf, List.partition_eq_filter_filter, List.mem_append] at h
    exact h.elim (fun h => (List.mem_filter.mp h).1) fun h => (List.mem_filter.mp (mem_eqsOf h)).1

/-- A term of the facts of the sort of each quantifier that the query assumes and that no term of `ks`
has: an instance doesn't mention the term that it is at where the body of the quantifier doesn't use
its parameter. -/
def otherTerms (r : TermSteps) (ks : List SmtTerm) : List SmtTerm :=
  (Inox.Rules.pathsI r).alls.filterMap fun a =>
    let ofSort (u : SmtTerm) : Bool := paramsB [(a.1, a.2.1)] [u]
    if ks.any ofSort then none
    else r.facts.findSome? fun t => (Inox.Rules.groundsSmt [__eo_to_smt t]).find? ofSort

/-- The equalities that the clauses `E` conclude. -/
def eqParts (E : List SmtTerm) : List SmtTerm :=
  E.filterMap fun
    | .imp _ (.eq a b) => some (.eq a b)
    | .eq a b => some (.eq a b)
    | _ => none

/-- The clauses `te.lams` of the lambdas that the instances `I` create, with those that say that the
applications to equal lambdas are equal (`congClauses`), in `I` and in the clauses `C`. -/
def lamClausesOf (te : TagEnv) (I C : List SmtTerm) : List SmtTerm :=
  let E := te.lams I
  if E.isEmpty then [] else E ++ congClauses (eqParts E) (E ++ C)

theorem lamClausesOf_hold (hty : LogosTyping) [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} {P : Program}
    {D : List Data} {S : List Sig} {M : SmtModel} (hw : model_wf M) {te : TagEnv}
    (hte : te.Holds G O P D S M) (I C : List SmtTerm) :
    ∀ c ∈ lamClausesOf te I C, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  simp only [lamClausesOf] at hc
  split at hc
  · cases hc
  · exact (List.mem_append.mp hc).elim (hte.lams I c) (congClauses_hold hty hw _ _ c)

/-- The terms at the positions of `t` where `p` has the constant `x`. -/
def posArgs (x : SmtTerm) : SmtTerm → SmtTerm → List SmtTerm
  | .Apply f a, .Apply g b => posArgs x f g ++ posArgs x a b
  | p, t => if decide (p = x) then [t] else []

/-- The terms where the query evaluates the bodies of the quantifiers that it assumes (`queryAlls`), at each of their
parameters: the arguments, at the positions of the parameter in a call of the body, of the calls of the same functions
that have values (`te.vals`), such as the counterexample of a quantifier of the same body that the query names false. -/
def evalWits (r : TermSteps) (te : TagEnv) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let cs := te.vals.map Prod.snd
  if cs.isEmpty then [] else
  ((queryAlls r te).flatMap fun a =>
    let ts := (Inox.Rules.subtermsSmt (tr D S (a.ps ++ Γ) a.body)).filter fun t => cs.any fun c =>
      decide (smtHead t = smtHead c)
    (ptys D a.ps).flatMap fun (x, T) => ts.flatMap fun t => cs.flatMap fun c =>
      if smtHead t = smtHead c then posArgs (.UConst x T) t c else []).uniqT

/-- The terms of the instances `I` that the terms `ks` leave out: the terms that they instantiate quantifiers at,
where the fact has none of their sorts (`instConsts`), and the calls of their bodies and of their conditions. Their typings
(`TagEnv.typs`) are those that make false the conditions under which an instance may have no value, such as
that the function of a call of the body is of its type, or that the call is a Boolean where the query evaluates it. -/
def instGrounds (ks I : List SmtTerm) : List SmtTerm :=
  (Inox.Rules.groundsSmt I).filter fun u => !ks.contains u

/-- The terms of `ks` where the instances of a quantifier are tried first: those that aren't Booleans, and
the Booleans that are values of arguments, or constants. The others are the formulas of the fact
and of its definitions, each of which would make an instance of every quantifier over Booleans. -/
def valueTerms (ks : List SmtTerm) : List SmtTerm :=
  let args := ks.filterMap fun t => match t with
    | .Apply _ a => some a
    | _ => none
  let logic := ks.flatMap fun t => match t with
    | .not a => [t, a]
    | .and a b | .or a b | .imp a b | .eq a b => [t, a, b]
    | .ite c a b => [c, a, b]
    | .Apply _ _ => [t]
    | _ => []
  ks.filter fun u => match u with
    | .Boolean _ => true
    | _ => !decide (__smtx_typeof u = .Bool) || args.contains u || !logic.contains u

/-- An instance of a quantifier that the query assumes, or that the body of the function of a call does
(`bodyInstClauses`), at any terms of the sorts of its parameters, those where the query evaluates its body
(`evalWits`) included
(`eval_allInst`, `eval_allsInstC`), where the clauses `te.typs` of its terms and of those of the instances (`instGrounds`) conclude that they are of the type that
the quantifier ranges over, or the conditions `te.alts` do, up to the equations of its terms
(`congClauses`) and those of the calls of the instances, of the typings, of its terms and of
the query (`eqsOf`), or with the equalities of the lambdas that the instances create with those of the
query (`lamClausesOf`), and given that the query has values (`noFailClauses`) and that each value of a
datatype is of one of its constructors (`exhaustClauses`). The terms of `evalWits` and the typings of those of `instGrounds`
are only read where `ext` holds, as they make many more instances. The
instances are at the terms `js`, where `ks` are the terms of the fact. -/
def instCheckOn (ext : Bool) (r : TermSteps) (te : TagEnv) (t : Term) (ks js : List SmtTerm) : Bool :=
  let I := altInstClauses r te js ++ failInstClauses r te js ++ bodyInstClauses r te js ++
    nestedInstClauses r te js
  let Ty := te.typs (ks ++ if ext then instGrounds ks I else [])
  let C := allInstClauses r js ++ Ty ++ I ++ noFailClauses r te ++
    eqsOf te.eqs 3 (I ++ (if ext then Ty else []) ++ r.base.map (__eo_to_smt ·) ++ ks)
  -- also with the fields in place of their selections from constructions, as in the invariant of one
  let C := ctxI r ++ withSel (C ++ (congClauses ks C ++ exhaustClauses (dataOf r) C))
  let Q := lamClausesOf te I C
  -- or with the definitions of the steps in place, as that of a lambda that the instance creates, or of an
  -- argument whose construction the conditions of a typing read,
  -- or with unit propagation alone, which the entailment may miss where its search gives up
  ((entailedBy [] C [] (__eo_to_smt t) ||
    ((!r.lifts.isEmpty || ext && !(Inox.Rules.pathsI r).binds.isEmpty) &&
      entailedBy [] (withSel ((Inox.Rules.pathsI r).normAll C)) []
      ((Inox.Rules.pathsI r).norm (__eo_to_smt t))) ||
    (!Q.isEmpty && entailedBy [] (Q ++ C) [] (__eo_to_smt t))) ||
    Inox.Rules.Coverage.unitFact C (__eo_to_smt t))

/-- `instCheckOn` at the terms of the fact, with those of `evalWits` where `ext` holds: with the instances at
`valueTerms` first, then at all. -/
def instCheckAt (ext : Bool) (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  (!(Inox.Rules.pathsI r).alls.isEmpty || ((queryEv r).any fun q => !(condAlls q).isEmpty) ||
    !(quantEqs r).isEmpty) &&
  let ks0 := instTerms r (__eo_to_smt t)
  let ks0 := ks0 ++ (te.caps ks0).filter fun u => !ks0.contains u
  let ks := ks0 ++ otherTerms r ks0 ++ if ext then (evalWits r te).filter fun u => !ks0.contains u else []
  let js := valueTerms ks
  (js.length != ks.length && instCheckOn ext r te t ks js) || instCheckOn ext r te t ks ks

/-- `instCheckAt` at the terms of the fact. -/
def allInstCheck : TermSteps → TagEnv → Term → Bool := instCheckAt false

/-- `instCheckAt` at the terms where the query evaluates the bodies of its quantifiers too (`evalWits`). -/
def evalInstCheck : TermSteps → TagEnv → Term → Bool := instCheckAt true

theorem holds_instCheckOn (ext : Bool) (ks js : List SmtTerm) :
    TagSound fun r te t => instCheckOn ext r te t ks js := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ hqs hqp htot te _ hpl hfr hcl htyp t
    ht assums hsub M ⟨hM, hK⟩ hsat
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hte := htyp M hM hK ⟨hsat.1, fun a ha => hsat.2 a (hsub ha)⟩
  dsimp only [instCheckOn] at ht
  rw [Bool.or_eq_true] at ht
  refine have key := ?_
    ht.elim (fun ht => by
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ht
      exact ht.symm.elim (fun ht => entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1
        (fun u hu => (List.mem_append.mp hu).elim (lamClausesOf_hold hty hsat.1 hte _ _ u) (key u))
        (fun _ h => absurd h List.not_mem_nil) ht.2) fun ht => ht.elim (fun ht => entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 key
        (fun _ h => absurd h List.not_mem_nil) ht) fun ht => by
          rw [← Inox.Rules.eval_norm hC hty]
          refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1
            (withSel_hold hty hsat.1 fun u hu => ?_) (fun _ h => absurd h List.not_mem_nil) ht.2
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          exact (Inox.Rules.eval_norm hC hty v).trans (key v hv))
      fun ht => Inox.Rules.Coverage.unitFact_sound hty hsat.1 key ht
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
  · exact noFailClauses_hold hO hty hS_sig hP hEnv htot hqs hcl hsat.1 hM.1.1 hM.1.2.1 hqp hM.1.2.2 u hu
  rcases List.mem_append.mp hu with hu | hu
  swap
  · rcases List.mem_append.mp hu with hu | hu
    swap
    · exact nestedInstClauses_hold hO hty hTQ hS_sig hP hEnv htot hqs hsat.1 hM.1
        (fun c hc => hsat.2 c (hsub hc))
        (ratConsts_ok hty hEnv htot hM hC) (valsOk_of hEnv htot hC.vars) hte hpl hcl _ u hu
    rcases List.mem_append.mp hu with hu | hu
    swap
    · exact bodyInstClauses_hold hO hty hTQ hS_sig hP hEB hC.wf hC.calls
        (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hC)
        (ratConsts_ok hty hEnv htot hM hC) (valsOk_of hEnv htot hC.vars) hte hcl _ u hu
    exact (List.mem_append.mp hu).elim
      (altInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hC
        (ratConsts_ok hty hEnv htot hM hC) (valsOk_of hEnv htot hC.vars) hte _ u)
      (failInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hC
        (ratConsts_ok hty hEnv htot hM hC) (valsOk_of hEnv htot hC.vars) hte hcl _ u)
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

theorem holds_instCheckAt (ext : Bool) : TagSound (instCheckAt ext) := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls h1 h2 hqs hqp htot te h3 hpl hfr hcl htyp t
    ht assums hsub M hM hsat
  unfold instCheckAt at ht
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).2 with ht | ht
  · exact holds_instCheckOn ext _ _ hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls h1 h2 hqs
      hqp htot hpl hfr hcl htyp (Bool.and_eq_true_iff.mp ht).2 assums hsub M hM hsat
  · exact holds_instCheckOn ext _ _ hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls h1 h2 hqs
      hqp htot hpl hfr hcl htyp ht assums hsub M hM hsat

/-- A fact that follows from the equations of the calls in it once the sums, products, conjunctions and disjunctions of all are
grouped alike (`Inox.Rules.flatT`), with the definitions of the steps in place: such as `dbl(c + 1) = c + 1 + c + 1`, where the
body `a + a` is a sum of two sums. -/
def flatEqCheck (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  let φ := __eo_to_smt t
  let ts := appTerms φ
  let sum : SmtTerm → Bool
    | .plus _ _ | .mult _ _ | .and _ _ | .or _ _ => true
    | _ => false
  (ts.any fun u => (smtArgs u).any sum) &&
    let I := te.eqs.filter fun
      | .imp _ (.eq x _) => ts.contains x
      | _ => false
    !I.isEmpty && entailedBy [] ((Inox.Rules.pathsI r).normAll (ctxI r ++ I)) [] ((Inox.Rules.pathsI r).norm φ)

theorem holds_flatEqCheck : TagSound flatEqCheck := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ hqs hqp htot te _ hpl hfr hcl htyp t
    ht assums hsub M ⟨hM, hK⟩ hsat
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hte := htyp M hM hK ⟨hsat.1, fun a ha => hsat.2 a (hsub ha)⟩
  dsimp only [flatEqCheck] at ht
  replace ht := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).2).2
  rw [← Inox.Rules.eval_norm hC hty]
  refine entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hsat.1 (fun u hu => ?_)
    (fun _ h => absurd h List.not_mem_nil) ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  refine (Inox.Rules.eval_norm hC hty v).trans ?_
  rcases List.mem_append.mp hv with hv | hv
  · exact eval_ctxI hty hC hsat hsub v hv
  · exact hte.eqs v (List.mem_filter.mp hv).1

/-- The congruence of the literals of two instances of counterexamples (`Inox.Rules.Coverage.CongCx`), or the literal of
one whose quantifier holds (`Inox.Rules.Coverage.HoldsCx`), under the condition of the fact. -/
def cxFactCheck (r : TermSteps) (_ : TagEnv) : Term → Bool
  | .Apply (.Apply (.UOp .imp) p) i =>
    decide (__smtx_typeof (__eo_to_smt (mkImp p i)) = .Bool) &&
      (Inox.Rules.Coverage.holdsCxB (ctxI r) r.fresh p i ||
        match i with
        | .Apply (.Apply (.UOp .eq) a) b => Inox.Rules.Coverage.congCxB (ctxI r) r.fresh p a b
        | _ => false)
  | _ => false

theorem holds_cxFactCheck : TagSound cxFactCheck := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls _ _ hqs hqp htot te _ hpl hfr hcl htyp t
    ht assums hsub M ⟨hM, hK⟩ hsat
  have hC := Inox.Rules.ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hctx := eval_ctxI hty hC hsat hsub
  have hS : ∀ st ∈ r.fresh, ∀ c ∈ st.clauses, __smtx_model_eval M (__eo_to_smt c) = .Boolean true :=
    fun st hst c hc => hsat.2 c (hsub (clause_mem_extend hst hc))
  unfold cxFactCheck at ht
  split at ht
  swap
  · cases ht
  next p i =>
  obtain ⟨htb, ht⟩ := Bool.and_eq_true_iff.mp ht
  have htb := of_decide_eq_true htb
  rw [eo_to_smt_mkImp] at htb
  obtain ⟨hpb, hib⟩ := Inox.Extend.typeof_imp_bool htb
  show __smtx_model_eval M (__eo_to_smt (mkImp p i)) = _
  rw [eo_to_smt_mkImp]
  show __smtx_model_eval_imp _ _ = _
  obtain ⟨b, hb⟩ := eval_bool hty hsat.1 hpb
  cases b
  · rw [hb]
    exact Inox.Justified.imp_false_left (eval_bool hty hsat.1 hib)
  have hi : __smtx_model_eval M (__eo_to_smt i) = .Boolean true := by
    rcases Bool.or_eq_true_iff.mp ht with ht | ht
    · exact Inox.Rules.Coverage.holdsCx_holds hty hsat.1 hctx hS hb (Inox.Rules.Coverage.holdsCxB_iff.mp ht)
    · split at ht
      swap
      · cases ht
      next a c =>
      have h := Inox.Rules.Coverage.congCx_holds hty hsat.1 hctx hS hb (Inox.Rules.Coverage.congCxB_iff.mp ht)
      show __smtx_model_eval_eq _ _ = _
      rw [h]
      exact Inox.Fresh.eval_eq_self _
  rw [hi]
  exact Inox.Justified.imp_true_right (eval_bool hty hsat.1 hpb)

/-- The checks of the facts by the tags of their clauses. -/
def tagCheckList : List TagCheck :=
  [{ tag := some ("root", "no-failure"), check := noFailCheck, sound := holds_noFailCheck },
   { tag := none, check := callNoFailCheck, sound := holds_callNoFailCheck },
   { tag := some ("function-invocation", "typing-by-truth"), check := refFactCheck,
     sound := holds_refFactCheck },
   { tag := some ("forall", "body"), check := forallBodyCheck, sound := holds_forallBodyCheck },
   { tag := some ("function-invocation", "typing-by-truth"), check := allInstCheck,
     sound := holds_instCheckAt false },
   { tag := some ("function", "sums"), check := flatEqCheck, sound := holds_flatEqCheck },
   { tag := some ("forall", "counterexamples"), check := cxFactCheck, sound := holds_cxFactCheck },
   -- last, as it takes long: no clause has this tag, so that the check is only tried where the others fail
   { tag := some ("forall", "evaluations"), check := evalInstCheck, sound := holds_instCheckAt true }]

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

/-- What the checks of the tags read of the certificate, once for all facts: the clauses that say that
nothing fails (`noFailCheck`, `callNoFailCheck`), and the facts with the definitions of their local symbols
in place (`defForms`). -/
structure TagCache where
  noFail : EntailCache
  callNoFail : EntailCache
  /-- whether there are clauses of `callNoFail`, the definitions of the steps, and what `callNoFail` is with
  these in place -/
  callNorm : Thunk (Bool × Inox.Bridge.Paths × EntailCache)
  subst : Thunk (List (Term × SmtTerm × Term))

/-- The `TagCache` of the certificate `r`. -/
def tagCache (r : TermSteps) (te : TagEnv) : TagCache where
  noFail := entailCache [] (Inox.Rules.baseCtx r ++ noFailClauses r te) []
  callNoFail := entailCache [] (ctxI r ++ callNoFailClauses r) []
  callNorm := Thunk.mk fun _ =>
    let C := callNoFailClauses r
    let P := Inox.Rules.pathsI r
    (!C.isEmpty, P, entailCache [] (P.normAll (ctxI r ++ C)) [])
  subst := Thunk.mk fun _ => substitutedE r

/-- The checks of `tagCheckList` with their tags, by the cache `c`. -/
def TagCache.checks (c : TagCache) (r : TermSteps) (te : TagEnv) : List (ClauseTag × (Term → Bool)) :=
  [(some ("root", "no-failure"), fun t => c.noFail.entailedBy (__eo_to_smt t)),
   (none, fun t => c.callNoFail.entailedBy (__eo_to_smt t) || failFact (__eo_to_smt t) &&
     c.callNorm.get.1 && c.callNorm.get.2.2.entailedBy (c.callNorm.get.2.1.norm (__eo_to_smt t))),
   (some ("function-invocation", "typing-by-truth"), refFactCheck r te),
   (some ("forall", "body"), forallBodyCheck r te),
   (some ("function-invocation", "typing-by-truth"), allInstCheck r te),
   (some ("function", "sums"), flatEqCheck r te),
   (some ("forall", "counterexamples"), cxFactCheck r te),
   (some ("forall", "evaluations"), evalInstCheck r te)]

theorem tagCache_checks (r : TermSteps) (te : TagEnv) :
    (tagCache r te).checks r te = tagCheckList.map fun c => (c.tag, c.check r te) := by
  have h1 : noFailCheck r te = fun t => (tagCache r te).noFail.entailedBy (__eo_to_smt t) :=
    funext fun t => (entailCache_entailedBy _ _ _ _).symm
  have h2 : callNoFailCheck r te = fun t => (tagCache r te).callNoFail.entailedBy (__eo_to_smt t) ||
      failFact (__eo_to_smt t) && (tagCache r te).callNorm.get.1 &&
        (tagCache r te).callNorm.get.2.2.entailedBy ((tagCache r te).callNorm.get.2.1.norm (__eo_to_smt t)) := by
    funext t
    simp only [tagCache, entailCache_entailedBy, Thunk.get, callNoFailCheck]
  simp only [TagCache.checks, tagCheckList, List.map, h1, h2]

/-- `tagI` with the checks of the tag itself only, which cover most of its facts, and without congruence
where the clauses are those of the cache: the checks of the other tags take longer than the rules that read
no tag. -/
def TagCache.own (c : TagCache) (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  (r.facts.zip r.tags).any fun (u, tag) => u == t &&
    ((({ c with noFail := c.noFail.quick, callNoFail := c.callNoFail.quick } : TagCache).checks r te).filter
      (·.1 == tag)).any (·.2 t)

/-- `tagI`, by the cache `c`. -/
def TagCache.all (c : TagCache) (r : TermSteps) (te : TagEnv) (t : Term) : Bool :=
  (r.facts.zip r.tags).any fun (u, _) => u == t &&
    let C := c.checks r te
    (C.any (·.2 t) ||
      ((c.subst.get.filter fun q => q.1 == t && decide (__eo_to_smt q.2.2 = q.2.1)).map (·.2.2)).any
        fun t' => C.any (·.2 t'))

theorem tagCache_all (r : TermSteps) (te : TagEnv) : (tagCache r te).all r te = tagI r te := by
  have key : ∀ tag, tagChecks r te tag = fun t => tagCheckList.any (·.check r te t) := by
    intro tag
    funext t
    rw [Bool.eq_iff_iff]
    simp only [tagChecks, Bool.or_eq_true, List.any_eq_true, List.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨c, hc, h⟩ => ⟨c, hc.1, h⟩) id, .inr⟩
  funext t
  have hs : (tagCache r te).subst.get = substitutedE r := rfl
  unfold TagCache.all tagI
  simp only [tagCache_checks, List.any_map, Function.comp_def, key, hs, defForms]

theorem tagCache_own (r : TermSteps) (te : TagEnv) (t : Term) :
    ((tagCache r te).own r te t || tagI r te t) = tagI r te t := by
  cases h : (tagCache r te).own r te t
  · rfl
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hu, c, hc, h⟩ := h
    rw [← tagCache_all]
    refine (List.any_eq_true.mpr ⟨q, hq, ?_⟩).symm
    simp only [hu, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    left
    have hc := (List.mem_filter.mp hc).1
    simp only [TagCache.checks, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with rfl | rfl | hc
    · exact ⟨_, .inl rfl, EntailCache.of_quick h⟩
    · refine ⟨_, .inr (.inl rfl), ?_⟩
      rw [Bool.or_eq_true] at h ⊢
      exact h.imp_left EntailCache.of_quick
    · exact ⟨c, .inr (.inr hc), h⟩

theorem holds_tagI : TagSound tagI := by
  intro G _ O hO hty R r L bs hTQ _ hS_sig hP hEnv hnd hbase hE hEB halls hbound hAdt hqs hqp htot
    te K hpl hfr hcl htyp t ht
  simp only [tagI, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at ht
  obtain ⟨_, _, _, ht⟩ := ht
  have hT : ∀ {tag t}, tagChecks r te tag t = true → ∀ assums, extend r.base r.fresh ⊆ assums →
      Holds (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M) assums t := by
    intro tag t ht
    simp only [tagChecks, List.any_eq_true, Bool.or_eq_true, List.mem_filter] at ht
    have : ∃ c ∈ tagCheckList, c.check r te t = true := by
      rcases ht with ⟨c, ⟨hc, _⟩, h⟩ | ⟨c, hc, h⟩ <;> exact ⟨c, hc, h⟩
    obtain ⟨c, _, hc⟩ := this
    exact c.sound hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hbound hAdt hqs hqp htot hpl hfr hcl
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
def freeChecks [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : Inox.Rules.ResultChecks :=
  ((freeSigs r).zip (freeBodies R r L)).filterMap fun (s, b) =>
    if !s.app && !s.fail && !L.answers s.name && !(Inox.Bridge.splitRefs b).1.isEmpty then
      some (s, (Inox.Bridge.splitRefs b).1)
    else none

/-- The typings of the constants of `chosenOf`, at the types of the input whose values the values of their types of
the query are all lowerings of (`Link.freeElem`): the script gives the counterexamples of quantifiers none. -/
def chosenRefs (R : InputRead) (r : TermSteps) (L : Link) : List Inox.TypedTerms.TRef :=
  let D := dataOf r
  let c := chosenOf R r L
  if c.isEmpty then [] else
  let ns := Inox.TypedTerms.plainNames (L.refinements R) D
  let Us := (L.qe.map (·.1) ++ (L.tys.map (·.2.2)).filter fun T => !L.qe.any fun q => Inox.Lowered.tyEq 100 q.1 T).filterMap fun T =>
    match L.freeElem R r T with
    | some (T', k) => if fieldDataN ns D && fieldTyN ns T' && bindsTy D T' then some (T, T', k) else none
    | none => none
  c.flatMap fun (x, A) => Us.filterMap fun (T, T', k) =>
    if Inox.Lowered.tyEq 100 A T' then some ⟨[], [], .UConst (nm x) (trT D T'), k, T, T'⟩ else none

/-- The typings of `chosenRefs` hold. -/
theorem chosenRefs_ok [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) (hsrc : sourceCheck r = true)
    (hL : LinkTruth O R r L G) {M : SmtModel}
    (hc : ∀ x T, (x, T) ∈ chosenOf R r L →
      ∃ v, __smtx_model_eval M (.UConst (nm x) (trT (dataOf r) T)) = trV (dataOf r) v ∧ HasV (dataOf r) v T) :
    Inox.TypedTerms.RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (chosenRefs R r L) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  intro t ht
  unfold chosenRefs at ht
  dsimp only at ht
  split at ht
  · cases ht
  obtain ⟨⟨x, A⟩, hx, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨T, T', k⟩, hT, ht⟩ := List.mem_filterMap.mp ht
  obtain ⟨hA, ht⟩ := Option.ite_none_right_eq_some.mp ht
  cases Inox.Lowered.tyEq_eq _ _ _ hA
  cases ht
  obtain ⟨T0, -, hT⟩ := List.mem_filterMap.mp hT
  split at hT
  swap
  · cases hT
  next T1 k1 hf =>
  obtain ⟨hb, he⟩ := Option.ite_none_right_eq_some.mp hT
  cases he
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨hns, hT1⟩, hb⟩ := hb
  have hFT := Inox.Rules.bindsTy_frag hFo hb
  obtain ⟨u, hu, huT⟩ := hc x _ hx
  obtain ⟨w, hwe, hwT, hwn⟩ := Inox.Bridge.nodupTwin hD huT
  obtain ⟨v, hv, hvk⟩ := hL.free _ _ _ hf (.Env [] []) w
    (Inox.TypedTerms.typed_plainOn hO hTW hD hns (progData_programWithR _ _ _ _ _)
      Inox.TypedTerms.plainOn_programWithR _ _ _ _ (Nat.lt_succ_self _) hT1 hFT hwT hwn)
  exact ⟨[], trivial, v, w, hu.trans hwe.symm, hwT, ⟨hv, Inox.Lowered.vk_all hvk⟩, hvk⟩

/-- The typings of terms that the typings of the query start from, besides those of its variables: those of its lambdas
(`lamRefs`), and those of the counterexamples that the steps choose (`chosenRefs`). -/
def givenRefs [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List Inox.TypedTerms.TRef :=
  lamRefs R r L ++ chosenRefs R r L

theorem givenRefs_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    givenRefs { R with interps := is } r L = givenRefs R r L := by
  simp only [givenRefs, lamRefs_interps]
  rfl

/-- The applications of codes have values (`AppsValued`), and the symbols of `Inox.Rules.valAt` tell those of the
types of `quantSorts`. -/
class GivenVals [Inox.Bridge.FunTyping] (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (M : SmtModel) : Prop
    extends AppsValued O R r L M where
  vals : ∀ T ∈ Inox.Rules.valTys (dataOf r) (quantSorts r), FragTy (dataOf r) T →
    Inox.Rules.ValsAt O (linkProgram R r L) (dataOf r) T M

/-- The typings of the terms of the query (`typedAll`), where the calls of `J` have values under their
guards. -/
def typedWith [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List (List SmtTerm × Inox.TypedTerms.TRef) :=
  typedAll R r L J (codeFailTerms r L (linkVals R r L J) ((lamTab R r L).run.map (·.code)))
    (givenRefs R r L) [] [] (defClauses r J)

/-- Whether a call of `J` is `c`, under a guard that says no more than that none of the conditions `G`
holds. -/
def knownUnder (J : List (SmtTerm × SmtTerm)) (G : List SmtTerm) (c : SmtTerm) : Bool :=
  let N := SmtTerm.Boolean true :: G.map Inox.Rules.negOf
  J.any fun q => decide (q.2 = c) && (Inox.TypedTerms.andParts q.1).all N.contains

/-- Whether `J` has the call `c` under so many guards that another one isn't worth its equations, which are
as many as the guards of the calls that it goes through, multiplied. -/
def oftenKnown (J : List (SmtTerm × SmtTerm)) (G : List SmtTerm) (c : SmtTerm) : Bool :=
  !G.isEmpty && decide (4 ≤ (J.filter fun q => decide (q.2 = c)).length)

/-- `Q`, without the calls that are also there under some of their conditions only, or twice under fewer
ones. -/
def leastCalls (Q : List (List SmtTerm × SmtTerm)) : List (List SmtTerm × SmtTerm) :=
  Q.filter fun (G, c) =>
    let Q' := Q.filter fun (G', c') => decide (G'.length < G.length) && decide (c' = c)
    decide (Q'.length < 2) && !Q'.any fun (G', _) => G'.all G.contains

/-- The calls, other than those of `J`, that the predicates of the typings of the terms go through
(`Inox.TypedTerms.leafCalls`): the applications of function values, and the calls of the functions with
equations. They have values where the terms are typed, as the predicates hold there. With them, the calls
of the refinements of the parameters of the applications and of the calls of `J`, where the predicates
have Boolean values at the arguments (`Inox.Joined.domCalls`, `Inox.Joined.contractArgCalls`). -/
def typedCalls [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let es := funEqs r
  let pr := Inox.TypedTerms.linkPredCalls R r L
  let gs := Inox.TypedTerms.dropRefuted (typedWith R r L J)
  let Bs := appBuild R r L (linkVals R r L J) (typedWith R r L J) []
  let Q := ((Inox.TypedTerms.leafCalls R.sorts pr gs ++
      (domCalls R r L Bs (givenRefs R r L) pr gs (appTermsOf D S J) ++
        contractArgCalls R r L Bs (givenRefs R r L) pr J)).filter fun (G, c) =>
      (appCallIn R L D S c || (defEqIn es D c).isSome) &&
        !oftenKnown J G c && !knownUnder J G c).eraseDups
  (leastCalls Q).map fun (G, c) => (Inox.Rules.guardOf G, c)

/-- The lambdas whose applications have values where their bodies do: those of closures, `clo`, those
of the closures at arguments of `CodeArgs`, `cloAt`, and those that the numbers of the link name, `num`
and `numAt`. -/
structure ValueLams where
  clo : List Inox.Rules.LamCode
  cloAt : List Inox.Rules.LamCode
  num : List Inox.Rules.LamCode
  numAt : List Inox.Rules.LamCode

/-- All of the lambdas. -/
def ValueLams.all (q : ValueLams) : List Inox.Rules.LamCode := q.clo ++ q.cloAt ++ q.num ++ q.numAt

/-- The lambdas of the query whose applications have values where their bodies do. -/
def valueLams (R : InputRead) (r : TermSteps) (L : Link) : ValueLams where
  clo := (lamTab R r L).fail
  cloAt := lamFailsAt R r L
  num := lamCodeFailsOf true R r L
  numAt := lamCodeFailsAt R r L

/-- The calls of the lambdas of `qs`, of some only at arguments of `CodeArgs`, at the arguments of the calls
`C`, and those of `CA` that are applications which don't fail or whose bodies don't, each with a guard where it has a value,
given that those of `J` have some where their guards hold. -/
def callValues [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (qs : ValueLams)
    (C CA : List SmtTerm) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let qg := qs.clo ++ qs.cloAt
  let D := dataOf r
  let S := sigsR r
  let p := Inox.Rules.pathsI r
  let Rs := callResp R r L
  Inox.Rules.lamValues p D S Γ (·.app) qg qs.clo (fun _ _ => [[]]) J Rs C ++
    (Inox.Rules.lamValues p D S Γ (!·.prop) qg qs.num (fun _ _ => [[]]) J Rs C ++
    ((if qs.cloAt.isEmpty && qs.numAt.isEmpty then [] else
      let V := linkVals R r L J
      let gs := typedWith R r L J
      Inox.Rules.lamValues p D S Γ (·.app) qg qs.cloAt
        (fun q us => codeArgsAt R r L V gs (lamDisp L q) (q.lamPars.map Prod.snd) us) J Rs C ++
      Inox.Rules.lamValues p D S Γ (!·.prop) qg qs.numAt
        (fun q us => codeArgsAt R r L V gs (sigOf q.eq).name (q.lamPars.map Prod.snd) us) J Rs C) ++
    (Inox.Rules.appValues D S Γ qg J CA ++ Inox.Rules.bodyValues D S Γ qg (codeFailTab R r L).call J CA)))

/-- The calls `J`, whose values the steps give, with those that need no step: those of `totalK`, the
applications of lambdas at the arguments of the calls `C` whose bodies have values with them
(`Inox.Rules.lamValues`), of some only at arguments of `CodeArgs`, the calls of `CA` that
are applications or calls which don't fail (`Inox.Rules.appValues`, `Inox.Rules.bodyValues`), and those that the predicates of the
typings go through (`typedCalls`), `n` times over. -/
def valuesIter [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (qs : ValueLams)
    (C CA : List SmtTerm) : Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, J => J
  | n + 1, J =>
    let J' := J ++ totalK R r L (givenRefs R r L) J
    let B := (callValues R r L qs C CA J').withoutP J' ++ typedCalls R r L J'
    if B.isEmpty then J' else valuesIter R r L qs C CA n (J' ++ B)

/-- `valuesIter`, where `D`, `S`, `Γ`, `p`, `es`, `ls`, `cs` and `Rs` are what it reads of the query and
of the link at each depth, and the terms are typed once at each depth: one pass, which is done where it finds no
calls. -/
def valuesStep (R : InputRead) (r : TermSteps) (L : Link) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (p : Inox.Bridge.Paths) (es : List Equation) (ls : List Inox.TypedTerms.TRef)
    (cs : List SmtTerm) (Rs : List Id) (qs : ValueLams) (C CA : List SmtTerm) 
    (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) × Bool :=
  let J' := Inox.oneObject (J ++ totalK R r L ls J)
  let V := linkVals R r L J'
  let gs := typedAll R r L J' (codeFailTerms r L V cs) ls [] [] (defClauses r J')
  let qg := qs.clo ++ qs.cloAt
  let Bs := appBuild R r L V gs []
  let kt := linkKindTo R r L
  let B0 := Inox.Rules.lamValues p D S Γ (·.app) qg qs.clo (fun _ _ => [[]]) J' Rs C ++
    (Inox.Rules.lamValues p D S Γ (!·.prop) qg qs.num (fun _ _ => [[]]) J' Rs C ++
    ((if qs.cloAt.isEmpty && qs.numAt.isEmpty then [] else
      Inox.Rules.lamValues p D S Γ (·.app) qg qs.cloAt
        (fun q us => codeArgsOf Bs kt R L gs (lamDisp L q) (q.lamPars.map Prod.snd) us) J' Rs C ++
      Inox.Rules.lamValues p D S Γ (!·.prop) qg qs.numAt
        (fun q us => codeArgsOf Bs kt R L gs (sigOf q.eq).name (q.lamPars.map Prod.snd) us) J' Rs C) ++
    (Inox.Rules.appValues D S Γ qg J' CA ++ Inox.Rules.bodyValues D S Γ qg (codeFailTab R r L).call J' CA)))
  let pr := Inox.TypedTerms.linkPredCalls R r L
  let gs' := Inox.TypedTerms.dropRefuted gs
  let Q := ((Inox.TypedTerms.leafCalls R.sorts pr gs' ++
      (domCalls R r L Bs ls pr gs' (appTermsOf D S J') ++
        contractArgCalls R r L Bs ls pr J')).filter fun (G, c) =>
      (appCallIn R L D S c || (defEqIn es D c).isSome) &&
        !oftenKnown J' G c && !knownUnder J' G c).eraseDups
  let B := B0.withoutP J' ++ (leastCalls Q).map fun (G, c) => (Inox.Rules.guardOf G, c)
  if B.isEmpty then (J', true) else (J' ++ B, false)

/-- `valuesIter`, which reads the query and the link once. -/
def valuesIterOnce [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (qs : ValueLams)
    (C CA : List SmtTerm) (n : Nat) (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let S := sigsR r
  untilDone (valuesStep R r L (dataOf r) S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query)
    (Inox.Rules.pathsI r) (funEqs r) (givenRefs R r L) ((lamTab R r L).run.map (·.code)) (callResp R r L)
    qs C CA) n J

omit [ByResults] in
@[csimp] theorem valuesIter_eq_once : @valuesIter = @valuesIterOnce := by
  funext _ _ R r L qs C CA n J
  induction n generalizing J with
  | zero => rfl
  | succ n ih =>
    simp only [valuesIter, ih]
    simp only [valuesIterOnce]
    refine Eq.trans ?_ (untilDone_step (by simp only [valuesStep, Inox.oneObject_eq]; rfl)).symm
    rfl

/-- The applications of the two function values of the witness `w` to its arguments, which have values where
the two exist and differ. -/
def witCallsAt (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (w : Inox.Bridge.WitT) :
    List (SmtTerm × SmtTerm) :=
  let F := SmtTerm.UConst (nm w.app.name) (w.app.toDef D).ty
  let us := w.ws.map (gconst D)
  let a := sideT D S Γ w.ty w.a
  let b := sideT D S Γ w.ty w.b
  let d : SmtTerm := .not (.eq a b)
  let g := sideT D S Γ .BooleanType (witGuard D w)
  let g : SmtTerm := if g = .Boolean true then d else .and g d
  [(g, spine F (a :: us)), (g, spine F (b :: us))]

/-- The applications of `witCallsAt` have values where their guards hold, for a witness (`WitVT`). -/
theorem inv_witCallsAt [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hwf : model_wf M)
    (hA : Agrees G O P D S Γ env M) {w : Inox.Bridge.WitT} (hs : Inox.Bridge.WitTSpec D S Γ w)
    (h : Inox.Bridge.WitVT G O P D env true w) :
    Inox.Bridge.Inv G O P D S M (witCallsAt D S Γ w) := by
  obtain ⟨n0, bg, hbg, h⟩ := h
  have hg := (sideT_eval hO hty hS hF hP hE hwf hA hs.g hbg).1
  have key : __smtx_model_eval M (let g := sideT D S Γ .BooleanType (witGuard D w)
        let d : SmtTerm := .not (.eq (sideT D S Γ w.ty w.a) (sideT D S Γ w.ty w.b))
        if g = .Boolean true then d else .and g d) = SmtValue.Boolean true →
      bg = true ∧ ∀ ca cb, __smtx_model_eval M (sideT D S Γ w.ty w.a) = trV D ca →
        __smtx_model_eval M (sideT D S Γ w.ty w.b) = trV D cb → trV D ca ≠ trV D cb := by
    intro hk
    have hd : ∀ ca cb, __smtx_model_eval M (sideT D S Γ w.ty w.a) = trV D ca →
        __smtx_model_eval M (sideT D S Γ w.ty w.b) = trV D cb →
        __smtx_model_eval M (.not (.eq (sideT D S Γ w.ty w.a) (sideT D S Γ w.ty w.b))) =
          .Boolean (!decide (trV D ca = trV D cb)) := by
      intro ca cb ha hb
      simp only [__smtx_model_eval, ha, hb, eval_eq_trV', __smtx_model_eval_not, native_not]
    simp only at hk
    split at hk
    · next hgt =>
      rw [hgt] at hg
      simp only [__smtx_model_eval, trV, SmtValue.Boolean.injEq] at hg
      refine ⟨hg.symm, fun ca cb ha hb => ?_⟩
      rw [hd ca cb ha hb] at hk
      simpa using hk
    · have hand := hk
      simp only [__smtx_model_eval, hg, trV] at hand
      cases bg
      · exfalso; revert hand
        cases __smtx_model_eval_not (__smtx_model_eval_eq (__smtx_model_eval M (sideT D S Γ w.ty w.a))
          (__smtx_model_eval M (sideT D S Γ w.ty w.b))) <;> simp [__smtx_model_eval_and, native_and]
      · refine ⟨rfl, fun ca cb ha hb => ?_⟩
        have := hd ca cb ha hb
        simp only [__smtx_model_eval] at this
        rw [this] at hand
        simpa [__smtx_model_eval_and, native_and] using hand
  have main : ∀ g, g ∈ (witCallsAt D S Γ w).map Prod.fst → __smtx_model_eval M g = .Boolean true →
      ∀ q ∈ witCallsAt D S Γ w, Inox.Bridge.Called G O P D S M q.2 := by
    intro g hgm hgt q hq
    have hgt := key (by
      simp only [witCallsAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hgm
      rw [← hgm]; exact hgt)
    obtain ⟨f, ca, cb, cs, hca, hcb, hcs, himp⟩ := h hgt.1
    obtain ⟨hcs1, hcs2⟩ := gconsts_eval (Γ := Γ) (env := env) (D := D) (M := M)
      (fun q c hq hc => ⟨hA.2.1 q.1 q.2 hq c hc, hE q.1 q.2 hq c hc⟩) hs.ws hcs
    obtain ⟨ha1, ha2⟩ := sideT_eval hO hty hS hF hP hE hwf hA hs.a hca
    obtain ⟨hb1, hb2⟩ := sideT_eval hO hty hS hF hP hE hwf hA hs.b hcb
    obtain ⟨n, x, m, y, hx, hy, -⟩ := (himp (hgt.2 ca cb ha1 hb1)).2 rfl
    simp only [witCallsAt, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨w.app, hs.app, _, ca :: cs, rfl, by simp only [List.map_cons, ha1, hcs1],
        by rw [hs.tys]; exact .cons ha2 hcs2, n, x, hx⟩
    · exact ⟨w.app, hs.app, _, cb :: cs, rfl, by simp only [List.map_cons, hb1, hcs1],
        by rw [hs.tys]; exact .cons hb2 hcs2, m, y, hy⟩
  exact fun q hq hv => main q.1 (List.mem_map_of_mem hq) hv q hq

/-- `witCallsAt` of the witnesses whose clause says that the values at the arguments differ
(`witTClauses`). -/
def witCalls (R : InputRead) (r : TermSteps) (L : Link) : List (SmtTerm × SmtTerm) :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  ((Inox.Bridge.witTsOf r D S Γ).filter (witTOk R r L true)).flatMap (witCallsAt D S Γ)

theorem witCalls_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witCalls { R with interps := is } r L = witCalls R r L := by
  have h : witTOk { R with interps := is } r L true = witTOk R r L true :=
    congrFun (witTOk_interps R is r L) true
  simp only [witCalls, h]

/-- The functions whose calls may have no value, of those that the bodies of the universal quantifiers that
the query assumes call (`condAlls`): an instance says nothing where its body has no value, so the facts
about it ask which of these calls have one. -/
def quantHeads (r : TermSteps) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let hs := ((queryEv r).flatMap condAlls).flatMap fun a =>
    (appTerms (tr D S (a.ps ++ Γ) a.body)).map smtHead
  if hs.isEmpty then [] else
    ((S.filter fun s => !s.safe && !s.app && !s.prop).map fun s => .UConst (nm s.name) (s.toDef D).ty).filter
      hs.contains

/-- The calls that have values where their guards hold: those that the steps
and the bodies of the lambdas give (`Inox.Rules.callsI`, `Inox.Rules.lamCalls`), the applications and the calls of
the functions of `quantHeads` that the clauses of the steps and the facts only name (`Inox.Rules.stepCalls`), those
that lift lambdas (`liftCalls`), those at the arguments where function values differ (`witCalls`), and those that
need no step (`valuesIter`). -/
def valuesOf [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List (SmtTerm × SmtTerm) :=
  let qs := valueLams R r L
  let J0 := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) (lamTab R r L).run
    (Inox.Rules.callsI r)
  let C := if qs.all.isEmpty then [] else
    (let D := dataOf r
    (Inox.Rules.clauseCalls r fun c => qs.all.any fun q => decide (smtHead c = q.head D)).map
      Prod.snd).uniqT
  let D := dataOf r
  let S := sigsR r
  let CA := if S.any (·.fail) || !(failPairsOf S L.nf).isEmpty then
    let B := (codeFailTab R r L).bodies
    ((Inox.Rules.clauseCalls r fun c => S.any fun s => (s.app || B.any (·.1.name == s.name)) &&
      decide (smtHead c = .UConst (nm s.name) (s.toDef D).ty)).map Prod.snd).uniqT else []
  let hs := quantHeads r
  valuesIter R r L qs C CA 4
    ((J0 ++ Inox.Rules.stepCalls r (fun c => appCallIn R L D S c || hs.contains (smtHead c)) J0) ++
      (Inox.Rules.settledCalls (Inox.Rules.pathsI r) (liftCalls R r L) ++ witCalls R r L))

theorem typedWith_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedWith { R with interps := is } r L J = typedWith R r L J := by
  simp only [typedWith, linkVals_interps, givenRefs_interps, lamTab_interps, typedAll_interps]

theorem typedCalls_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    typedCalls { R with interps := is } r L J = typedCalls R r L J := by
  simp only [typedCalls, typedWith_interps, Inox.TypedTerms.linkPredCalls_interps, linkVals_interps,
    givenRefs_interps, appBuild_interps, domCalls_interps, contractArgCalls_interps]
  rfl

theorem callValues_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (qs : ValueLams) (C CA : List SmtTerm) (J : List (SmtTerm × SmtTerm)) :
    callValues { R with interps := is } r L qs C CA J = callValues R r L qs C CA J := by
  simp only [callValues, linkVals_interps, typedWith_interps, callResp_interps, codeArgsAt_interps, codeFailTab_interps]

theorem valuesIter_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (qs : ValueLams) (C CA : List SmtTerm) :
    ∀ n J, valuesIter { R with interps := is } r L qs C CA n J = valuesIter R r L qs C CA n J
  | 0, _ => rfl
  | n + 1, J => by
    simp only [valuesIter, totalK_interps, callValues_interps, givenRefs_interps, typedCalls_interps,
      valuesIter_interps R is r L qs C CA n]

theorem codeFailTab_bodies_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    (codeFailTab { R with interps := is } r L).bodies = (codeFailTab R r L).bodies := by
  change _ ++ freeFailBodies _ r L = _ ++ freeFailBodies _ r L
  unfold freeFailBodies
  rw [show freeBodies { R with interps := is } r L = freeBodies R r L from fb_interps ..]

theorem valuesOf_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    valuesOf { R with interps := is } r L = valuesOf R r L := by
  simp only [valuesOf, valuesIter_interps, valueLams, lamTab_interps, liftCalls_interps, witCalls_interps, lamFailsAt_interps,
    lamCodeFailsOf_interps, lamCodeFailsAt_interps, codeFailTab_bodies_interps]
  rfl

/-- The calls of `valuesIter` have values where their guards hold, where those that `totalK`,
`callValues` and `typedCalls` add to ones that do have some. -/
theorem inv_valuesIter [TypedLams] {R : InputRead} {r : TermSteps} {L : Link} {qs : ValueLams}
    {C CA : List SmtTerm} {Good : List (SmtTerm × SmtTerm) → Prop}
    (hK : ∀ J, Good J → Good (J ++ totalK R r L (givenRefs R r L) J))
    (hL : ∀ J, Good J → ∀ p, Good (J ++ (callValues R r L qs C CA J).filter p))
    (hT : ∀ J J', Good J → Good J' → Good (J' ++ typedCalls R r L J)) :
    ∀ n J, Good J → Good (valuesIter R r L qs C CA n J)
  | 0, _, h => h
  | n + 1, J, h => by
    simp only [valuesIter]
    split
    · exact hK J h
    · rw [← List.append_assoc]
      exact inv_valuesIter hK hL hT n _ (hT _ _ (hK J h) (hL _ (hK J h) _))

/-- The calls of `typedCalls` have values where their guards hold and the typings do. -/
theorem inv_typedCalls [TypedLams] [FunTyping] {G : Graph} [G.Reads] [G.Unfolds] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L] [KeepsAdmitted O R.program]
    [InterpsOk O R] (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hsrc : sourceCheck r = true) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (hit : R.InterpsTyped O) {J : List (SmtTerm × SmtTerm)}
    (hvals : Inox.TypedTerms.ValsOk (dataOf r) M (linkVals R r L J).vals)
    (hk : Inox.TypedTerms.RefsHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (givenRefs R r L))
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J)
    (hgs : Inox.TypedTerms.GHold (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
      (typedWith R r L J)) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (typedCalls R r L J) := by
  intro q hq hg
  obtain ⟨⟨Gs, c⟩, hm, rfl⟩ := List.mem_map.mp hq
  have hm := (List.mem_filter.mp (List.mem_eraseDups.mp (List.mem_filter.mp hm).1)).1
  have hgs' := Inox.TypedTerms.dropRefuted_ok hty hw hgs
  have h : Inox.TypedTerms.CalledUnder G O (linkProgram R r L) (dataOf r) (sigsR r) M (Gs, c) :=
    (List.mem_append.mp hm).elim
      (Inox.TypedTerms.leafCalls_ok hO hTW codesT_plain.repTyped
        (Inox.TypedTerms.linkPredCalls_ok hO hRsp hTW hty hsrc hP hL hM hw) hgs' _)
      (domCalls_ok hO hRsp hTW hty hsrc hP hG hL hM hw hit hvals hgs hgs' hk hJ _)
  exact h.resolve_left
      fun ⟨g, hgm, hgt⟩ => Inox.Rules.guardOf_sound hg g hgm hgt

/-- What the conclusions of the typings of the query read (`appBuild`), with the calls that have values
(`valuesOf`), the applications of codes that have none, and the lambdas. -/
def typsC [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.BuildSig :=
  let J := valuesOf R r L
  appBuild R r L (linkVals R r L J) (typedWith R r L J) (appTermsOf (dataOf r) (sigsR r) J)

theorem typsC_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typsC { R with interps := is } r L = typsC R r L := by
  simp only [typsC, valuesOf_interps, linkVals_interps, typedWith_interps, appBuild_interps]

/-- `callFacts`, which reads the arguments of a call only where there is something to say of it. -/
def callFactsQuick (D : List Data) (S : List Sig) (es : List Inox.Rules.FnDef) (eqs : Bool) (q : SmtTerm × SmtTerm) :
    List SmtTerm :=
  if !eqs && es.all (·.refs.isEmpty) then [] else
  match es.find? fun e => decide (q.2 = spine (.UConst (nm e.sig.name) (e.sig.toDef D).ty)
      (smtArgs q.2)) with
  | some e => if !eqs && e.refs.isEmpty then [] else callFacts D S [e] eqs q
  | none => []

omit [ByResults] in
theorem callFactsQuick_eq (D : List Data) (S : List Sig) (es : List Inox.Rules.FnDef) (eqs : Bool) :
    callFacts D S es eqs = callFactsQuick D S es eqs := by
  funext q
  have hn : ∀ e : Inox.Rules.FnDef, (!eqs && e.refs.isEmpty) = true → callFacts D S [e] eqs q = [] := by
    intro e he
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at he
    unfold callFacts
    split
    · next hf =>
      obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some hf)
      simp [he.1, he.2]
    · rfl
  have ho : callFacts D S es eqs q = match es.find? fun e => decide (q.2 = spine
      (.UConst (nm e.sig.name) (e.sig.toDef D).ty) (smtArgs q.2)) with
      | some e => callFacts D S [e] eqs q
      | none => [] := by
    cases hf : es.find? fun e => decide (q.2 = spine
      (.UConst (nm e.sig.name) (e.sig.toDef D).ty) (smtArgs q.2)) with
    | none => simp only [callFacts, hf]
    | some e =>
      have he := List.find?_some hf
      simp only [callFacts, hf, List.find?_cons, he]
  have hm : callFacts D S es eqs q = match es.find? fun e => decide (q.2 = spine
      (.UConst (nm e.sig.name) (e.sig.toDef D).ty) (smtArgs q.2)) with
      | some e => if !eqs && e.refs.isEmpty then [] else callFacts D S [e] eqs q
      | none => [] := by
    rw [ho]
    split
    · split
      · next h => exact hn _ h
      · rfl
    · rfl
  unfold callFactsQuick
  split
  · next h =>
    rw [hm]
    simp only [Bool.and_eq_true] at h
    split
    · next e hf => rw [ite_eq_left (by simp [h.1, List.all_eq_true.mp h.2 e (List.mem_of_find?_eq_some hf)])]
    · rfl
  · exact hm

/-- `callEqsAt`, given the equations `E0` of the calls (`defClauses`), and which terms are values (`V`). -/
def callEqsOf (E0 : List SmtTerm) (V : Inox.TypedTerms.ValSig) (J : List (SmtTerm × SmtTerm)) (R : InputRead)
    (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let F := freeFns R r L
  let E := E0 ++ freeClauses F D S V J (callResp R r L) (J.map Prod.snd).uniqT
  E ++ (viaClauses (Inox.Rules.baseCtx r) E ++
    (J.flatMap (callFactsQuick D S (callDefs r F) false)).uniqT)

/-- The equations of the calls `J`, which have values, with the bodies of their functions (`defClauses`,
`freeClauses`), also for the names that the steps give to these (`viaClauses`), and the refinements of
the results of these calls (`callFacts`). -/
def callEqsAt (J : List (SmtTerm × SmtTerm)) (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let E := defClauses r J ++
    freeClauses (freeFns R r L) (dataOf r) (sigsR r) (linkVals R r L J) J (callResp R r L)
      (J.map Prod.snd).uniqT
  E ++ (viaClauses (Inox.Rules.baseCtx r) E ++
    (J.flatMap (callFacts (dataOf r) (sigsR r) (callDefs r (freeFns R r L)) false)).uniqT)

omit [ByResults] in
theorem callEqsOf_eq (J : List (SmtTerm × SmtTerm)) (R : InputRead) (r : TermSteps) (L : Link) :
    callEqsOf (defClauses r J) (linkVals R r L J) J R r L = callEqsAt J R r L := by
  simp only [callEqsOf, callEqsAt, callFactsQuick_eq]

/-- `callEqsAt` of the calls of `valuesOf`. -/
def callEqs [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  callEqsAt (valuesOf R r L) R r L

/-- The clauses of `C` that call a symbol at one of the terms `ks`. -/
def callsAt (C ks : List SmtTerm) : List SmtTerm :=
  C.filter fun c => (appTerms c).any fun
    | .Apply (.UConst _ _) z => ks.contains z
    | _ => false

/-- The equalities of the lambdas that the query names with the function values that they only apply (`etaClauses`), and
those of the lambdas that capture the values of applications that evaluation goes through by the calls `J`
(`capClauses`). -/
def lamsX (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  let ns := lamNames R r L
  etaClauses R r L ns ++ capClauses R r L (J ++ putDefCalls (tupCtors (dataOf r)) (freshDefs r) J) ns ns

/-- The results of the calls `J` that apply the lambdas `qs`, those that lift lambdas: the bodies at the arguments. -/
def ranBodies (r : TermSteps) (qs : List Inox.Rules.LamCode) (J : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  if qs.isEmpty then [] else
  let D := dataOf r
  let S := sigsR r
  let ds := freshDefs r
  (J.flatMap fun j => match smtArgs j.2 with
    | u :: us => qs.filterMap fun q =>
      if (decide (u = q.code) || ds.contains (u, q.code)) && decide (j.2 = spine (q.head D) (u :: us)) then
        some (substSmt (q.subst D us) (q.bodyT D S))
      else none
    | [] => []).uniqT

/-- What the tag checks know of the program of the link: its clauses about the typings of terms are those
that conclude them (`typsX`), and those that the typings of the terms of the query give
(`typedAppsX`). -/
def teOf [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : TagEnv :=
  let J := valuesOf R r L
  let A := typedAppsX R r L J (codeFailTerms r L (linkVals R r L J) ((lamTab R r L).run.map (·.code))) []
    (typedWith R r L J)
  let c := typsC R r L
  { plain := (L.refinements R).isEmpty, frees := freeChecks R r L,
    typs := fun ks => typsXD R r L c ks ++ callsAt A ks ++ symTypings R r L
      (c.known.filter fun g => decide (g.2.z ∈ ks)),
    alts := linkAlts R r L (linkVals R r L J), vals := J, resp := callResp R r L, call := (codeFailTab R r L).call,
    eqs := callEqs R r L,
    lams := lamsOf R r L J, caps := capsOf R r L,
    free := let Ts := sortTypings R r L; let Gs := guardTys R r L
      let Ga := Gs false; let Gv := Gs true
      fun zs => boundTypings R r L Ts (zs.map Prod.fst) ++ boundGuards R r L Ga Gv zs,
    sorts := Inox.Rules.valTys (dataOf r) (quantSorts r)
    chosen := chosenOf R r L }

/-- The body of a function without equations whose calls the graph doesn't answer has the checks that
`freeChecks` reads off it. -/
theorem checksOk_freeChecks_at [TypedLams] {G : Graph} {R : InputRead} {r : TermSteps} {L : Link}
    (hsrc : sourceCheck r = true) {s : Sig} {ws : List (Id × Expr)} (h : (s, ws) ∈ freeChecks R r L)
    (hAns : L.answers s.name = false → G s.name = none) : s ∈ sigsR r ∧
      ∃ body, Inox.Bridge.HasBodyW G (linkProgram R r L) s ws body := by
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
      (by simp [hA, hFl]) (hAns hans)
    refine ⟨List.mem_append_right _ (List.of_mem_zip hp).1, (Inox.Bridge.splitRefs b).2, hb.1, ?_⟩
    rw [Inox.Bridge.wrapRefs_splitRefs]
    exact hb.2
  · cases he

/-- The checks of `freeChecks` hold, where the graph answers no function that the link doesn't answer. -/
theorem checksOk_freeChecks [TypedLams] {G : Graph} {R : InputRead} {r : TermSteps} {L : Link}
    (hsrc : sourceCheck r = true) (hAns : ∀ g, L.answers g = false → G g = none) :
    Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) (freeChecks R r L) :=
  fun _ _ h => checksOk_freeChecks_at hsrc h (hAns _)

/-- The facts covered by `Inox.Rules.coveredITX`, `Inox.Rules.extraRulesB` (`Dispatched`,
`SameLambda`, `Witness`), N-ary/refined body instantiation (`Inox.Rules.bodyInstNI`), open-junction
completeness (`Inox.Rules.openJunctionB`), equality-aware enables (`Inox.Rules.enablesEqB`),
computable structural equality laws (`Inox.Rules.equalityI`), and path-sensitive ADT/refinement/
assumption/unreachable/root/uninterpreted-call rules (`Inox.Rules.factRulesWithB`, currently with
`invs := []`), and the rules about the lambdas of `T` (`Inox.Rules.lamFactsB`), at the
calls that have values (`TagEnv.vals`), with those about unfoldings under two guards
(`Inox.Rules.lamUnfoldD`). -/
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
  tagI r te t ||
  (dataCheck (dataOf r) && Inox.Rules.lamUnfoldD (Inox.Rules.pathsI r)
    (Inox.Extend.extend r.base r.fresh)
    (Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run te.vals)
    (dataOf r) (sigsR r) T.run t)

/-- The arguments where the query says that two function values differ (`Inox.Bridge.witTsOf`). -/
def diffArgs (r : TermSteps) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  (Inox.Bridge.witTsOf r D S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query)).flatMap fun w =>
    w.ws.map (gconst D)

/-- The clauses of the witnesses that the check of witnesses accepts (`witTOk`): that the values differ
where functions are total or the two always have values (`witClauseT`), and if functions are partial also with the functions of the failures of the
applications of codes (`witClauseP`). -/
def witTClauses (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let ps := failPairsOf S L.nf
  ((Inox.Bridge.witTsOf r D S Γ).filter (witTOk R r L false)).flatMap fun w =>
    (if R.total || witTOk R r L true w then [witClauseT D S Γ w] else []) ++
    if R.total then [] else (ps.filter (·.2.name == w.app.name)).map fun p => witClauseP D S Γ p.1 w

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
  let ks := (ws.map (·.t.z)).uniqT
  if ks.isEmpty then [] else holdersOf (scriptTerms r) 8 ks

/-- The arguments of the applications in the instances of the bodies of quantifiers that are of the
datatypes of the typing symbols or of the typing functions of the link: a quantifier over such a type
is guarded by the symbol or the function. -/
def guardedArgs (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  let Ts := (sigsR r).flatMap fun s =>
    if L.tys.any (·.1 == s.name) || L.typFns.any (·.2.1 == s.name) then s.params.map fun p => trT D p.2
    else []
  if Ts.isEmpty then [] else
  let ts := (r.facts.zip r.tags).flatMap fun (t, tag) =>
    if tag == some ("forall", "body") then Inox.Rules.groundsSmt [__eo_to_smt t] else []
  (ts.uniqT.flatMap smtArgs).uniqT.filter fun u => match __smtx_typeof u with
    | .Datatype n d => Ts.any fun T => decide (T = .Datatype n d)
    | _ => false

/-- The constants of the instances with a constant of a datatype to which the intended model gives the
value of a term of the query (`Inox.Rules.silents`). -/
def chosenArgs (r : TermSteps) : List SmtTerm :=
  let D := dataOf r
  let S := sigsR r
  let Q := (Inox.Rules.silents D S (varsOf r.tuples (fnVars r.tuples r.fns) S r.query) r).filterMap fun q =>
    match q with
    | ((s, .Datatype n d), some _) => some (SmtTerm.UConst s (.Datatype n d))
    | _ => none
  if Q.isEmpty then [] else
  (r.instances.flatMap fun (ds, cs) =>
    let us := (ds ++ cs).flatMap fun c => (subterms (__eo_to_smt c)).filter fun u => (asConst u).isSome
    if us.any Q.contains then us else []).uniqT

/-- The instances of the quantifiers that the query assumes (`altInstClauses`, `failInstClauses`) at the
function values of `witsOf`, and at the data that holds these (`witHolders`): such a function value is
of its type or the certificate names arguments where it isn't, and the first case needs the instance. The clauses `X` say what the applications to
these arguments are, and `cmpClauses` compares them. Also those at `guardedArgs`, whose typings may follow
from others, such as that of a list from those of its tail and of its head, and at the arguments of `diffArgs`, that the query of the input doesn't have, and those at `chosenArgs`, which
are of their types where the query says so of the terms whose values they have, also of the quantifiers
that the bodies of the functions of the calls assume (`bodyInstClauses`). -/
def witInsts [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) (X : List SmtTerm) : List SmtTerm :=
  let zs := witHolders r (witsOf R r L)
  let cs := chosenArgs r
  let ks := (zs ++ guardedArgs r L ++ diffArgs r ++ cs).uniqT
  if ks.isEmpty then [] else
  altInstClauses r (teOf R r L) ks ++ (failInstClauses r (teOf R r L) ks ++
    ((if cs.isEmpty then [] else bodyInstClauses r (teOf R r L) cs) ++ if zs.isEmpty then [] else cmpClauses X))

/-- The functions of a link are those of the link with a typing of the bindings of its input. -/
theorem qryFun_linked {G : Graph} {P : Program} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (h : ∃ Bs, L = Link.withInBs { L0 with ur := [] } Bs ∨ L = (L0.withRefs R r).withInBs Bs) (hF : Inox.Lowered.Defines G P (qryFun R r L0)) :
    Inox.Lowered.Defines G P (qryFun R r L) := by
  obtain ⟨_, rfl | rfl⟩ := h
  · rw [qryFun_inBs, qryFun_ur]; exact hF
  · rw [qryFun_inBs, qryFun_withRefs]; exact hF

/-- The clauses `X`, and that the terms of datatypes that they apply testers to are of one of the
constructors of these datatypes (`Inox.Bridge.exhaustClauses`). -/
def withCtors (r : TermSteps) (X : List SmtTerm) : List SmtTerm :=
  X ++ exhaustClauses (dataOf r) X

theorem withCtors_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {r : TermSteps}
    (hD : DataOk (dataOf r)) {X : List SmtTerm} (h : ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ∀ c ∈ withCtors r X, __smtx_model_eval M c = SmtValue.Boolean true := fun c hc =>
  (List.mem_append.mp hc).elim (h c) (eval_exhaustClauses hty hw hD X c)

/-- Whether the predicate `p` of a refinement of the Booleans by the variable `r` holds only where
`r` is `true`: `r` itself, or a conjunction whose first operand is `r`. -/
def forcesVar (r : Id) : Expr → Bool
  | .Variable x => x == r
  | .And (.Variable x :: _) => x == r
  | _ => false

private theorem lookup_interpretation_of_mem_typ : ∀ {is : List Interpretation} {f : Id}
    {tps : List Ty} {ps : List Id} {pts : List Ty} {rt : Ty} {b : Expr},
    Interpretation.Interpretation f tps ps pts rt b ∈ is →
      ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, _, _, h => by simp at h
  | .Interpretation g us _ _ _ _ :: is, f, tps, ps, pts, rt, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_of_mem_typ h

/-- A Boolean of which a predicate that `forcesVar` holds is `true`. -/
private theorem forcesVar_true {O : Oracle} (hO : O.Sound) (hTW : O.Answered)
    {P : Program} {env : Env} {r : Id} {p : Expr} {c : Bool}
    (hp : forcesVar r p = true) (hw : O.WFC (.holds P (env_bind env r (.BoolV c)) p))
    (hh : O.holds P (env_bind env r (.BoolV c)) p = true) : c = true := by
  rw [(hTW.so hO).holds _ _ _ hw] at hh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
  obtain ⟨fuel, w, he, hv⟩ := hh
  have hl : lookup_var (env_vars (env_bind env r (.BoolV c))) r = .Ok (.BoolV c) := by
    obtain ⟨tys, vars⟩ := env
    simp [env_bind, env_vars, lookup_var]
  cases p with
  | Variable x =>
    simp only [forcesVar, beq_iff_eq] at hp
    subst hp
    rw [eval] at he
    rw [hl] at he
    cases he
    simpa [value_holds] using hv
  | And es =>
    cases es with
    | nil => simp [forcesVar] at hp
    | cons e rest =>
      cases e with
      | Variable x =>
        simp only [forcesVar, beq_iff_eq] at hp
        subst hp
        cases c
        · exfalso
          rw [eval, eval_and] at he
          simp only [Inox.Semantics.eval_bool, eval, hl] at he
          cases he
          simp [value_holds] at hv
        · rfl
      | _ => simp [forcesVar] at hp
  | _ => simp [forcesVar] at hp

/-- Under total functions, the interpretation of an uninterpreted function of a dependent type
of integer parameters to Booleans refined by a predicate that `forcesVar` is `true` at every
list of integers. -/
private theorem interp_true_typ {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) (htot : R.total = true) {g : Id}
    {qs : List Param} {r : Id} {p' : Expr}
    (hg : (g, [], .PiType qs (.RefinementType r .BooleanType p')) ∈ R.unintTys)
    (hq : ∀ T ∈ param_types qs, T = .IntegerType) (hp' : forcesVar r p' = true)
    {vs : List Value}
    (hvs : List.Forall₂ (fun v T => T = .IntegerType ∧ ∃ i, v = .IntV i) vs (param_types qs))
    {i : Interpretation} (hl : lookup_interpretation R.interps g [] = .Ok i) :
    ∃ ps pts rt b, i = .Interpretation g [] ps pts rt b ∧ ∃ F bs, ¬ F ≤ 0 ∧
      bind_all ps vs = .Ok bs ∧
      eval O R.program true (F - 1) (.Env [] bs) b = .Ok (.BoolV true) := by
  obtain ⟨hmi, ps, pts, rt, b, rfl⟩ := lookup_interpretation_mem hl
  refine ⟨ps, pts, rt, b, rfl, ?_⟩
  have hft := hit.2.2 g [] _ hg [] ps pts rt b hmi rfl
  simp only [List.zip_nil_left, tyAt_nil] at hft
  obtain ⟨-, hty, hRR⟩ := hft
  have hqi : detTys (param_types qs) = true := by
    have : ∀ Ts : List Ty, (∀ T ∈ Ts, T = .IntegerType) → detTys Ts = true := by
      intro Ts hTs
      induction Ts with
      | nil => rfl
      | cons T Ts ih =>
        simp only [detTys, hTs T List.mem_cons_self]
        exact ih fun U hU => hTs U (List.mem_cons_of_mem _ hU)
    exact this _ hq
  have hterm : O.pi_terminates R.program (.Env [] [])
      (interpClosure (.PiType qs (.RefinementType r .BooleanType p')) ps b) qs = true := by
    have h := hty
    (rw [(hTW.toAnswered.so hO).has_type] at h <;> try twf)
    simp only [interpClosure, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact h.2.1.1
  have hfterm := fterm_of_pterm hO hTW hqi hterm
  have hd : O.DetC QEquiv.SQ (.function_terminates R.program (.Env [] [])
      (interpClosure (.PiType qs (.RefinementType r .BooleanType p')) ps b) (param_types qs)) true :=
    hTW.toAnswered.det hO hfterm
  have hr := hd.rhs hTW.toAnswered.consistentC
  have hht : O.have_types R.program (.Env [] []) vs (param_types qs) = true := by
    rw [Inox.Lowered.have_types_iff hO hTW.toAnswered]
    exact hvs.imp fun {_ _} ⟨hT, i, hv⟩ => by
      subst hT hv; exact (Inox.Lowered.has_type_prim hO hTW.toAnswered (.inl rfl)).mpr rfl
  obtain ⟨β, hβ⟩ := det_have_types_ib_any (O := O) (P := R.program) (env := .Env [] []) vs
    (fun T hT => by rw [hq T hT]; rfl)
  have hβt : β = true := by rw [← hO.det hβ]; exact hht
  subst hβt
  have hans : O.answer (.have_types R.program (.Env [] []) vs (param_types qs)) = true :=
    hTW.toAnswered.consistentC.2 _ _ (hTW.toAnswered.detC_of_det hβ)
  unfold InputRead.program at hr hans
  simp only [htot, ite_true] at hans
  simp only [htot, ite_true, Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hr
  rcases hr vs with h1 | ⟨fuel, res, ha⟩
  · rw [hans] at h1; cases h1
  rw [apply_with_answer'] at ha
  by_cases hpos : fuel ≤ 0
  · simp [interpClosure, apply, hpos] at ha
  cases hbs : bind_all ps vs with
  | Stuck => simp [interpClosure, apply, hpos, param_ids_interpParams, hbs] at ha
  | OutOfFuel => simp [interpClosure, apply, hpos, param_ids_interpParams, hbs] at ha
  | Ok bs =>
    have ha' : apply O (InputRead.program R) true fuel
        (interpClosure (.PiType qs (.RefinementType r .BooleanType p')) ps b) vs = .Ok res := by
      simpa [InputRead.program, htot] using ha
    have hbasic : (param_types qs).all basicTy = true :=
      List.all_eq_true.mpr fun T hT => by rw [hq T hT]; rfl
    have hargs : List.Forall₂ (ArgOf O R) vs (param_types qs) :=
      argOfs_prims hbasic (hvs.imp fun {_ _} ⟨hT, i, hv⟩ => by subst hT hv; exact .int i)
    obtain ⟨bs', hbs'⟩ := Inox.Typing.bind_all_of_length (param_ids qs) vs (by
      rw [hvs.length_eq, param_types_len, Inox.Simplified.param_ids_length])
    have ht := hRR (by simp only [InputRead.refinedAt, htot, Bool.true_or]) vs hargs fuel res ha' bs' hbs'
    obtain ⟨hbool, -⟩ := (Inox.Lowered.has_type_ref hO hTW.toAnswered).mp ht
    obtain ⟨⟨hw_hh, hh⟩, -⟩ := refHolds_of_has_type hO hTW.toAnswered _ ht
    have hpb := (Inox.Lowered.has_type_prim hO hTW.toAnswered (.inr (.inl rfl))).mp hbool
    cases res with
    | BoolV c =>
      have hc := forcesVar_true hO hTW.toAnswered hp' hw_hh hh
      subst hc
      refine ⟨fuel, bs, hpos, rfl, ?_⟩
      rw [← apply_interp hpos hbs]
      exact ha'
    | _ => simp at hpb

private theorem eval_list_vars_typ {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {tys : List TypeBinding} {bs : List Binding} : ∀ {xs : List Id} {vs : List Value},
      List.Forall₂ (fun x v => lookup_var bs x = .Ok v) xs vs →
      eval_list O P g fuel (.Env tys bs) (xs.map .Variable) = .Ok vs
  | [], [], .nil => by rw [eval_list.eq_def]; rfl
  | x :: xs, v :: vs, .cons h hr => by
    rw [List.map_cons, eval_list.eq_def]
    simp only
    rw [eval]
    simp only [env_vars, h, eval_list_vars_typ hr]

/-- Under total functions, a function whose body is the call of an uninterpreted function of
`interp_true_typ` on its parameters is `true` at every list of integers. -/
private theorem unint_call_true_typ {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) (htot : R.total = true)
    {f f' g : Id} {tparams xs : List Id} {pts : List Ty} {rt : Ty} {qs : List Param} {r : Id}
    {p' : Expr}
    (hfd : lookup_fun R.funs f =
      .Ok (.FunDef f' tparams xs pts rt (.UninterpretedCall g [] (xs.map .Variable))))
    (hnd : xs.Nodup) (hlen : xs.length = qs.length)
    (hg : (g, [], .PiType qs (.RefinementType r .BooleanType p')) ∈ R.unintTys)
    (hq : ∀ T ∈ param_types qs, T = .IntegerType) (hp' : forcesVar r p' = true)
    {vs : List Value}
    (hvs : List.Forall₂ (fun v T => T = .IntegerType ∧ ∃ i, v = .IntV i) vs (param_types qs))
    (tps : List Ty) (tenv : List TypeBinding) :
    ∃ F, call O R.program true F f tps tenv vs = .Ok (.BoolV true) := by
  obtain ⟨ps0, pts0, r0, b0, hmi⟩ := hit.2.1 g _ hg
  obtain ⟨i, hl⟩ := lookup_interpretation_of_mem_typ hmi
  obtain ⟨ps, pts', rt', b, rfl, F, bs, hpos, hbs, he⟩ :=
    interp_true_typ hO hTW hit htot hg hq hp' hvs hl
  obtain ⟨bs0, hbs0⟩ := Inox.Typing.bind_all_of_length xs vs (by
    rw [hvs.length_eq, param_types_len, hlen])
  have hargs := eval_list_vars_typ (O := O) (P := R.program) (g := true) (fuel := F)
    (tys := bind_types tparams tps tenv) (Inox.Lowered.bind_lookups hnd hbs0)
  refine ⟨F + 1, ?_⟩
  have h1 : ¬ F + 1 ≤ 0 := by omega
  rw [call]
  simp only [h1, dite_false, InputRead.program, hfd, hbs0, Int.add_sub_cancel]
  rw [eval]
  simp only [InputRead.program] at hargs hl he
  simp only [hargs, hpos, dite_false, env_types, hO.resolve_all, erase_all, hl, hbs]
  exact he

open Inox.Simplified (okB) in
/-- The value of a predicate of integer and Boolean literals, of the variable `y`, negations,
equalities and comparisons, where `y` is the integer `n`. -/
def pevalAt (y : Id) (n : Int) : Expr → Option Value
  | .IntegerLiteral i => some (.IntV i)
  | .BooleanLiteral b => some (.BoolV b)
  | .Variable x => if x = y then some (.IntV n) else none
  | .Not a => match pevalAt y n a with
    | some (.BoolV b) => some (.BoolV !b)
    | _ => none
  | .Equals a b => match pevalAt y n a, pevalAt y n b with
    | some (.IntV i), some (.IntV j) => some (.BoolV (decide (i = j)))
    | some (.BoolV i), some (.BoolV j) => some (.BoolV (decide (i = j)))
    | _, _ => none
  | .LessThan a b => (pevalAt y n a).bind fun u => (pevalAt y n b).bind fun w =>
      (okB (arith_lt u w)).map .BoolV
  | .GreaterThan a b => (pevalAt y n a).bind fun u => (pevalAt y n b).bind fun w =>
      (okB (arith_lt w u)).map .BoolV
  | .LessEquals a b => (pevalAt y n a).bind fun u => (pevalAt y n b).bind fun w =>
      (okB (arith_le u w)).map .BoolV
  | .GreaterEquals a b => (pevalAt y n a).bind fun u => (pevalAt y n b).bind fun w =>
      (okB (arith_le w u)).map .BoolV
  | _ => none

/-- Where `y` is the integer `n`, a predicate has the value that `pevalAt` gives it, at any
fuel. -/
private theorem eval_pevalAt {O : Oracle} (hO : O.Sound) {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {y : Id} {n : Int} (hy : lookup_var (env_vars env) y = .Ok (.IntV n))
    (e : Expr) : ∀ v, pevalAt y n e = some v → eval O P g fuel env e = .Ok v := by
  cases e with
  | IntegerLiteral i => intro v h; simp only [pevalAt, Option.some.injEq] at h; subst h; rw [eval]
  | BooleanLiteral b => intro v h; simp only [pevalAt, Option.some.injEq] at h; subst h; rw [eval]
  | Variable x =>
    intro v h
    simp only [pevalAt] at h
    split_ifs at h with hx
    cases h; subst hx; rw [eval]; exact hy
  | Not a =>
    intro v h
    simp only [pevalAt] at h
    split at h
    · next b hb =>
      cases h
      have ha := eval_pevalAt (P := P) (g := g) (fuel := fuel) hO hy a _ hb
      rw [eval, eval_bool.eq_def]
      simp only [ha]
    · cases h
  | Equals a b =>
    intro v h
    simp only [pevalAt] at h
    split at h
    · next i j ha hb =>
      cases h
      rw [eval]
      simp only [eval_pevalAt hO hy a _ ha, eval_pevalAt hO hy b _ hb, hO.value_eq]
      simp
    · next i j ha hb =>
      cases h
      rw [eval]
      simp only [eval_pevalAt hO hy a _ ha, eval_pevalAt hO hy b _ hb, hO.value_eq]
      simp
    · cases h
  | LessThan a b | GreaterThan a b | LessEquals a b | GreaterEquals a b =>
    intro v h
    simp only [pevalAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, w, hw, c, hc, rfl⟩ := h
    rw [eval]
    simp only [eval_pevalAt hO hy a _ hu, eval_pevalAt hO hy b _ hw]
    simp only [Inox.Simplified.okB] at hc
    split <;> simp_all
  | _ => intro v h; simp [pevalAt] at h

/-- Whether the expressions `es` are the variables `xs`. -/
def varsIs : List Id → List Expr → Bool
  | [], [] => true
  | x :: xs, .Variable z :: es => z == x && varsIs xs es
  | _, _ => false

private theorem varsIs_eq : ∀ {xs : List Id} {es : List Expr},
    varsIs xs es = true → es = xs.map .Variable
  | [], [], _ => rfl
  | x :: xs, .Variable z :: es, h => by
    simp only [varsIs, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, varsIs_eq h.2]; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [varsIs] at h
  | x :: xs, e :: es, h => by
    cases e with
    | Variable z =>
      simp only [varsIs, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, varsIs_eq h.2]; rfl
    | _ => simp [varsIs] at h

/-- Whether the call `p` is of a function whose body is the call of an uninterpreted function of
`unint_call_true_typ` on its parameters, at integers, under total functions. -/
def callTrueAt (R : InputRead) (y : Id) (n : Int) : Expr → Bool
  | .FunctionInvocation f _ args =>
    R.total && match lookup_fun R.funs f with
    | .Ok (.FunDef _ _ xs _ _ (.UninterpretedCall g [] gargs)) =>
      varsIs xs gargs && decide xs.Nodup &&
        args.all (fun a => match pevalAt y n a with | some (.IntV _) => true | _ => false) &&
        R.unintTys.any fun t => match t with
          | (g', [], .PiType qs (.RefinementType r .BooleanType p')) =>
            g' == g && xs.length == qs.length && args.length == qs.length &&
              (param_types qs).all (fun T => T matches .IntegerType) && forcesVar r p'
          | _ => false
    | _ => false
  | _ => false

/-- Whether the predicate `p` holds where `y` is the integer `n`: its partial evaluation is
`true`, or it is a call of `callTrueAt`. -/
def refTrueAt (R : InputRead) (y : Id) (n : Int) (p : Expr) : Bool :=
  (match pevalAt y n p with | some (.BoolV true) => true | _ => false) || callTrueAt R y n p

private theorem eval_list_pevalAt {O : Oracle} (hO : O.Sound) {P : Program} {g : Bool}
    {env : Env} {y : Id} {n : Int} (hy : lookup_var (env_vars env) y = .Ok (.IntV n)) :
    ∀ args : List Expr, (args.all fun a => match pevalAt y n a with
        | some (.IntV _) => true | _ => false) = true →
      ∃ vs, (∀ fuel, eval_list O P g fuel env args = .Ok vs) ∧ vs.length = args.length ∧
        ∀ v ∈ vs, ∃ i, v = .IntV i
  | [], _ => ⟨[], fun _ => by rw [eval_list.eq_def], rfl, by simp⟩
  | a :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, hvs, hl, hi⟩ := eval_list_pevalAt hO hy args h.2
    have ha := h.1
    split at ha
    · next i hpa =>
      refine ⟨.IntV i :: vs, ?_, by simp [hl], ?_⟩
      · intro fuel
        rw [eval_list.eq_def]
        dsimp only
        rw [eval_pevalAt (P := P) (g := g) (fuel := fuel) hO hy a _ hpa]
        dsimp only
        rw [hvs]
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨i, rfl⟩
        · exact hi v hv
    · cases ha

private theorem forall₂_ints : ∀ {vs : List Value} {Ts : List Ty}, vs.length = Ts.length →
    (∀ v ∈ vs, ∃ i, v = .IntV i) → (Ts.all fun T => T matches .IntegerType) = true →
    List.Forall₂ (fun v T => T = .IntegerType ∧ ∃ i, v = .IntV i) vs Ts
  | [], [], _, _, _ => .nil
  | v :: vs, T :: Ts, hl, hv, hT => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    refine .cons ⟨by cases T <;> simp_all, hv v List.mem_cons_self⟩
      (forall₂_ints (by simpa using hl) (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hT.2)
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl

/-- A predicate of `refTrueAt` holds where `y` is the integer `n`. -/
private theorem refTrueAt_holds {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {y : Id} {n : Int} {p : Expr}
    (h : refTrueAt R y n p = true) :
    O.holds R.program (env_bind (.Env [] []) y (.IntV n)) p = true := by
  have hy : lookup_var (env_vars (env_bind (.Env [] []) y (.IntV n))) y = .Ok (.IntV n) := by
    simp [env_bind, env_vars, lookup_var]
  simp only [refTrueAt, Bool.or_eq_true] at h
  rcases h with h | h
  · split at h
    · next hp =>
      exact hTW.toAnswered.holds_of_eval_true hO (fuel := 0) (eval_pevalAt hO hy p _ hp)
    · cases h
  · cases p with
    | FunctionInvocation f tps args =>
      simp only [callTrueAt, Bool.and_eq_true] at h
      obtain ⟨htot, h⟩ := h
      split at h
      · next f' tparams xs pts rt g gargs hfd =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
        obtain ⟨⟨⟨hvars, hnd⟩, hargs⟩, t, ht, hmt⟩ := h
        obtain rfl := varsIs_eq hvars
        split at hmt
        · next g' qs r p' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hmt
          obtain ⟨⟨⟨⟨rfl, hlx⟩, hla⟩, hqs⟩, hp'⟩ := hmt
          obtain ⟨vs, hvs, hl, hi⟩ := eval_list_pevalAt (P := R.program) (g := true)
            hO hy args hargs
          have hF := forall₂_ints (by rw [hl, hla, param_types_len]) hi hqs
          obtain ⟨F, hc⟩ := unint_call_true_typ hO hTW hit htot hfd hnd hlx ht
            (fun T hT => by
              have := List.all_eq_true.mp hqs T hT; cases T <;> simp_all) hp' hF tps
            (env_types (env_bind (.Env [] []) y (.IntV n)))
          refine hTW.toAnswered.holds_of_eval_true hO (fuel := F) ?_
          rw [eval]
          simp only [hvs F]
          exact hc
        · cases hmt
      · cases h
    | _ => simp [callTrueAt] at h

/-- Whether a chain of refinements of the integers holds of the integer `n`, each predicate as
`refTrueAt` decides it. -/
def intChainOk (R : InputRead) (n : Int) : Ty → Bool
  | .IntegerType => true
  | .RefinementType y U p => intChainOk R n U && refTrueAt R y n p
  | _ => false

private theorem chain_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {n : Int} :
    ∀ T, intChainOk R n T = true → O.has_type R.program (.Env [] []) (.IntV n) T = true
  | .IntegerType, _ => (Inox.Lowered.has_type_prim hO hTW.toAnswered (.inl rfl)).mpr rfl
  | .RefinementType y U p, h => by
    simp only [intChainOk, Bool.and_eq_true] at h
    exact (Inox.Lowered.has_type_ref hO hTW.toAnswered).mpr
      ⟨chain_has_type hO hTW hit U h.1, refTrueAt_holds hO hTW hit h.2⟩
  | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by simp [intChainOk] at h

/-- Whether the types are those of one integer parameter. -/
def oneInt : List Ty → Bool
  | [.IntegerType] => true
  | _ => false

/-- The kinds at which an integer is lowered to itself. -/
def intKind : Inox.Lowered.LK → Bool
  | .int | .prim | .any => true
  | _ => false

private theorem oneInt_eq : ∀ {Ts : List Ty}, oneInt Ts = true → Ts = [.IntegerType]
  | [.IntegerType], _ => rfl
  | [], h => by simp [oneInt] at h
  | A :: As, h => by
    cases As with
    | nil => cases A <;> simp_all [oneInt]
    | cons _ _ => cases A <;> simp_all [oneInt]

/-- The calls of the typing symbols of the instances of `typInsts`, `(=> g (=> (t n) B))` at an
integer literal `n`, where the type of `t` is a chain of refinements of the integers that hold of
`n` (`intChainOk`): clauses that hold in the intended model. -/
@[irreducible] def typInstX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let D := dataOf r
  (typInsts r).filterMap fun ψ => match ψ with
    | .Apply (.Apply (.UOp .imp) _) (.Apply (.Apply (.UOp .imp) tu) _) =>
      match __eo_to_smt tu with
      | .Apply (.UConst t _) (.Numeral n) =>
        match (sigsR r).find? (fun s => nm s.name == t) with
        | some s =>
          let c : SmtTerm := .Apply (.UConst (nm s.name) (s.toDef D).ty) (.Numeral n)
          match L.tys.find? (·.1 == s.name) with
          | some (_, k, T) =>
            if !s.prop && oneInt (s.params.map Prod.snd) && decide (__eo_to_smt tu = c) &&
                intKind k && intChainOk R n T then some c else none
          | none => none
        | none => none
      | _ => none
    | _ => none

theorem callTrueAt_interps (R : InputRead) (is : List Interpretation) (y : Id) (n : Int)
    (p : Expr) : callTrueAt { R with interps := is } y n p = callTrueAt R y n p := by
  cases p <;> rfl

theorem refTrueAt_interps (R : InputRead) (is : List Interpretation) (y : Id) (n : Int)
    (p : Expr) : refTrueAt { R with interps := is } y n p = refTrueAt R y n p := by
  simp only [refTrueAt, callTrueAt_interps]

theorem intChainOk_interps (R : InputRead) (is : List Interpretation) (n : Int) :
    ∀ T, intChainOk { R with interps := is } n T = intChainOk R n T
  | .RefinementType y U p => by
    simp only [intChainOk, intChainOk_interps R is n U, refTrueAt_interps]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _
  | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => rfl

theorem typInstX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typInstX { R with interps := is } r L = typInstX R r L := by
  unfold typInstX; simp only [intChainOk_interps]

theorem typInstX_hold [Inox.Bridge.FunTyping] [FunCodes] {O : Oracle} (hO : O.Sound)
    {R : InputRead} (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O)
    {r : TermSteps} {L : Link} {G : Graph} {P : Program}
    {opn : Id → Inox.Joined.Mng} {C : Ty → Inox.Lowered.Codes} {M : SmtModel}
    (hG : Inox.Rules.TysGraph opn G (dataOf r) O R.program (L.sig R).cmap C L.tys)
    (hcalls : CallsOk G O P (dataOf r) (sigsR r) 1 M) :
    ∀ c ∈ typInstX R r L, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  unfold typInstX at hc
  obtain ⟨ψ, -, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  · next tu _ =>
    split at hc
    · next t ty0 n _ =>
      split at hc
      · next s hs =>
        split at hc
        · next g0 k T hT =>
          simp only at hc
          split_ifs at hc with hok
          cases hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
          obtain ⟨⟨⟨⟨hprop, hps⟩, -⟩, hk⟩, hch⟩ := hok
          have hsS := List.mem_of_find?_eq_some hs
          have hB : s.params.map Prod.snd = [.IntegerType] := oneInt_eq hps
          refine Inox.Rules.typLitClause_hold hG hcalls hsS hprop hB hT
            ⟨k, Inox.Lowered.like_refl k, .IntV n, chain_has_type hO hTW hit T hch, ?_⟩
          cases k <;> simp [intKind] at hk
          · exact ⟨⟨n, rfl⟩, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨.IntV n, .leaf rfl, .prim rfl⟩
        · cases hc
      · cases hc
    · cases hc
  · cases hc

/-- The clauses that hold in the intended models of the query, whatever the facts: the typings of
instances over typing-symbol domains (`typInstX`), the typings of its
variables, of its lambdas and of the applications of function values that have values
(`typedAppsX`), also through the equations of the calls that have values, with the arguments where
function values aren't of their types and the elements
and the keys where sets and maps aren't, the equations of the
calls that have values under total functions (`callEqs`), the converses of those of the terms of the typing symbols
(`typsX`), what the failures of the applications of codes are (`codeFailClauses`), also at arguments
that are function values (`codeArgClauses`), the fields of the applications of constructors that the
script says terms equal to (`selClauses`), and what makes the
values of its variables and of its function values witnesses where the check of its witnesses accepts
them (`witOkF`, `witOkT`, `witTClauses`), the
values of the selections from constant maps (`constSelects`), that the targets of the `Enables` steps
hold only where a blocker does (`blockClauses`), the instances of the quantifiers of the query at
the function values that may not be of their types (`witInsts`), that the expressions of the query
have values (`noFailClauses`), and which of the lambdas that the query names are equal (`lamEqX`,
`lamEqCalls`), also with those that the applications of its lambdas create (`ranBodies`). The terms that they apply testers to are of one of the
constructors of their datatypes (`withCtors`). Each is also there with the names of the query in place of the functions
that lift lambdas (`withAlias`). Each is also there with the fields in
place of their selections from constructions (`withSel`). -/
def plainX [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let J := valuesOf R r L
  let V := linkVals R r L J
  let B := codeFailTerms r L V ((lamTab R r L).run.map (·.code))
  let ws := witsOf R r L
  let gs := typedAll R r L J B (givenRefs R r L) ws (collsOf R r L) (defClauses r J) (sameFns r J)
  let T := typedAppsX R r L J B ws gs
  let F := codeFailClauses R r L V J (lamTab R r L).run
  withSel <| withAlias (liftNames L) <| withCtors r <| typInstX R r L ++ (T ++
    (callEqs R r L ++
      (typsXD R r L (appBuild R r L V gs (appTermsOf (dataOf r) (sigsR r) J))
        ((symCalls r).flatMap smtArgs ++ witHolders r ws ++ guardedArgs r L).uniqT ++
        (F ++ (selClauses r ++ (witClausesW R r L ++ witTClauses R r L ++
          constSelects R r L V (r.facts.map __eo_to_smt)))))) ++
    (blockClauses (Inox.Rules.pathsI r) ++ (noFailClauses r (teOf R r L) ++
      (witInsts R r L (T ++ F) ++ (codeArgClauses R r L J gs ws ++ (dfltClauses R r L J gs ++ lamEqCalls r ((lamNames R r L).map (·.code)) (lamEqX R r L ++ (lamsX R r L J ++
        lamsOf R r L J (ranBodies r (lamTab R r L).run J)))))))))

/-- The clauses that hold in the intended models of `r` where the symbols that the query doesn't
constrain are read as false (`Inox.Rules.silentClauses`). -/
def silentX (r : TermSteps) : List SmtTerm :=
  Inox.Rules.silentClauses (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r

/-- The clauses that hold in the intended models: `plainX`, with the failures that the facts say can't occur, and
those that these go through, where they follow one level at a time (`Inox.Rules.failLevels`) from these clauses, the
steps, the calls that give values not failing (`callNoFailClauses`, and `codeNoFailClauses`, which are
there too), and the symbols that the query doesn't constrain being false (`silentX`), as those of the failures of
the calls that the solver didn't unfold are. The constants that name lambdas have their definitions
(`Inox.Rules.repClauses`). -/
def intendedX [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let X := plainX R r L
  let Fs := r.facts.map __eo_to_smt
  let E := (extend r.base r.fresh).map __eo_to_smt
  let C := codeNoFailClauses r L.nf
  X ++ (Inox.Rules.repClauses r ++ (C ++ Inox.Rules.failLevels Fs E (X ++ (C ++ (callNoFailClauses r ++ silentX r)))))

unseal Inox.Joined.Link.rtypSym in
theorem callEqs_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    callEqs { R with interps := is } r L = callEqs R r L := by
  simp only [callEqs, callEqsAt, valuesOf_interps, linkVals_interps]
  rfl

unseal Inox.Joined.Link.rtypSym in
theorem lamsOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) : lamsOf { R with interps := is } r L J = lamsOf R r L J := by
  funext C
  have hn : lamNamesIn { R with interps := is } r L C = lamNamesIn R r L C := by rw [lamNamesIn_interps]
  simp only [lamsOf, lamEqOf_interps, etaClauses_interps, capClauses_interps, hn, lamNames_interps]

theorem capsOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    capsOf { R with interps := is } r L = capsOf R r L := by
  funext ks
  simp only [capsOf, lamNames_interps]

unseal Inox.Joined.Link.rtypSym in
theorem teOf_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    teOf { R with interps := is } r L = teOf R r L := by
  unfold teOf
  simp only [refs_interps, typsC_interps, linkAlts_interps, valuesOf_interps,
    linkVals_interps, callEqs_interps, lamsOf_interps,
    lamTab_interps, typedWith_interps, typedAppsX_interps, capsOf_interps, guardTys_interps, boundGuards_interps]
  rfl

theorem intendedX_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    intendedX { R with interps := is } r L = intendedX R r L := by
  have hn : lamNames { R with interps := is } r L = lamNames R r L := lamNames_interps R is r L
  simp only [intendedX, plainX, lamsX, lamsOf_interps, hn, etaClauses_interps, capClauses_interps, typedAppsX_interps, typedAll_interps, codeArgClauses_interps, dfltClauses_interps, valuesOf_interps,
    linkVals_interps, typsXD_interps, appBuild_interps, witClausesW_interps, witTClauses, witTOk_interps, givenRefs_interps, witsOf_interps, collsOf_interps, lamTab_interps,
    codeFailClauses_interps, witInsts, teOf_interps, constSelects_interps, callEqs_interps, lamEqX_interps, typInstX_interps]

/-- What the failures of the applications of the lambdas of the query are, by the terms of the failures
of their bodies (`Inox.Rules.lamFailClauses`), and what their values are, by those of the bodies, where
the certificate unfolds them to other terms (`Inox.Rules.lamBodyClauses`). -/
def lamFailX [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let T := lamTab R r L
  let J := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run (teOf R r L).vals
  withCtors r (Inox.Rules.lamFailClauses r (Inox.Rules.pathsI r) J (dataOf r) (sigsR r) T.fail ++
    Inox.Rules.lamBodyClauses r (Inox.Rules.pathsI r) J (dataOf r) (sigsR r) T.run)

/-- Whether the steps of `r` are those of the certificate (`closedCheck`), about symbols that the
query doesn't have (`apart`), the intended model of these steps exists, its
counterexamples are ones (`cxsOk`), and each fact is covered in it (`coveredITExt`) or follows from the
clauses that hold in it, where the symbols that the query doesn't constrain are false (`silentX`), with
the bodies of the calls of predicates that hold or fail (`predX`), the Booleans that the predicates that
the query calls assume (`predAsmX`), the failures and the values of the applications of lambdas
(`lamFailX`), and the facts before it (`coverAll`). -/
def rulesCheck [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheckAny r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    cxsOk r &&
    coverAll r true (intendedX R r L ++ (silentX r ++ predX r (predTot R r L [])) ++ predAsmX r ++
        lamFailX R r L)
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
  tagI r te t ||
  (dataCheck k.D && Inox.Rules.lamUnfoldD k.p (Inox.Extend.extend r.base r.fresh) Jl k.D k.S T.run t)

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

/-- `coveredITExtWith` without what `coveredITExtLast` covers. The rules
that read all the paths for each fact (`factRulesWithB` and those of the steps) come after those that find it by
its tag (`TagCache.own`), and so do those that split on the atoms of the clauses (`CoverIT.coversFirst`)
and the checks of the other tags (`TagCache.all`). -/
def coveredITExtFirst (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (Ts : Inox.Rules.StepTab)
    (ids : List Id) (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) (tc : TagCache) : Bool :=
  tc.own r te t ||
  (Inox.Rules.bodyInstNIP k Rf typed t || Inox.Rules.enablesEqBC k r t) ||
  Inox.Rules.equalityIP k ids t ||
  Inox.Rules.lamFactsB r k.p Jl k.D k.S T t ||
  c.coversFast r t ||
  (Inox.Rules.dispatchedBM Ts k r t || Inox.Rules.sameLambdaBM Ts k r t) ||
  tc.all r te t ||
  c.coversFirst r t ||
  Inox.Rules.factRulesWithB r Rf typed [] t ||
  (dataCheck k.D && Inox.Rules.lamUnfoldD k.p (Inox.Extend.extend r.base r.fresh) Jl k.D k.S T.run t)

/-- What the check asks last: the chains of clauses with congruence, the choices of witnesses, which look for a
contradiction with each of the clauses, and the search through the definitions of the steps
(`openJunctionB`), whose questions differ in the guards on the way to them, so that it can take very long where
it finds nothing. -/
def coveredITExtLast (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (Ts : Inox.Rules.StepTab)
    (r : TermSteps) (t : Term) : Bool :=
  c.coversChain r t || (Inox.Rules.witnessBM Ts k r t || Inox.Rules.openJunctionB r t)

/-- `coveredITExtFirst` without `CoverIT.coversFirst`. -/
def coveredITExtRest (k : Inox.Rules.RuleCtx) (Ts : Inox.Rules.StepTab)
    (ids : List Id) (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) (tc : TagCache) : Bool :=
  tc.own r te t ||
  (Inox.Rules.bodyInstNIP k Rf typed t || Inox.Rules.enablesEqBC k r t) ||
  Inox.Rules.equalityIP k ids t ||
  Inox.Rules.lamFactsB r k.p Jl k.D k.S T t ||
  (Inox.Rules.dispatchedBM Ts k r t || Inox.Rules.sameLambdaBM Ts k r t) ||
  tc.all r te t ||
  Inox.Rules.factRulesWithB r Rf typed [] t ||
  (dataCheck k.D && Inox.Rules.lamUnfoldD k.p (Inox.Extend.extend r.base r.fresh) Jl k.D k.S T.run t)

theorem coversFirst_or_rest (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (Ts : Inox.Rules.StepTab)
    (ids : List Id) (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) (tc : TagCache) :
    (c.coversFirst r t || coveredITExtRest k Ts ids r Rf typed T Jl t te tc) =
      coveredITExtFirst c k Ts ids r Rf typed T Jl t te tc := by
  simp only [coveredITExtRest, coveredITExtFirst]
  rw [← c.coversFast_or r t]
  ac_rfl

theorem coveredITExtFirst_or (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx) (ids : List Id)
    (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (T : Inox.Rules.LamTab) (Jl : List (SmtTerm × SmtTerm)) (t : Term) (te : TagEnv) :
    (coveredITExtFirst c k (Inox.Rules.stepTab k.B k.F) ids r Rf typed T Jl t te (tagCache r te) ||
        coveredITExtLast c k (Inox.Rules.stepTab k.B k.F) r t) =
      coveredITExtWith c k ids r Rf typed T Jl t te := by
  simp only [coveredITExtFirst, coveredITExtLast, coveredITExtWith, Inox.Rules.CoverIT.covers_eq,
    Inox.Rules.extraRulesBP, Inox.Rules.dispatchedBM_eq, Inox.Rules.sameLambdaBM_eq,
    Inox.Rules.witnessBM_eq]
  rw [tagCache_all, ← tagCache_own r te t, ← c.coversFast_or r t]
  ac_rfl

theorem coveredITExtLast_quick (c : Inox.Rules.CoverIT) (k : Inox.Rules.RuleCtx)
    (Ts : Inox.Rules.StepTab) (r : TermSteps) (t : Term) :
    (c.coversQuick r t || coveredITExtLast c k Ts r t) = coveredITExtLast c k Ts r t := by
  rw [coveredITExtLast, ← Bool.or_assoc, Inox.Rules.CoverIT.coversQuick_or]

/-- `teOf`, given what `valuesOf` reads from the certificate, the lambdas `T` that the rules know, which terms are
values (`V`), and the equations `E0` of the calls (`defClauses`). -/
def teOfWith [TypedLams] (J : List (SmtTerm × SmtTerm)) (T : Inox.Rules.LamTab) (V : Inox.TypedTerms.ValSig) (E0 : List SmtTerm)
    (R : InputRead) (r : TermSteps) (L : Link) : TagEnv :=
  let B := codeFailTerms r L V (T.run.map (·.code))
  let gs := typedAll R r L J B (givenRefs R r L) [] [] E0
  let c := appBuild R r L V gs (appTermsOf (dataOf r) (sigsR r) J)
  let A := typedAppsX R r L J B [] gs
  { plain := (L.refinements R).isEmpty, frees := freeChecks R r L,
    typs := fun ks => typsXD R r L c ks ++ callsAt A ks ++ symTypings R r L
      (c.known.filter fun g => decide (g.2.z ∈ ks)),
    alts := linkAlts R r L V, vals := J, resp := callResp R r L, call := (codeFailTab R r L).call,
    eqs := callEqsOf E0 V J R r L,
    lams := let J' := callsPut r J; let T := Thunk.mk fun _ => sharedLams R r L (J'.map Prod.snd); fun C => lamsShared R r L J J' T.get C,
    caps := let Cs := Thunk.mk fun _ => capsTab R r L; fun ks => ((Cs.get.filter fun n => ks.contains n.1).flatMap (·.2)).uniqT,
    free := let Ts := sortTypings R r L; let Gs := guardTys R r L
      let Ga := Gs false; let Gv := Gs true
      fun zs => boundTypings R r L Ts (zs.map Prod.fst) ++ boundGuards R r L Ga Gv zs,
    sorts := Inox.Rules.valTys (dataOf r) (quantSorts r)
    chosen := chosenOf R r L }

/-- `plainX`, given what `valuesOf` and `teOf` read from the certificate, and what `teOfWith` is given. -/
def plainXWith [TypedLams] (J : List (SmtTerm × SmtTerm)) (te : TagEnv) (T : Inox.Rules.LamTab) (V : Inox.TypedTerms.ValSig)
    (E0 : List SmtTerm) (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let T := T.run
  let B := codeFailTerms r L V (T.map (·.code))
  let ws := witsOf R r L
  let zs := witHolders r ws
  let as := guardedArgs r L
  let cs := chosenArgs r
  let ks := (zs ++ as ++ diffArgs r ++ cs).uniqT
  let gs := typedAll R r L J B (givenRefs R r L) ws (collsOf R r L) E0 (sameFns r J)
  let A := typedAppsX R r L J B ws gs
  let F := codeFailClauses R r L V J T
  withSel <| withAlias (liftNames L) <| withCtors r <| typInstX R r L ++ (A ++
    (te.eqs ++
      (typsXD R r L (appBuild R r L V gs (appTermsOf (dataOf r) (sigsR r) J)) ((symCalls r).flatMap smtArgs ++ zs ++ as).uniqT ++
        (F ++ (selClauses r ++ (witClausesW R r L ++ witTClauses R r L ++
          constSelects R r L V (r.facts.map __eo_to_smt)))))) ++
    (blockClauses (Inox.Rules.pathsI r) ++ (noFailClauses r te ++
      ((if ks.isEmpty then [] else altInstClauses r te ks ++ (failInstClauses r te ks ++
          ((if cs.isEmpty then [] else bodyInstClauses r te cs) ++ if zs.isEmpty then [] else cmpClauses (A ++ F)))) ++
        (codeArgClauses R r L J gs ws ++ (dfltClauses R r L J gs ++ lamEqCalls r ((lamNames R r L).map (·.code)) (lamEqX R r L ++ (lamsX R r L J ++
          te.lams (ranBodies r T J)))))))))

/-- `intendedX`, given what `valuesOf` and `teOf` read from the certificate, and what `teOfWith` is given. -/
def intendedXWith [TypedLams] (J : List (SmtTerm × SmtTerm)) (te : TagEnv) (T : Inox.Rules.LamTab) (V : Inox.TypedTerms.ValSig)
    (E0 : List SmtTerm) (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let X := plainXWith J te T V E0 R r L
  let Fs := r.facts.map __eo_to_smt
  let E := (extend r.base r.fresh).map __eo_to_smt
  let C := codeNoFailClauses r L.nf
  X ++ (Inox.Rules.repClauses r ++ (C ++ Inox.Rules.failLevels Fs E (X ++ (C ++ (callNoFailClauses r ++ silentX r)))))

theorem teOfWith_eq [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) :
    teOfWith (valuesOf R r L) (lamTab R r L) (linkVals R r L (valuesOf R r L)) (defClauses r (valuesOf R r L))
      R r L = teOf R r L := by
  simp only [teOfWith, callEqsOf_eq, Thunk.get, lamsShared_eq, capsOf_eq]
  rfl

theorem intendedXWith_eq [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) :
    intendedXWith (valuesOf R r L) (teOf R r L) (lamTab R r L) (linkVals R r L (valuesOf R r L))
      (defClauses r (valuesOf R r L)) R r L = intendedX R r L := rfl

/-- What `k` makes of the clauses that hold in the intended models (`intendedX`, `silentX`, `predX`, `lamFailX`) and of the check
whether a rule covers a fact (`coveredITExt`), which read the certificate once rather than once for each fact,
split into what is asked first (`coveredITExtFirst`), next (`CoverIT.coversQuick`) and last
(`coveredITExtLast`). -/
def withCovered [TypedLams] {α : Type} (R : InputRead) (r : TermSteps) (L : Link)
    (k : List SmtTerm → (Term → Bool) → (Term → Bool) → (Term → Bool) → α) : α :=
  let Rf := L.refinements R
  let typed := L.fnT.isEmpty
  let J := Inox.oneObject (valuesOf R r L)
  let T := lamTab R r L
  let V := linkVals R r L J
  let E0 := defClauses r J
  let te := teOfWith J T V E0 R r L
  let X := intendedXWith J te T V E0 R r L
  let c := Inox.Rules.coverITX r Rf typed X
  let rc := Inox.Rules.ruleCtx r X
  let Ts := Inox.Rules.stepTab rc.B rc.F
  let ids := eqIdsOf r
  let tc := tagCache r te
  let Jl := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) T.run te.vals
  k (X ++ (silentX r ++ predX r (predTot R r L [])) ++ predAsmX r ++
      withCtors r (Inox.Rules.lamFailClauses r (Inox.Rules.pathsI r) Jl (dataOf r) (sigsR r) T.fail ++
        Inox.Rules.lamBodyClauses r (Inox.Rules.pathsI r) Jl (dataOf r) (sigsR r) T.run))
    (fun t => coveredITExtFirst c rc Ts ids r Rf typed T Jl t te tc) (c.coversQuick r)
    (coveredITExtLast c rc Ts r)

/-- `rulesCheck`, reading the certificate once rather than once for each fact. -/
def rulesCheckOnce [TypedLams] (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheckAny r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    cxsOk r && withCovered R r L (coverAllLast r true)

omit [ByResults] in
@[csimp] theorem rulesCheck_eq_once : @rulesCheck = @rulesCheckOnce := by
  funext _ _ R r L
  simp only [rulesCheck, rulesCheckOnce, withCovered, Inox.oneObject_eq, coverAllLast_eq, coveredITExtLast_quick,
    coveredITExtFirst_or, teOfWith_eq,
    intendedXWith_eq, coveredITExtWith_eq, lamFailX]

theorem rulesCheck_interps [TypedLams] (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    rulesCheck { R with interps := is } r L = rulesCheck R r L := by
  simp only [rulesCheck, intendedX_interps, lamFailX, lamTab_interps, teOf_interps]
  rfl

section
set_option linter.concreteInstances false

/-- The equations of the predicates of the query are those of their bodies in the program of the link,
which are true or false as the calls hold or fail. -/
theorem predEqsOk_link [TypedLams] {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {r : TermSteps}
    (hsrc : sourceCheck r = true) {R : InputRead} {L : Link} [Inox.Bridge.FunTyping] {G : Graph} [G.Reads]
    (hG : ∀ e ∈ r.equations, AnswerOk G O (linkProgram R r L) (dataOf r) e)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {ok : List Param → Bool} (hQA : QuantsAgree G O (linkProgram R r L) (dataOf r) (sigsR r) ok)
    (hPB : PredBodies G (linkProgram R r L) (dataOf r) (sigsR r))
    (hPQ : PredQuants G (linkProgram R r L) (sigsR r) ok) :
    Inox.Rules.PredEqsOk G O (linkProgram R r L) (dataOf r) (sigsR r) r.equations := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc
  intro e he hp
  have hc := List.all_eq_true.mp hE' e he
  have hq := peqCheck_of_P hc hp
  simp only [peqCheck, Bool.and_eq_true, decide_eq_true_eq] at hq
  have hs : sigOf e ∈ sigsR r := List.mem_append_left _ (List.mem_map_of_mem he)
  have hb : HasBody G (linkProgram R r L) (sigOf e) (bodyOf e) :=
    hasBody_of_eqP (L.refinements R) (dataOk_of_check hD') (foData_of_check hD')
      (extra := freeDefs (freeSigs r) (freeBodies R r L))
      (fe := .NoFunctionEquality) hS' he ((hG e he).ty.none_of_prop hp) hc hp
  exact ⟨hs, hq.1.1.1, hq.1.1.2, fun M hw hc vs n b hvs ht =>
    pcall_eval_of hO hty hS hP hQA hPB hPQ hw hc hs hp hb hvs ht,
    fun M hw hc vs n b hvs ht q hq' hqi =>
      pcall_conds hO hty hS hP hw hc hs hb hvs ht hq'
        (infer_sound (dataOk_of_check hD') (foData_of_check hD') _ _ q .bool hqi)⟩

/-- A solution of the query (`SolutionQ`), under a graph that interprets its free functions and whose
guards are those of `r`, and that answers the calls of the functions of the equations only where
these are marked `answered`, with values that their bodies have (`AnswerOk`), gives what the rules
theorems have of the evaluation, and a model of the query that agrees with it: `k` makes of these
that there is none. -/
theorem with_solutionQ_model [TypedLams] {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    {ok : List Param → Bool} (hplain : predsCheck ok r = true) [Inox.Bridge.FunTyping]
    {G : Graph} [G.Reads] {vs' : List Value}
    (hQA : SigOk (dataOf r) (sigsR r) →
      QuantsAgree G O (linkProgram R r L) (dataOf r) (sigsR r) ok)
    (hG : ∀ e ∈ r.equations, AnswerOk G O (linkProgram R r L) (dataOf r) e)
    (hU : FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r))
    (hGd : ∀ env, GuardsOk G O (linkProgram R r L) (dataOf r) (sigsR r) env r.guards)
    (hS : SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) vs')
    (k : ∀ {bs : List Binding},
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' =
        .Ok bs →
      SigOk (dataOf r) (sigsR r) →
      ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) →
      (∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
        __eo_to_smt t = tr (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e) →
      (∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e) →
      AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ g ∈ queryPreds r, PredHolds G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) g) →
      Inox.Rules.PredEqsOk G O (linkProgram R r L) (dataOf r) (sigsR r) r.equations →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (fun _ => none) (quantSorts r) M →
      ¬ Satisfies M r.base) :
    False := by
  have hsrc0 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc0
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, hΓ'⟩, _⟩ := hsrc0
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS_sig := sigOk_of_check hD hF hS'
  have hΓ := varsFresh_of_check hF hΓ'
  have hP := progTy_of_checkR (O := O) (L.refinements R) hD hF hS' hE' (fun e he => (hG e he).ty) hU (freeSigs_prop r)
  have hPB := predBodies_of_check (L.refinements R) hD hF
    (extra := freeDefs (freeSigs r) (freeBodies R r L)) (fe := .NoFunctionEquality)
    hS' hE' hG (freeSigs_prop r)
  have hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e := by
    intro e he
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hp
    exact eqBody_of_checkR (L.refinements R) (U := freeSigs r) hD hF hS' he
      (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hG e he)
  have hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e :=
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
        qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        QH G O (linkProgram R r L) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    intro q hq
    obtain ⟨-, _, hq'⟩ := query_ty_of_check hD hF q (hqP_all q hq)
    obtain ⟨n, hn⟩ := hsol' q hq
    exact ⟨n, hn.imp (feval_of_truth_q hO hty hS_sig hP hq' hEnv) (fun h => ⟨h.1, h.2.2⟩)⟩
  have hsolT : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok (.BoolV true) := by
    intro q hq
    rcases mem_queryEv hq with ⟨hq, hf⟩ | ⟨q0, hq0, ha, hi⟩ | hq
    rotate_left
    · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hi
      refine ⟨⟨q', inferQ_sound hD hF _ _ _ _ hq'⟩, ?_⟩
      rcases hq0 with hq0 | ⟨hq0, hni, -⟩
      · obtain ⟨n, hn⟩ := hqhP q0 hq0
        exact ⟨n, atomsQ_qh hn q ha⟩
      · have := (List.mem_filter.mp (hqP_all q0 hq0)).2
        rw [this] at hni; cases hni
    · obtain ⟨q0, hq0, hni, -⟩ := hq
      have := (List.mem_filter.mp (hqP_all q0 hq0)).2
      rw [this] at hni; cases hni
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol' q hq0
    rcases hn with hn | ⟨hf', _, _⟩
    · exact ⟨⟨q', hq'⟩, n, feval_of_truth_q hO hty hS_sig hP hq' hEnv hn⟩
    · exact absurd hf' (by simp [fnEqOf] at hf; simp [hf])
  have hsolP : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v :=
    fun q hq => (hsolT q hq).imp id fun ⟨n, hn⟩ => ⟨n, _, hn⟩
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
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨Mb, hMb⟩ := Smtm.model_wf_nonvacuous
  -- the symbols of `valAt` tell the values of the types of `quantSorts`
  let M0 := withDefaults (defs (dataOf r) (sigsR r)) (defaultOf (dataOf r) (sigsR r) fun _ => none)
    (Inox.Rules.withVals O (linkProgram R r L) (dataOf r) (Inox.Rules.valTys (dataOf r) (quantSorts r)) cd Mb) cd
  have hM0 : model_wf M0 := wf_withDefaults _ _ cd (Inox.Rules.wf_withVals hD _ cd hMb)
  have hN := wf_varsModel hS_sig.data hM0 hvs
  let M := Model.star (defs (dataOf r) (sigsR r))
    (interpP G O (linkProgram R r L) (dataOf r) (sigsR r)) M0 cd
    (varsModel (dataOf r) M0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) vs')
  have hw := wf_star (defs (dataOf r) (sigsR r))
    (interpP G O (linkProgram R r L) (dataOf r) (sigsR r)) M0 cd hM0 hN rfl
  have hcalls := fun m => callsOk_starP hO hty hS_sig hP cd hM0 hN rfl m
  have hpcalls := fun m => pcallsOk_star_of hO hty hS_sig hP (hQA hS_sig) hPB hPQ cd hM0 hN rfl m
  have hvars := varsOk_starP (G := G) (O := O) (P := linkProgram R r L) hΓ M0 cd hbs []
  have hPE := predEqsOk_link hO hty hsrc hG hS_sig hP (hQA hS_sig) hPB hPQ
  have hqp : ∀ g ∈ queryPreds r, PredHolds G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) g := by
    intro g hg
    simp only [queryPreds, List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hg
    obtain ⟨⟨q0, ⟨hq0, hni, -⟩, -⟩, -⟩ := hg
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp (hqP_all q0 hq0)).2
    simp [hx] at hni
  exact k hbs hS_sig hP hEnv hbase hE hEB
    ⟨envBd_of_bind hbs, allBodies_ok hO hS_sig.data hP.data (hGd (Env.Env [] bs)) hsolT⟩ hsolP hqp hPE
    M ⟨hcalls, hvars, hpcalls⟩
    (defaultsOk_star hS_sig (fun _ => none) (quantSorts r) Mb cd _ fun _ _ => varsModel_var)
    ⟨hw, fun t ht => base_true_of_plainBase hO hty hsrc hG hU hvs hbs (fun q hq _ => hsolQR q hq) hw
      ⟨hcalls, hvars⟩ t (List.all_eq_true.mp (plainBase_of_predsCheck hplain) t ht)⟩

/-- A quantifier of a counterexample that the query assumes (`cxAllB`) holds in the
intended models. -/
theorem cx_of_all {O : Oracle} (hO : O.Sound) (hty : LogosTyping) {r : TermSteps} {R : InputRead}
    {L : Link} (hTQ : O.TypingWF (linkProgram R r L)) [Inox.Bridge.FunTyping] {G : Graph} [G.Reads]
    {bs : List Binding} (hS_sig : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs))
    (halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
    {c k q ψ : Term} (hq : cxAllB r (c, k, q, ψ) = true) :
    ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      model_wf M →
      __smtx_model_eval M (__eo_to_smt q) = SmtValue.Boolean true := by
  intro M hM hwf
  simp only [cxAllB] at hq
  split at hq
  · rename_i s _ _ _
    obtain ⟨a, ha, hq⟩ := List.any_eq_true.mp hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨⟨hp, hRT⟩, hq⟩ := hq
    obtain ⟨x, T, b, rfl, hT, hB, hb, hsb, hasm⟩ := halls.2 a ha
    rw [hq]
    exact eval_allForallAs hO hTQ hty hS_sig hP hEnv hwf hM.1.1 hM.1.2.1 hT hB hRT hb hsb
      halls.1 hasm hp
  · cases hq

/-- Each argument of a list that has values has one. -/
theorem feval_listA_ok_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P f env es = .Ok vs →
      ∀ e ∈ es, ∃ v, fevalA A G O P f env e = .Ok v
  | [], _, _, _, he => by cases he
  | e :: es, vs, h, a, ha => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨v, hv⟩
        · exact feval_listA_ok_of hws a ha
      · cases h
      · cases h
    · cases h
    · cases h

/-- The calls that `letAsms` gives of an expression that has a value hold, with some fuel: the
expression assumes them where it has one, and their lets have the values that `letAsms`
substitutes in. -/
theorem letAsms_truth {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) :
    ∀ (k : Nat) (e : Expr) {n : Int} {env : Env} {w : Value}, feval G O P n env e = .Ok w →
      ∀ g ∈ letAsms k e, (∃ f tps as, g = .FunctionInvocation f tps as) ∧
        ∃ m, ftruth G O P m env g = .Ok true
  | 0, _, _, _, _, _, g, hg => by simp [letAsms] at hg
  | k + 1, e, n, env, w, h, g, hg => by
    cases e
    case Let x v b =>
      rw [fevalA] at h
      cases hv : fevalA (asmC G O P) G O P n env v with
      | Ok wv =>
        rw [hv] at h
        simp only [letAsms, List.mem_append, List.mem_filterMap] at hg
        rcases hg with hg | hg
        · exact letAsms_truth hO k v hv g hg
        obtain ⟨g0, hg0, hg⟩ := hg
        obtain ⟨⟨f0, tps0, as0, rfl⟩, m, hm⟩ := letAsms_truth hO k b h g0 hg0
        cases hs : Inox.Simplified.subst x v 1000 (.FunctionInvocation f0 tps0 as0) with
        | none => simp [hs] at hg
        | some e' =>
          rw [hs] at hg
          cases e' <;> try (simp at hg; done)
          case FunctionInvocation f tps as =>
          simp only [Option.some.injEq] at hg
          subst hg
          refine ⟨⟨f, tps, as, rfl⟩, max m n, ?_⟩
          have hm' := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m n) _ _).ok hm
          have hv' := (Inox.FMono.feval_mono_allA hO (Asm.Le.refl _) (le_max_right m n) v env).ok hv
          rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at hm' ⊢
          rw [← Inox.Simplified.subst_evalA hv' 1000 _ _ hs]
          exact hm'
      | Stuck => rw [hv] at h; cases h
      | OutOfFuel => rw [hv] at h; cases h
    case PropAssume p body =>
      cases p <;> try (simp [letAsms] at hg; done)
      case FunctionInvocation f tps as =>
      simp only [letAsms, List.mem_singleton] at hg
      subst hg
      exact ⟨⟨f, tps, as, rfl⟩, (Inox.FMono.feval_propAssume_inv hO h).1⟩
    all_goals simp [letAsms] at hg

/-- The calls that the arguments of a call that holds or fails assume (`callAsms`) hold. -/
theorem callAsms_truth {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {n : Int} {env : Env}
    {a : Expr} {b : Bool} (h : ftruth G O P n env a = .Ok b) :
    ∀ g ∈ callAsms a, ∃ m, ftruth G O P m env g = .Ok true := by
  intro g hg
  cases a
  case FunctionInvocation f tps args =>
    simp only [callAsms, List.mem_flatMap] at hg
    obtain ⟨x, hx, hg⟩ := hg
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by simp [Inox.FMono.propForm])] at h
    cases hv : fevalA (asmC G O P) G O P n env (.FunctionInvocation f tps args) with
    | Ok v =>
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        obtain ⟨w, hw⟩ := feval_listA_ok_of hvs x hx
        exact (letAsms_truth hO 100 x hw g hg).2
      · cases hv
      · cases hv
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  all_goals simp [callAsms] at hg

/-- The expressions that `propAtoms` gives of a proposition that holds: the negations of
propositions that fail, with the fuel of the proposition, and propositions that hold. -/
theorem propAtoms_truth {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {n : Int} {env : Env} :
    ∀ (k : Nat) (q : Expr), sizeOf q < k → ftruth G O P n env q = .Ok true →
      ∀ a ∈ propAtoms q, (∃ y, a = .Not y ∧ ftruth G O P n env y = .Ok false) ∨
        ∃ m, ftruth G O P m env a = .Ok true
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h, a, ha => by
    cases q
    case PropAnd es =>
      simp only [propAtoms, List.mem_flatMap] at ha
      simp only [Expr.PropAnd.sizeOf_spec] at hk
      obtain ⟨⟨e, he⟩, _, hae⟩ := ha
      have := List.sizeOf_lt_of_mem he
      rw [ftruthA] at h
      exact propAtoms_truth hO k e (by omega) (ftruth_allA_true h e he) a hae
    case PropAssume p b =>
      simp only [propAtoms] at ha
      simp only [Expr.PropAssume.sizeOf_spec] at hk
      exact propAtoms_truth hO k b (by omega) (Inox.Bridge.ftruth_propAssume hO h).2 a ha
    case PropNot y =>
      rw [ftruthA] at h
      cases hb : ftruthA (asmC G O P) G O P n env y with
      | Ok b =>
        rw [hb] at h
        simp only [propAtoms, List.mem_cons] at ha
        rcases ha with rfl | ha
        · cases b
          · exact .inl ⟨y, rfl, hb⟩
          · cases h
        · exact .inr (callAsms_truth hO hb a ha)
      | Stuck => rw [hb] at h; cases h
      | OutOfFuel => rw [hb] at h; cases h
    all_goals
      simp only [propAtoms, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact .inr ⟨n, h⟩
      · exact .inr (callAsms_truth hO h a ha)

/-- The calls of predicates that `queryPreds` gives hold where the propositions of the query that
aren't of `QTy` do. -/
theorem queryPreds_holds {G : Graph} {O : Oracle} {P : Program} (hO : O.Sound) {r : TermSteps}
    {env : Env} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r))
    (h : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome = false → ∃ n, ftruth G O P n env q = .Ok true) :
    ∀ g ∈ queryPreds r, PredHolds G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env g := by
  intro g hg
  simp only [queryPreds, List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hg
  obtain ⟨⟨q0, ⟨hq0, hni, -⟩, ha⟩, hpc⟩ := hg
  have hni' : (inferQ (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q0).isSome = false := by
    rw [Option.isNone_iff_eq_none] at hni; rw [hni]; rfl
  obtain ⟨n, hn⟩ := h q0 hq0 hni'
  refine predHolds_of hD hF hpc ?_
  rcases propAtoms_truth hO _ q0 (Nat.lt_succ_self _) hn g ha with ⟨y, rfl, -⟩ | hm
  · simp [isPredCall] at hpc
  · exact hm

/-- The expressions that `propAtoms` gives of a proposition that holds, and that are of `QTy`,
evaluate to `true`: the operands of its conjunctions, the bodies of its assumptions and the calls
that the arguments of its calls assume hold, and the operands of its negations fail, so they
evaluate to `false`. -/
theorem propAtoms_eval [Inox.Bridge.FunTyping] {G : Graph} [G.Reads] {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)}
    {env : Env} (hE : EnvTy D Γ env) {n : Int} (k : Nat) (q : Expr) (hk : sizeOf q < k)
    (h : ftruth G O P n env q = .Ok true) :
    ∀ a ∈ propAtoms q, ∀ {a' : Expr}, QTy D S Γ a a' → ∃ m, feval G O P m env a = .Ok (.BoolV true) := by
  intro a ha a' hq
  rcases propAtoms_truth hO k q hk h a ha with ⟨y, rfl, hb⟩ | ⟨m, hm⟩
  · have hy : ∃ y', QTy D S Γ y y' := by
      cases hq with
      | not hy => exact ⟨_, hy⟩
      | leaf ht => cases ht with | not hy => exact ⟨_, .leaf hy⟩
    obtain ⟨y', hy⟩ := hy
    have hf := feval_of_truth_q hO hty hS hP hy hE hb
    refine ⟨n, ?_⟩
    rw [fevalA, Semantics.feval_boolA, hf]
    rfl
  · exact ⟨m, feval_of_truth_q hO hty hS hP hq hE hm⟩

theorem with_rulesIT_model_base [TypedLams] {O : Oracle} (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link) (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r)
    (hplain : predsCheckP (linkQuants R r L) r = true)
    (hsk : cxsOk r = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O) (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    [PerLink O R L]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTl : O.TypesLams R.program TypedLams.lams)
    (hTQ : O.TypingWF (linkProgram R r L)) {vs : List Value} (hWI : WitFIn O R L vs)
    (hsol : InputSolution O R vs)
    (k : ∀ {G : Graph} [G.Reads] [G.Unfolds] {bs : List Binding},
      SigOk (dataOf r) (sigsR r) →
      ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) →
      (∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
        __eo_to_smt t = tr (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e) →
      (∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e) →
      AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls →
      (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        model_wf M →
        (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
        Inox.Justified.CxOk r M) →
      WitsW G O R r L (Env.Env [] bs) →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ g ∈ queryPreds r, PredHolds G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) g) →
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
    GuardsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (Env.Env [] bs) (L.guardSyms R r) →
    LiftsAnswer G L →
    (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      [AppsValued O R r L M] → model_wf M →
      (lamTab R r L).Means G O (linkProgram R r L) (dataOf r) (sigsR r) M ∧
        (∀ all, ∀ q ∈ lamCodeFailsOf all R r L,
          q.FailsIn (CodeArgs O R L all) G O (linkProgram R r L) (dataOf r) (sigsR r) M) ∧
        (∀ C, Inox.Rules.LamsEq (lamNamesOf R r L C) (namePairs R r L) M ∧ EtasEq R r L (lamNamesOf R r L C) M ∧
          CapsEq R r L (lamNamesOf R r L C) (Called G O (linkProgram R r L) (dataOf r) (sigsR r) M) M) ∧
        ∀ q ∈ lamFailsOf false R r L, Inox.Rules.LamCode.FailsOn (CodeArgs O R L false (lamDisp L q)) G O
          (linkProgram R r L) (dataOf r) (sigsR r) q M) →
    (∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      [AppsValued O R r L M] → FnRefsOk (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (lamRefsD R r L) ∧
      Inox.Bridge.Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (liftCalls R r L)) →
    (∀ g ∈ L.liftFns R, Valued G g) →
    (∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      (∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true) →
      ∀ c ∈ predX r (predTot R r L []) ++ predAsmX r, __smtx_model_eval M c = SmtValue.Boolean true) →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) (quantSorts r) M →
      ¬ Satisfies M r.base) :
    False := by
  have ⟨_, bs0, hbs0, _⟩ := hsol
  obtain ⟨G, vs', ⟨hG, hU, hGd, hT, hWv, ⟨L', -, hGL, hTysG, hTr, hTVs, hLams⟩, hS⟩, hAns⟩ :=
    input_link_model_base_free hO hEC hRsp hty hsrc hplain hlink htyped hft hself hfnT hinst hit hTW hTQ vs hWI hsol
  have : G.Unfolds := by rw [hGL]; infer_instance
  have : G.Reads := by rw [hGL]; infer_instance
  have hsrc0 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc0
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, hΓ'⟩, _⟩ := hsrc0
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS_sig := sigOk_of_check hD hF hS'
  have hΓ := varsFresh_of_check hF hΓ'
  have hGa : ∀ e ∈ r.equations, AnswerOk G O (linkProgram R r L) (dataOf r) e :=
    fun e he => .inl (hG e he)
  have hP := progTy_of_checkR (O := O) (L.refinements R) hD hF hS' hE' (fun e he => (hGa e he).ty) hU
    (freeSigs_prop r)
  have hPB := predBodies_of_check (L.refinements R) hD hF
    (extra := freeDefs (freeSigs r) (freeBodies R r L)) (fe := .NoFunctionEquality)
    hS' hE' hGa (freeSigs_prop r)
  have hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e := by
    intro e he
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    simp only [Bool.not_eq_true'] at hp
    exact eqBody_of_checkR (L.refinements R) (U := freeSigs r) hD hF hS' he
      (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hGa e he)
  have hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e :=
    fun e he => ⟨sigOf e, (hEB e he).1, (hEB e he).prop, Inox.Bridge.refsOf e, Inox.Bridge.bodyOf e, (hEB e he).2.1,
      (hEB e he).2.2.1, (hEB e he).2.2.2.1, (hEB e he).2.2.2.2.1⟩
  have hPQ := predQuants_of_check (L.refinements R) hD hF
    (extra := freeDefs (freeSigs r) (freeBodies R r L)) (fe := .NoFunctionEquality)
    hS' hE' hGa (freeSigs_prop r) (predsCheckP_parts hplain).1
  obtain ⟨hvs, bs, hbs, hsol'⟩ := hS
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs' bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  have hqhP : ∀ q ∈ plainQuery r, ∃ n, QH G O (linkProgram R r L) (dataOf r) (sigsR r) n
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    intro q hq
    obtain ⟨hq0, _, hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol' q hq0
    exact ⟨n, SolutionQ.qh (feval_of_truth_q hO hty hS_sig hP hq' hEnv) hn⟩
  have hsolQR : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome = true → ∃ n, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
        qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        QH G O (linkProgram R r L) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    intro q hq hqi
    obtain ⟨-, _, hq'⟩ := query_ty_of_check hD hF q (List.mem_filter.mpr ⟨hq, hqi⟩)
    obtain ⟨n, hn⟩ := hsol' q hq
    exact ⟨n, hn.imp (feval_of_truth_q hO hty hS_sig hP hq' hEnv) (fun h => ⟨h.1, h.2.2⟩)⟩
  have hsolPq : ∀ q ∈ queryOf r.tuples (appIds r) r.query, propQueryB (linkQuants R r L) r q = true →
      ∃ n, ftruth G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok true := fun q hq hpq =>
    let ⟨n, hn⟩ := hsol' q hq
    ⟨n, hn.resolve_right fun h => by rw [qhOnly_of_propQuery hpq] at h; cases h.1⟩
  have hsolT : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok (.BoolV true) := by
    intro q hq
    rcases mem_queryEv hq with ⟨hq, hf⟩ | ⟨q0, hq0, ha, hi⟩ | ⟨q0, hq0, hni, ha, hi⟩
    rotate_left
    · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hi
      refine ⟨⟨q', inferQ_sound hD hF _ _ _ _ hq'⟩, ?_⟩
      rcases hq0 with hq0 | ⟨hq0, hni, hand⟩
      · obtain ⟨n, hn⟩ := hqhP q0 hq0
        exact ⟨n, atomsQ_qh hn q ha⟩
      · obtain ⟨n, hn⟩ := hsolPq q0 hq0 (((predsCheckP_parts hplain).2.1 q0 hq0).resolve_left
          fun h => by rw [h] at hni; cases hni)
        exact ⟨n, atomsQ_eval_lt _ q0 (Nat.lt_succ_self _) (endsAnd_eval hand hn) q ha⟩
    · obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hi
      have hqq := inferQ_sound hD hF _ _ _ _ hq'
      refine ⟨⟨q', hqq⟩, ?_⟩
      obtain ⟨n, hn⟩ := hsolPq q0 hq0 (((predsCheckP_parts hplain).2.1 q0 hq0).resolve_left
        fun h => by rw [h] at hni; cases hni)
      exact propAtoms_eval hO hty hS_sig hP hEnv _ q0 (Nat.lt_succ_self _) hn q ha hqq
    obtain ⟨hq0, q', hq'⟩ := query_ty_of_check hD hF q hq
    obtain ⟨n, hn⟩ := hsol' q hq0
    rcases hn with hn | ⟨hf', _, _⟩
    · exact ⟨⟨q', hq'⟩, n, feval_of_truth_q hO hty hS_sig hP hq' hEnv hn⟩
    · exact absurd hf' (by simp [fnEqOf] at hf; simp [hf])
  have hsolP : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v :=
    fun q hq => (hsolT q hq).imp id fun ⟨n, hn⟩ => ⟨n, _, hn⟩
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
    intro M hM hwf hb c k q ψ hm hψ
    have hs := List.all_eq_true.mp hsk _ hm
    simp only [cxQueryB, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · exact Inox.Justified.cx_of_vac hty hwf hs hb hψ
    · exact cx_of_all hO hty hTQ hS_sig hP hEnv ⟨envBd_of_bind hbs, allBodies_ok hO hS_sig.data hP.data
        (guardsOk_mono (hGd (Env.Env [] bs)) hgL) hsolT⟩ hs M hM hwf
  obtain ⟨cd⟩ := Codes.nonempty
  obtain ⟨Mb, hMb⟩ := Smtm.model_wf_nonvacuous
  -- the calls without values have values of their types, where there are some
  -- and the symbols of `valAt` tell the values of the types of `quantSorts`
  let M0 := withDefaults (defs (dataOf r) (sigsR r)) (defaultOf (dataOf r) (sigsR r) (dfltV O R r L))
    (Inox.Rules.withVals O (linkProgram R r L) (dataOf r) (Inox.Rules.valTys (dataOf r) (quantSorts r)) cd Mb) cd
  have hM0 : model_wf M0 := wf_withDefaults _ _ cd (Inox.Rules.wf_withVals hD _ cd hMb)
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
  have := cloOk_linked hLams ⟨cloSorts_link hlink⟩
  have hFl := qryFun_linked hLams.link (defines_qryFun hS_sig hEB hAns)
  have hPE := predEqsOk_link hO hty hsrc hGa hS_sig hP (quantsAgree_link hO hTW hS_sig) hPB hPQ
  have hqp := queryPreds_holds (G := G) (O := O) (P := linkProgram R r L) (env := Env.Env [] bs)
    hO hD hF fun q0 hq0 hni => hsolPq q0 hq0 (((predsCheckP_parts hplain).2.1 q0 hq0).resolve_left
      fun h => by rw [h] at hni; cases hni)
  exact k hS_sig hP hEnv hbase hE hEB ⟨envBd_of_bind hbs, allBodies_ok hO hS_sig.data hP.data (guardsOk_mono (hGd (Env.Env [] bs)) hgL) hsolT⟩ hcx (hWv bs hbs) hsolP hqp
    (fun x A hx => Inox.Bridge.bind_lookup_val _ _ _ hbs x A hx)
    (fun hfn => Inox.AdtTypings.adtOk_of_forall₂ (hT hfn) hbs) hTysG hTr (hTVs bs hbs)
    hAns (hGd (Env.Env [] bs)) (liftsAnswer_link hLams)
    (fun M hM _ hw => ⟨lamTab_means hO hRsp hTW hGL hLams hinst hty hS_sig hP
      (defines_qryFun hS_sig hEB hAns) hbs hEnv hw hM.1.1 hM.1.2.1,
      fun all => lamCodeFailsOf_ok all hO hRsp hTW hGL hLams hty hS_sig hP
        (defines_qryFun hS_sig hEB hAns) hbs hEnv hw hM.1.1 hM.1.2.1,
      fun C => ⟨lamNames_eq hO hRsp hTW (PerLink.res (L := L)) hLams hty hS_sig hP hbs hEnv hw hM.1.1 hM.1.2.1 C,
        lamNames_eta hO hRsp hTW hLams hty hS_sig hP hbs hEnv hw hM.1.1 hM.1.2.1 C,
        lamNames_caps hO hRsp hTW hit (PerLink.res (L := L)) hLams hTr (ctorInj_link hlink) (keysInf_link hlink) hty hS_sig hP hbs hEnv hw hM.1.1 hM.1.2.1 C⟩,
      lamFailsOf_ok hO hRsp hTW hLams hinst hty hS_sig hP hFl hbs hEnv hw
        hM.1.1 hM.1.2.1⟩)
    (fun M hw hM _ => ⟨lamRefsD_hold hO hRsp hTW (fun on => (PerLink.res (L := L) on).told) hTr.interps
      (fun on => (PerLink.res (L := L) on).det) hTl
      (cloSorts_link hlink) hLams hty hS_sig hD' hP hbs hEnv hw hM.1 hM.2.1,
      inv_liftCalls hO hLams hty hS_sig hD' hP hbs hEnv hw hM.1 hM.2.1⟩)
    (by
      obtain ⟨Bs, h | h⟩ := hLams.link <;> subst h <;> subst hGL <;>
        exact fun g hg => liftFns_valued g hg)
    (fun M hw hM hcl c hc => (List.mem_append.mp hc).elim
      (predX_hold hty hD hF hPE
        (predTotal_link hO hTQ.toAnswered hsrc fun e he _ => hG e he) hw hM hEnv
        (fun x A hx => Inox.Bridge.bind_lookup_val _ _ _ hbs x A hx) hcl c)
      (predAsmX_hold hO hty hS_sig hP hF hPE hw hM.1 hM.2.1 hEnv
        (fun q hq hqh => let ⟨n, hn⟩ := hsol' q hq
          ⟨n, hn.resolve_right fun h => by rw [hqh] at h; cases h.1⟩) c))
    M ⟨hcalls, hvars, hpcalls⟩ (defaultsOk_star hS_sig (dfltV O R r L) (quantSorts r) Mb cd _
      fun _ _ => varsModel_var)
    ⟨hw, base_true_of_predsP hO hty hsrc hplain hGa hU (quantsAgree_link hO hTW hS_sig) hvs hbs hsolQR
      hsolPq hw ⟨hcalls, hvars⟩ hpcalls⟩

private theorem with_rulesIT_model [TypedLams] {O : Oracle} (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link) (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r)
    (hplain : predsCheckP (linkQuants R r L) r = true)
    (hin : Inox.Rules.intendedCheckExt r = true)
    (hsk : cxsOk r = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O) (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    [PerLink O R L]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTl : O.TypesLams R.program TypedLams.lams)
    (hTQ : O.TypingWF (linkProgram R r L)) {vs : List Value} (hWI : WitFIn O R L vs)
    (hsol : InputSolution O R vs)
    (k : ∀ {G : Graph} [G.Reads] [G.Unfolds] {bs : List Binding},
      SigOk (dataOf r) (sigsR r) →
      ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) →
      EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) →
      (Inox.Rules.targetsOf r.fresh).Nodup →
      (∀ t ∈ baseEv r, ∃ q, HasTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q .BooleanType ∧
        __eo_to_smt t = tr (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e) →
      (∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e) →
      AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls →
      (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        model_wf M →
        (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
        Inox.Justified.CxOk r M) →
      WitsW G O R r L (Env.Env [] bs) →
      (∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
        ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v) →
      (∀ g ∈ queryPreds r, PredHolds G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) g) →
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
    GuardsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (Env.Env [] bs) (L.guardSyms R r) →
    LiftsAnswer G L →
    (∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      [AppsValued O R r L M] → model_wf M →
      (lamTab R r L).Means G O (linkProgram R r L) (dataOf r) (sigsR r) M ∧
        (∀ all, ∀ q ∈ lamCodeFailsOf all R r L,
          q.FailsIn (CodeArgs O R L all) G O (linkProgram R r L) (dataOf r) (sigsR r) M) ∧
        (∀ C, Inox.Rules.LamsEq (lamNamesOf R r L C) (namePairs R r L) M ∧ EtasEq R r L (lamNamesOf R r L C) M ∧
          CapsEq R r L (lamNamesOf R r L C) (Called G O (linkProgram R r L) (dataOf r) (sigsR r) M) M) ∧
        ∀ q ∈ lamFailsOf false R r L, Inox.Rules.LamCode.FailsOn (CodeArgs O R L false (lamDisp L q)) G O
          (linkProgram R r L) (dataOf r) (sigsR r) q M) →
    (∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      [AppsValued O R r L M] → FnRefsOk (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (lamRefsD R r L) ∧
      Inox.Bridge.Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (liftCalls R r L)) →
    (∀ g ∈ L.liftFns R, Valued G g) →
    (∀ M, model_wf M → Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      (∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean true) →
      ∀ c ∈ predX r (predTot R r L []) ++ predAsmX r, __smtx_model_eval M c = SmtValue.Boolean true) →
    ∀ M, Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
      DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) (quantSorts r) M →
      ¬ Satisfies M r.base) :
    False := by
  have hnd : (Inox.Rules.targetsOf r.fresh).Nodup := by
    simp only [Inox.Rules.intendedCheckExt, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact hin.1
  exact with_rulesIT_model_base hO hEC hRsp hty hsrc L hgL hplain hsk hlink htyped hft hself hfnT
    hinst hit hTW hTl hTQ hWI hsol fun {G} [_] [_] {bs} hS_sig hP hEnv => k (G := G) (bs := bs) hS_sig hP hEnv hnd

theorem holds_coveredITExt [TypedLams] {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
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
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ sigsR r, EqFor G O (linkProgram R r L) (dataOf r) (sigsR r) s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G O (linkProgram R r L) (dataOf r) (sigsR r) e)
    (halls : AllsOk G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) (pathsOf r).alls)
    (hbound : L.fnT.isEmpty = true → ∀ x A, Inox.Bridge.fixedTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (hAdt : L.fnT.isEmpty = true → Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs))
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q q') ∧
      ∃ n v, feval G O (linkProgram R r L) n (Env.Env [] bs) q = .Ok v)
    (hqp : ∀ g ∈ queryPreds r, PredHolds G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) g)
    (htot : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w)
    (hin : Inox.Rules.intendedCheckExt r = true)
    (C : Inox.Rules.RulesCtx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r
      (L.refinements R)) {T : Inox.Rules.LamTab}
    {K : SmtModel → Prop} (hKp : ∀ st ∈ r.fresh, KeepsConst K st.const)
    (hT : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → K M →
      model_wf M →
      T.Means G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {X : List SmtTerm}
    (hX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → K M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    {te : TagEnv} (hte : te.plain = true → (L.refinements R).isEmpty = true)
    (hFC : Inox.Rules.ChecksOk G (linkProgram R r L) (sigsR r) te.frees)
    (hCl : CallSpec G O (linkProgram R r L) (dataOf r) (sigsR r) te.call)
    (hBt : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → K M →
      Satisfies M (extend r.base r.fresh) →
      te.Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M)
    {t : Term} (ht : coveredITExt r (L.refinements R) L.fnT.isEmpty
      X T t te = true) :
    Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty
      X t = true ∨
      ∀ assums, (∀ a ∈ extend r.base r.fresh ++ r.facts.takeWhile (fun x => !decide (x = t)),
        a ∈ assums) →
        Holds (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
          assums t := by
  simp only [coveredITExt, Bool.or_eq_true] at ht
  rcases ht with (((((((hcov | hext) | hbi | hee) | hoj) | heq) | hlam) | hfr) | htag) | hder
  pick_goal 10
  · exact .inr fun _ hsub M hM => Inox.Rules.holds_lamUnfoldD C
      (fun M hM hK hs => (hBt M hM hK hs).vals) hT hder hsub M hM
  pick_goal 9
  · have hpl : te.plain = true →
        ProgPlain (dataOf r) (linkProgram R r L) := by
      intro h
      have h := hte h
      simp only [List.isEmpty_iff] at h
      simp only [linkProgram, h, programWithR_nil]
      exact progPlain_programWith _ _ _
    exact .inr fun assums hs M hM => holds_tagI hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls hbound
      hAdt hqs hqp htot hpl hFC hCl hBt htag assums (fun a ha => hs a (List.mem_append_left _ ha)) M hM
  pick_goal 7
  · exact .inr fun _ hsub M hM => Inox.Rules.holds_lamFactsB C hKp
      (fun M hM hK hs => (hBt M hM hK hs).vals) hT hlam hsub M hM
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
      Inox.Rules.eqLaws_of_check hO hS_sig hP (fun e he => hEB e (List.mem_filter.mp he).1)
        (fun e he => by simpa using (List.mem_filter.mp he).2) (eqLawsCheck_eqIdsOf r)
    refine .inr fun assums hsub =>
      Inox.Rules.holds_equalityI hO hTQ hty hS_sig hP hEnv rfl rfl hnd hbase hE hEB halls hlaws heq hsub
  · refine .inr fun assums hsub =>
      Inox.Rules.holds_factRulesWithB hO hTQ hty hS_sig hP hEnv hin rfl rfl rfl hbase hE hEB
        halls (eqs := r.equations) (extra := freeDefs (freeSigs r) (freeBodies R r L))
        (fe := .NoFunctionEquality) rfl hqs hbound hAdt (invs := [])
        (fun _ _ h => by cases h) hfr hsub

/-- `ResultsOk`, where evaluation in the program gives values that the semantics admits. -/
abbrev ResultsIf (O : Oracle) (P : Program) : Prop := KeepsAdmitted O P → ResultsOk O P

/-- `no_input_solution_rules`, at a fixed input `R`. -/
theorem no_input_solution_rules_at [TypedLams] {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : predsCheckP (linkQuants R r L) r = true) (hrules : rulesCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hself : R.SelfsRefl O) (hfnT : fnTCheck R r L = true) [Inox.Bridge.FunTyping]
    [PerLink O R L]
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hit : R.InterpsTyped O) [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hTl : O.TypesLams R.program TypedLams.lams)
    (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r) :
    ∀ vs, WitFIn O R L vs → ¬ InputSolution O R vs := by
  intro vs hWI hsol
  simp only [rulesCheck, Bool.and_eq_true] at hrules
  obtain ⟨⟨⟨⟨hcheck, hin⟩, hapart⟩, hsk⟩, hall⟩ := hrules
  refine with_rulesIT_model hO hEC hRsp hty hsrc L hgL hplain (Inox.Rules.intendedCheckExt_of_any hin) hsk hlink htyped hft hself hfnT hinst
    hit hTW hTl hTQ hWI hsol fun {G} [_] [_] {bs} hS_sig hP hEnv hnd hbase hE hEB halls hcx hWv hqs
    hqp htot hAdt hTysG hTr hTV hAns hGd hlf hLam hLr hLv hPX => ?_
  have hFC := checksOk_freeChecks (R := R) hsrc hAns
  have hFr := freeOk_freeFns (R := R) hsrc hAns
  have hbound : L.fnT.isEmpty = true → ∀ x A, Inox.Bridge.fixedTy A = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w := fun _ x A _ hx => htot x A hx
  have hC : Inox.Rules.RulesCtx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r
      (L.refinements R) :=
    { sound, hO, hTW := hTQ.toAnswered, hty, hS := hS_sig, hP, hEnv
      hAccept := ⟨certificate, checked, hAccept, hassums⟩
      hcheck, htrust, hapart, hin := Inox.Rules.intendedCheckExt_of_any hin, hDr := rfl, hSr := rfl, hbase, hE, hEB, halls, hcx, hΓr := rfl
      hpw := ⟨_, _, _, rfl⟩, hqs }
  -- the terms have the values that `linkVals` says
  have hVls : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → [GivenVals O R r L M] →
      Satisfies M (extend r.base r.fresh) → ValsHold G O R r L M := fun M hM hg hsat =>
    valsHold hO hty hsrc hP hTr hsat.1 hM.1.1 hEnv hM.1.2.1 htot (chosenOf_ok hO hty hP.data hsat hg.vals)
  -- the typings that they start from hold
  have hRefs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → [GivenVals O R r L M] →
      Satisfies M (extend r.base r.fresh) →
      Inox.TypedTerms.RefsHold (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (givenRefs R r L) :=
    fun M hM hg hsat t ht => (List.mem_append.mp ht).elim ((hLr M hsat.1 hM.1).1.refs t)
      (chosenRefs_ok hO hTW hsrc hTr (chosenOf_ok hO hty hP.data hsat hg.vals) t)
  -- the typings of the terms hold in the intended models, where calls have values
  have hGs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → [GivenVals O R r L M] →
      Satisfies M (extend r.base r.fresh) →
      ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
      Inox.TypedTerms.GHold (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M
        (typedWith R r L J) :=
    fun M hM _ hsat J hJ =>
      typedAll_ok hO hRsp hTW hty hsrc (ctorInj_link hlink) hP hTysG hTr hTV hM.1 hsat hit
        (hVls M hM hsat) hJ (codeFailTerms_ok hTr hsat.1 hM.1.1 (hVls M hM hsat _ hJ))
        (hRefs M hM hsat) (ws := []) (fun _ h => absurd h List.not_mem_nil)
        (es := []) (fun _ h => absurd h List.not_mem_nil)
        (defClauses_hold hO hty hS_sig hP
          (Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls) hJ)
        (F := []) (fun _ h => absurd h List.not_mem_nil)
  -- the functions of `callResp` have values at all values of the same SMT values
  have hRs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      Inox.Rules.RespOk G O (linkProgram R r L) (dataOf r) (sigsR r) (callResp R r L) :=
    fun _ hM hsat => callResp_ok hO hty (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) (foData_of_source hsrc)
      hS_sig hP hEB hFr (by obtain ⟨⟨E, -, -, -, hD⟩, -⟩ := hTV; exact symsAns_of hTysG hD) hTr.same hsat.1 hM.1.1
  have hSA : SymsAns G L := by obtain ⟨⟨E, -, -, -, hD⟩, -⟩ := hTV; exact symsAns_of hTysG hD
  have hCl := codeFailTab_spec hO hty hsrc hS_sig hP hTr hTQ hTysG hLv hEB hAns hlf hFr hSA
  -- the calls of `valuesOf` have values in the intended models
  have hVal : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → [GivenVals O R r L M] →
      Satisfies M (extend r.base r.fresh) →
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (valuesOf R r L) := by
    intro M hM _ hsat
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    refine inv_valuesIter (Good := Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M)
      (fun J hJ => inv_totalK hO hRsp hTW hty hsrc (ctorInj_link hlink) hP hEB hFr hTysG hTr hTV
        hM.1 hsat hit (hVls M hM hsat) (hRefs M hM hsat) hJ)
      (fun J hJ p => inv_append hJ fun q hq => ?_)
      (fun J J' hJ hJ' => inv_append hJ' (inv_typedCalls hO hRsp hTW hty hsrc hP hTysG hTr hM.1 hsat.1
        hit (hVls M hM hsat _ hJ) (hRefs M hM hsat) hJ (hGs M hM hsat J hJ))) _ _ ?_
    · obtain ⟨hLm, hLn, -, hLc⟩ := hLam M hM hsat.1
      have hLc : ∀ q ∈ lamFailsAt R r L, _ := fun q hq => hLc q (List.mem_filter.mp hq).1
      have hqg : ∀ q ∈ (lamTab R r L).fail ++ lamFailsAt R r L,
          ∃ Q, Inox.Rules.LamCode.FailsOn Q G O (linkProgram R r L) (dataOf r) (sigsR r) q M :=
        fun q hq => (List.mem_append.mp hq).elim (fun h => ⟨_, hLm.fails q h⟩) fun h => ⟨_, hLc q h⟩
      have hall := fun (q : Inox.Rules.LamCode) (us : List SmtTerm) (ws : List Value) (B : List SmtTerm)
          (_ : B ∈ [([] : List SmtTerm)])
          (hv : List.Forall₂ (HasV (dataOf r)) ws (q.lamPars.map Prod.snd))
          (hu : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r))) =>
        (.inr ⟨ws, hv, hu, .inl rfl⟩ : (∃ g ∈ B, __smtx_model_eval M g = .Boolean true) ∨
          ∃ ws', List.Forall₂ (HasV (dataOf r)) ws' (q.lamPars.map Prod.snd) ∧
            us.map (__smtx_model_eval M) = ws'.map (trV (dataOf r)) ∧
              CodeArgs O R L true (sigOf q.eq).name ws')
      rcases List.mem_append.mp (List.mem_filter.mp hq).1 with hq | hq
      · exact Inox.Rules.inv_lamValues hC hctx hJ htot hqg (Q := fun _ _ => True)
          (fun q h => (hLm.fails q h).values)
          (hRs M hM hsat) (fun _ _ ws _ _ hv hu => .inr ⟨ws, hv, hu, trivial⟩) _ q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact Inox.Rules.inv_lamValues hC hctx hJ htot hqg
          (Q := fun q => CodeArgs O R L true (sigOf q.eq).name)
          (fun q h => valuesOn_of_failsIn (hLn true q h)) (hRs M hM hsat) hall _ q hq
      rcases List.mem_append.mp hq with hq | hq
      swap
      · exact (List.mem_append.mp hq).elim (Inox.Rules.inv_appValues hC hctx hJ htot hqg _ q)
          (Inox.Rules.inv_bodyValues hC hctx hJ htot hqg hCl _ q)
      split at hq
      · cases hq
      have hat := fun (h : Id) (As : List Ty) us ws B (hB : B ∈ codeArgsAt R r L (linkVals R r L J)
          (typedWith R r L J) h As us) hv hu =>
        codeArgsAt_ok (ws := ws) hO hRsp hTW hty hsrc hP hTysG hTr hM.1 hsat.1
          (hVls M hM hsat _ hJ) (hGs M hM hsat J hJ) hB hv hu
      rcases List.mem_append.mp hq with hq | hq
      · exact Inox.Rules.inv_lamValues hC hctx hJ htot hqg
          (Q := fun q => CodeArgs O R L false (lamDisp L q)) (fun q h => (hLc q h).values)
          (hRs M hM hsat) (fun q => hat _ _) _ q hq
      · exact Inox.Rules.inv_lamValues hC hctx hJ htot hqg
          (Q := fun q => CodeArgs O R L false (sigOf q.eq).name)
          (fun q h => valuesOn_of_failsIn (hLn false q (List.mem_filter.mp h).1))
          (hRs M hM hsat) (fun q => hat _ _) _ q hq
    exact inv_append (Inox.Rules.inv_stepCalls hO hTQ hty hS_sig hP hEnv hctx
      (Inox.Rules.inv_lamCalls hC hctx
        (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hctx)
        (hLam M hM hsat.1).1.runs) _) (inv_append (Inox.Rules.inv_settledCalls hty hctx (hLr M hsat.1 hM.1).2) fun q hq => by
          obtain ⟨w, hw, hq⟩ := List.mem_flatMap.mp hq
          obtain ⟨hw, hok⟩ := List.mem_filter.mp hw
          exact inv_witCallsAt hO hty hS_sig (foData_of_source hsrc) hP hEnv hsat.1 hM.1 (witTsOf_spec hw)
            (by have h := hWv.2.2 true w hok; rwa [Bool.or_true] at h) q hq)
  -- the equations of the calls that have values hold in the intended models
  have hEqs : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → [GivenVals O R r L M] →
      Satisfies M (extend r.base r.fresh) → ∀ c ∈ callEqs R r L,
        __smtx_model_eval M c = SmtValue.Boolean true := by
    intro M hM _ hsat c hc
    have hE : ∀ c ∈ defClauses r (valuesOf R r L) ++
        freeClauses (freeFns R r L) (dataOf r) (sigsR r) (linkVals R r L (valuesOf R r L))
          (valuesOf R r L) (callResp R r L) ((valuesOf R r L).map Prod.snd).uniqT,
        __smtx_model_eval M c = SmtValue.Boolean true := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact defClauses_hold hO hty hS_sig hP
          (Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls) (hVal M hM hsat) c hc
      · exact freeClauses_hold hO hty (foData_of_source hsrc) hS_sig hP hFr hsat.1 hM.1.1
          (hVls M hM hsat _ (hVal M hM hsat)) (hVal M hM hsat) (hRs M hM hsat) _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hE c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact viaClauses_hold hty hsat.1 (Inox.Rules.eval_baseCtx hsat fun _ h => h) hE c hc
    · exact callFacts_hold hO hty (foData_of_source hsrc) hS_sig hP hsat.1 hM.1.1
        (defOk_callDefs (foData_of_source hsrc) hS_sig hEB hFr)
        (hVal M hM hsat) false c (List.mem_eraseDups.mp hc)
  -- the clauses and the conditions that conclude the typings of terms hold in the intended models
  have hBt : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → [GivenVals O R r L M] →
      Satisfies M (extend r.base r.fresh) →
      (∀ T ∈ Inox.Rules.valTys (dataOf r) (quantSorts r), FragTy (dataOf r) T →
        Inox.Rules.ValsAt O (linkProgram R r L) (dataOf r) T M) →
      (teOf R r L).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M :=
    fun M hM _ hsat hvals => ⟨fun ks c hc => (List.mem_append.mp hc).elim (fun hc => (List.mem_append.mp hc).elim
        (typsX_hold hO hRsp hTW hit hty hsrc hP hTysG hTr hM.1 hsat.1 hTV
          (hVls M hM hsat _ (hVal M hM hsat))
          (hGs M hM hsat _ (hVal M hM hsat)) (appTermsOf_ok hty hsat.1 (hVal M hM hsat)) ks c)
        fun hc => typedAppsX_hold hO hRsp hTW hty hsrc hP hTysG hTr hM.1 hsat (hVls M hM hsat)
          (hVal M hM hsat) (codeFailTerms_ok hTr hsat.1 hM.1.1 (hVls M hM hsat _ (hVal M hM hsat)))
          (ws := []) (fun _ h => absurd h List.not_mem_nil) (hGs M hM hsat _ (hVal M hM hsat)) c
          (List.mem_filter.mp hc).1)
        (symTypings_hold hO hTW hty hTysG hM.1 hsat.1
          (fun G t h => hGs M hM hsat _ (hVal M hM hsat) G t (List.mem_of_mem_filter h)) c),
      fun _ _ _ hFT hwT hwn hz =>
        linkAlts_hold hO hTW hty hsrc hP hTysG hTr hM.1 hsat.1 hGd
          (hVls M hM hsat _ (hVal M hM hsat)) hFT hwT hwn hz,
      hVal M hM hsat, hRs M hM hsat, hEqs M hM hsat, fun C c hc => by
        simp only [teOf, lamsOf] at hc
        split at hc
        · cases hc
        rcases List.mem_append.mp hc with hc | hc
        · exact calledClauses_ok hty hS_sig hsat.1 hM.1.1
            (saysFail_of (failPairsOf_ok fun p hp => (hTr.fails p hp).2)) (hVal M hM hsat) c hc
        · have h := (hLam M hM hsat.1).2.2.1 C
          rcases List.mem_append.mp hc with hc | hc
          · exact lamEqOf_hold hty hsat.1 h.1 c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact etaClauses_hold hty hsat.1 (fun n hn => h.2.1 n (List.mem_append_right _ hn)) c hc
          · exact capClauses_hold hty hsat.1 h.2.2 (putDefCalls_called (G := G) (O := O) hty hsat.1 fun q hq => hVal M hM hsat q hq)
              (fun n hn => List.mem_append_right _ hn)
              (fun n hn => (List.mem_append.mp hn).elim (List.mem_append_right _) (List.mem_append_left _)) c hc,
      fun _ h => (by cases h),
      fun _ _ hN hCalls hz c hc => (List.mem_append.mp hc).elim
        (boundTypings_hold hO hTW hty hS_sig.data (foData_of_source hsrc) hTr hTysG hN (hCalls 1) _ c)
        (boundGuards_hold hO hTW hty hS_sig.data (foData_of_source hsrc) hTr hTysG hN (hCalls 1) hz c), hvals,
      fun x T h => chosenOf_ok hO hty hP.data hsat hvals x T (Inox.Typing.mem_of_lookup' h)⟩
  -- the typings of the variables of the query and the clauses of its witnesses hold in the intended
  -- models that take the arguments where function values aren't of their types
  have hX : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      WitsOk O R r L (witsOf R r L) M → CollsOk O R r L (collsOf R r L) M →
      DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) (quantSorts r) M →
      Inox.Rules.Silent (Inox.Rules.silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ intendedX R r L, __smtx_model_eval M c = SmtValue.Boolean true := by
    intro M hM hK hK' hdf hQ hsat
    have : GivenVals O R r L M :=
      { appsValued_of hO hRsp hTW hty hsrc hS_sig hP hTr hM.1.1 hdf with vals := hdf.vals }
    suffices hX : ∀ c ∈ plainX R r L, __smtx_model_eval M c = SmtValue.Boolean true from
      by
        have hE' : ∀ c ∈ (extend r.base r.fresh).map __eo_to_smt,
            __smtx_model_eval M c = SmtValue.Boolean true := fun _ hc => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          exact hsat.2 a ha
        have hcx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
        have hN := codeNoFailClauses_hold hO hTQ hty hS_sig hP hEnv hEB hM hcx hsat.1
          (nf := L.nf) fun p hp => (hTr.fails p hp).2
        exact fun c hc => (List.mem_append.mp hc).elim (hX c) fun hc => (List.mem_append.mp hc).elim
          (Inox.Rules.repClauses_sound hM c) fun hc => (List.mem_append.mp hc).elim (hN c)
          (Inox.Rules.failLevels_hold hty hsat.1 hE' (fun c hc => (List.mem_append.mp hc).elim (hX c)
            fun hc => (List.mem_append.mp hc).elim (hN c) fun hc => (List.mem_append.mp hc).elim
              (callNoFailClauses_hold hO hTQ hty hS_sig hP hEnv hEB hM hcx hsat.1 c)
              (Inox.Rules.silentClauses_hold hty hsat.1 hQ c)) c)
    refine withSel_hold hty hsat.1 (withAlias_hold hty hsat.1 (withCtors_hold hty hsat.1 hS_sig.data fun c hc => ?_))
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    obtain ⟨hLm, hLf, hLq, hLc⟩ := hLam M hM hsat.1
    have hJ := hVal M hM hsat
    have hBs := codeFailTerms_ok hTr hsat.1 hM.1.1 (hVls M hM hsat _ hJ)
      (zs := (lamTab R r L).run.map (·.code))
    have hgs := typedAll_ok hO hRsp hTW hty hsrc (ctorInj_link hlink) hP hTysG hTr hTV hM.1 hsat hit
      (hVls M hM hsat) hJ hBs (hRefs M hM hsat) hK hK'
      (defClauses_hold hO hty hS_sig hP hctx hJ) (sameFns_hold (r := r) (J := valuesOf R r L))
    rcases List.mem_append.mp hc with hc | hc
    · exact typInstX_hold hO hTW hit hTysG (hM.1.1 1) c hc
    rcases List.mem_append.mp hc with hc | hc
    swap
    · rcases List.mem_append.mp hc with hc | hc
      · exact blockClauses_hold hty hctx c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact noFailClauses_hold hO hty hS_sig hP hEnv htot hqs hCl hsat.1 hM.1.1 hM.1.2.1 hqp hM.1.2.2 c hc
      rcases List.mem_append.mp hc with hc | hc
      swap
      · rcases List.mem_append.mp hc with hc | hc
        · exact codeArgClauses_ok hO hRsp hTW hty hsrc hS_sig hP hTysG hTr hsat.1 hM.1
            (hVls M hM hsat _ hJ) hCl (hLf false) hLc hgs hK c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact dfltClauses_ok hO hRsp hTW hty hsrc hS_sig hP hTysG hTr hsat hM.1 hdf
            (hVls M hM hsat) hJ (ctorInj_link hlink) hgs c hc
        · exact lamEqCalls_hold hty hsat (fun c h => (List.mem_append.mp h).elim
              (fun h => Inox.Rules.lamEqClauses_hold hty hsat.1 (fun q1 h1 q2 h2 =>
                (hLq []).1 q1 (List.mem_append_left _ h1) q2 (List.mem_append_left _ h2)) c
                (List.mem_eraseDups.mp h))
              (fun h => (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim
                (etaClauses_hold hty hsat.1 (fun n hn => (hLq []).2.1 n (List.mem_append_left _ hn)) c)
                (capClauses_hold hty hsat.1 (hLq []).2.2 (putDefCalls_called (G := G) (O := O) hty hsat.1 fun q hq => hJ q hq) (fun n hn => List.mem_append_left _ hn)
                  (fun n hn => List.mem_append_left _ hn) c))
                ((hBt M hM hsat hdf.vals).lams _ c)))
            (callNoFailClauses_hold hO hTQ hty hS_sig hP hEnv hEB hM hctx hsat.1) c hc
      unfold witInsts at hc
      simp only at hc
      split at hc
      · cases hc
      exact (List.mem_append.mp hc).elim
        (altInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hctx
          (ratConsts_ok hty hEnv htot hM hctx) (valsOk_of hEnv htot hctx.vars) (hBt M hM hsat hdf.vals) _ c)
        fun hc => (List.mem_append.mp hc).elim
          (failInstClauses_hold hO hty hTQ hS_sig hP hEnv halls hqs hctx
          (ratConsts_ok hty hEnv htot hM hctx) (valsOk_of hEnv htot hctx.vars) (hBt M hM hsat hdf.vals) hCl _ c)
          (fun hc => (List.mem_append.mp hc).elim (fun hc => by
            split at hc
            · cases hc
            · exact bodyInstClauses_hold hO hty hTQ hS_sig hP hEB hctx.wf hctx.calls
                (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hctx)
                (ratConsts_ok hty hEnv htot hM hctx) (valsOk_of hEnv htot hctx.vars) (hBt M hM hsat hdf.vals) hCl _ c hc)
            fun hc => by
              split at hc
              · cases hc
              · exact cmpClauses_hold hty hsat.1 _ c hc)
    rcases List.mem_append.mp hc with hc | hc
    · exact typedAppsX_hold hO hRsp hTW hty hsrc hP hTysG hTr hM.1 hsat (hVls M hM hsat) hJ hBs hK hgs c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hEqs M hM hsat c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact typsX_hold hO hRsp hTW hit hty hsrc hP hTysG hTr hM.1 hsat.1 hTV
        (hVls M hM hsat _ hJ) hgs (appTermsOf_ok hty hsat.1 hJ) _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact codeFailClauses_ok hO hty hsrc hS_sig hP hTQ hEB hAns hFr hSA hTr hsat.1 hM.1.1
        (hVls M hM hsat _ hJ) hJ
        hCl hLm.runs (hLf true) c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact selClauses_hold hty hsat.1 c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact witClausesW_sound hEnv hM.1 hWv c hc
      · obtain ⟨w, hw, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨hw, hok⟩ := List.mem_filter.mp hw
        have hspec := witTsOf_spec hw
        have hV := hWv.2.2 _ w hok
        rcases List.mem_append.mp hc with hc | hc
        · split at hc
          · next ht =>
            cases List.mem_singleton.mp hc
            have hV := hWv.2.2 (witTOk R r L true w) w (by
              cases h : witTOk R r L true w
              · exact hok
              · exact h)
            rw [ht] at hV
            exact witClauseT_sound hO hty hS_sig (foData_of_source hsrc) hP hEnv hsat.1 hM.1 hspec hV
          · cases hc
        split at hc
        · cases hc
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          obtain ⟨hp, hn⟩ := List.mem_filter.mp hp
          have hfp := failPairsOf_ok (S := sigsR r) (fun p hp => (hTr.fails p hp).2) p hp
          have hpw : p.2 = w.app :=
            sig_eq_of_name hS_sig.nodup hfp.memH hspec.app (by simpa using hn)
          exact witClauseP_sound hO hty hS_sig (foData_of_source hsrc) hP hEnv hsat.1 hM.1 hM.1.1
            (F := p.1) (by rw [← hpw]; exact hfp) hspec hV
    · exact constSelects_hold hty hsat.1 (hM.1.1 2) hTr.consts (hVls M hM hsat _ hJ) _ c hc
  -- the models also read the symbols that the query doesn't constrain as false everywhere
  let K : SmtModel → Prop := fun M => (WitsOk O R r L (witsOf R r L) M ∧
      CollsOk O R r L (collsOf R r L) M ∧
      DefaultsOk G O (linkProgram R r L) (dataOf r) (sigsR r) (dfltV O R r L) (quantSorts r) M) ∧
    Inox.Rules.Silent (Inox.Rules.silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M
  have hKp : ∀ st ∈ r.fresh, KeepsConst K st.const := fun st hst s T hc M v h =>
    ⟨⟨witsOk_keeps st hst s T hc M v h.1.1, collsOk_keeps st hst s T hc M v h.1.2.1,
        keeps_defaults _ _ hapart st hst s T hc M v h.1.2.2⟩,
      Inox.Rules.silent_keeps st hst s T hc M v h.2⟩
  have hAv : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M → K M →
      GivenVals O R r L M := fun M hM hK =>
    { appsValued_of hO hRsp hTW hty hsrc hS_sig hP hTr hM.1.1 hK.1.2.2 with vals := hK.1.2.2.vals }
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
        (fun hc => (List.mem_append.mp hc).elim
          (fun hc => (List.mem_append.mp hc).elim (hX M hM.1 hM.2.1.1 hM.2.1.2.1 hM.2.1.2.2 hM.2.2 hsat c)
            fun hc => (List.mem_append.mp hc).elim (Inox.Rules.silentClauses_hold hty hsat.1 hM.2.2 c)
              fun hc => hPX M hsat.1 hM.1.1 hsat.2 c (List.mem_append_left _ hc))
          fun hc => hPX M hsat.1 hM.1.1 hsat.2 c (List.mem_append_right _ hc))
        (have := hAv M hM.1 hM.2
        withCtors_hold hty hsat.1 hS_sig.data
          (fun c hc => (List.mem_append.mp hc).elim
            (Inox.Rules.holds_lamFailClauses hC hM.1 (hLam M hM.1 hsat.1).1 hsat (hVal M hM.1 hsat) c)
            (Inox.Rules.holds_lamBodyClauses hC hM.1 (hLam M hM.1 hsat.1).1 hsat (hVal M hM.1 hsat) c)) c)) hall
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
          hbound hAdt hqs hqp htot (Inox.Rules.intendedCheckExt_of_any hin) hC hKp (fun M hM hK hw => have := hAv M hM hK; (hLam M hM hw).1)
          (fun M hM hK => hX M hM hK.1.1 hK.1.2.1 hK.1.2.2 hK.2) (te := teOf R r L) (fun h => h) hFC hCl
          (fun M hM hK hs => have := hAv M hM hK; hBt M hM hs hK.1.2.2.vals) ht with hcov | hhold
        · exact .inl hcov
        · exact .inr fun assums hsub M hM hsat =>
            hhold assums hsub M hM hsat)
      [] r.facts rfl (by rw [List.append_nil]; exact hfacts')
    simpa using this
  -- a model of the query takes these arguments and reads these symbols so
  intro M hA hdf hsat
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  obtain ⟨M1, hA1, hsat1, hQ, hdf1⟩ :=
    Inox.Rules.exists_silent hty hA hsat (fun _ _ => defaults_keeps _ _) hdf Inox.Rules.silents_ok
  obtain ⟨M', hA', hdf', hK, hsat', hQ'⟩ := wits_model hO hTW (dataOk_of_check hsrc'.1.1.1.1) hTr.typed
    (ws := witCands R r L (witNames r) (witTerms R r L)) (fun w hw M hM hwf hdf hok => by
      have := appsValued_of hO hRsp hTW hty hsrc hS_sig hP hTr hM.1 hdf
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
      · exact (hLr M hwf hM).1.wit hTW hok hp ht hd hy hE) hA1 hsat1 (fun _ _ => defaults_keeps _ _) hdf1 hQ
  obtain ⟨M', hA', hdf', hK, hK', hsat', hQ'⟩ := colls_model hO hTW (dataOk_of_check hsrc'.1.1.1.1) hTr.typed.inj.1 (es := collCands r L)
    hA' hK hsat' (fun _ _ => defaults_keeps _ _) hdf' hQ'
  exact Inox.Rules.no_agreeing_model_of_rulesITK_nf sound hO hTQ hty hS_sig hP hEnv
    hAccept hassums hcheck htrust hapart (Inox.Rules.intendedCheckExt_of_any hin) rfl rfl hbase hE hEB halls hcx rfl rfl hqs
    (fun _ => rfl) hbound (fun ht => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt ht)) (K := K)
    hKp
    (fun M hM hK => hX M hM hK.1.1 hK.1.2.1 hK.1.2.2 hK.2) hfacts M' hA' ⟨⟨hK, hK', hdf'⟩, hQ'⟩ hsat'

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

unseal Inox.Joined.Link.rtypSym in
theorem qtyOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (p : Ty × Ty × Inox.Lowered.LK × Option Id) :
    Link.qtyOk { R with interps := is } r L p = Link.qtyOk R r L p := by
  have eG (T : Ty) (g : Id) : L.qtyGuard { R with interps := is } r T g = L.qtyGuard R r T g := by
    unfold Link.qtyGuard
    rw [guardElem_interps]
    rfl
  obtain ⟨T, T', k, _ | g⟩ := p
  · rfl
  · unfold Link.qtyOk
    simp only [eG]
    rfl

/-- Where the input linked with the query (`linkCheck`) satisfies the rules theorem
in the intended model (`rulesCheck`), the input has no solution whose values are as the link says of
the arguments where function values differ (`WitFIn`), whatever the interpretations of its
uninterpreted functions. -/
theorem no_input_solution_rules [TypedLams] {O : Oracle} (sound : LogosSound) (hO : O.Sound)
    (hEC : O.ExtCoherent) (hRsp : O.Respects) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : predsCheckP (linkQuants R r L) r = true) (hrules : rulesCheck R r L = true)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hTQ : O.TypingWF (linkProgram R r L))
    (hgL : ∀ g ∈ r.guards, g ∈ L.guardSyms R r)
    (hRes : ByResults.on → ∀ is : List Interpretation, ResultsIf O { R with interps := is }.program)
    (hPL : perLinkOk R L = true) :
    ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      KeepsAdmitted O { R with interps := is }.program →
      O.TypesLams { R with interps := is }.program TypedLams.lams →
      InputRead.SelfsRefl O { R with interps := is } →
      ∀ vs, WitFIn O { R with interps := is } L vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW hKA hTl hself
  have : PerLink O { R with interps := is } L := perLink_of_check hO hTW InterpsOk.noOpaque (fun on => hRes on is hKA) (by
    rw [perLinkOk_interps]; exact hPL)
  let _ : Inox.Bridge.FunTyping := mkTyping (linkHs R r L)
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps, lemsCheck_interps, giOk_interps]
  have e3 := funTysOk_interps R is
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck typedCheckW
    have e := qtyOk_interps R is r L
    have e6 : selfsOk { R with interps := is } = selfsOk R := rfl
    simp only [sig_interps, refs_interps, invLowFn_interps, invLowFnA_interps, e6, funext e]
  have e5 : linkQuants { R with interps := is } r L = linkQuants R r L := by
    unfold linkQuants; rw [refs_interps]
  exact no_input_solution_rules_at sound hO hEC hRsp hty hAccept hassums htrust hsrc L
    (by rw [e5]; exact hplain) (by rw [rulesCheck_interps]; exact hrules) (by rw [e2]; exact hlink)
    (by rw [e4]; exact htyped) (by rw [e3]; exact hft) hself (by rw [fnTCheck_interps]; exact hfnT) rfl
    hit.typed hTW hTl (by rw [lp_interps]; exact hTQ) hgL

end

end Inox.Certify
