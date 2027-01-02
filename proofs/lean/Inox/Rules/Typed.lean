/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Theorem
public import Inox.Reached.Theorem
public import Inox.Reached.BodyInst2Sound
public import Inox.Reached.BodyCx
public import Inox.AdtTypings.Sound
public import Inox.Rules.Coverage.Subst
public import Inox.Rules.Coverage.Units
public import Inox.Rules.Coverage.Split
public import Inox.Rules.Coverage.Refute
public import Inox.Rules.Coverage.QueryFailures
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
# The rules theorem, generalized to typed queries, refinements, body quantifiers, and nested sets

Generalizes `Inox/Rules/Kinds.lean` and `Inox/Rules/Theorem.lean` beyond `Rf = []` / untyped
queries in the intended model (`Intended G O P D S Γ env r`):

- `reachedIT0` and `reachedIT`: add (`Rf = []`-guarded) `bodyInst` and `bodyInst2` over `pathsI r` and `callsI r`, plus the `substituted` instance wrappers;
- `queryIT`: the instances of the quantifiers of the query, for any `Rf` and `typed` (with `AdtOk` on the variables of
  the query), including `substitutedE` and `foldedE` wrappers around `instQuery`, and `assumedQuery`;
- `clausesOfIT` / `clausesIT`: add `typedFn` over `(pathsI r).defs` and the clauses `X`, which have
  the typings of the terms of the query;
- `coveredITX`: combines the source, axiom, reached, enables, query, and clause checks, given
  clauses `X` that hold in the intended models, such as those of the witnesses.

`ruleIT` makes these checks a `FactRule`, and `no_agreeing_model_of_rulesITK_nf` is the rules
theorem for it.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-- The clauses that the lemmas of the paths decide in the intended model, and (when `Rf = []`) function-body
quantifier instances (`bodyInst`, `bodyInst2`). -/
def reachedIT0 (r : TermSteps) (Rf : List Refinement)
    (φ : SmtTerm) : Bool :=
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ ||
    (Rf.isEmpty && p.bodyInst D S J φ) || (Rf.isEmpty && p.bodyInst2 D S J φ)

/-- `reachedIT0` directly or through an instance clause with its local definitions in place
(`substituted`). -/
def reachedIT (r : TermSteps) (Rf : List Refinement)
    (t : Term) : Bool :=
  reachedIT0 r Rf (__eo_to_smt t) ||
    ((substituted r).filter fun q => reachedIT0 r Rf q.2).any (fun q => decide (q.1 = t))

/-- The conjuncts of a conjunction of terms, through its nested `and`s. -/
def smtConjuncts : SmtTerm → List SmtTerm
  | .and a b => smtConjuncts a ++ smtConjuncts b
  | t => [t]

/-- The translations of the assumptions of `e`: those of its assumptions `assume(p, b)`, through
the assumptions and the bodies of its assumptions. -/
def asmTerms (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → List SmtTerm
  | .Assume p b => tr D S Γ p :: (asmTerms D S Γ p ++ asmTerms D S Γ b)
  | _ => []

/-- The conjuncts of the assumptions of the query that hold (`Paths.assumedQuery`), as clauses:
as Inox states the typing of a variable of the query that it inlines as an assumption of the
query, `assume(x ≠ 0 && …, …)`, of local symbols that it states equal to the variable. -/
def asmClauses (p : Paths) (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (qs : List Expr)
    (plain : Bool) : List SmtTerm :=
  (qs.flatMap (asmTerms D S Γ)).flatMap fun ψ =>
    if p.assumedQuery D S Γ qs plain (.imp (.Boolean true) ψ) then smtConjuncts ψ else []

/-- The clauses that the lemmas of the query decide in the intended model, generalized to arbitrary
refinements `Rf` and `typed`: `instQuery` (and, where `typed`, `orFailQuery`) directly or via
`substitutedE ++ foldedE`, and `assumedQuery`. -/
def queryIT (r : TermSteps) (Rf : List Refinement) (typed : Bool) (t : Term) : Bool :=
  let p := pathsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qs := queryEv r
  let Qs := Inox.Instantiate.quantifiers r.query
  let iq := fun t => p.instQuery D S Γ qs Qs Rf typed t ||
    typed && p.orFailQuery D S Γ qs Qs
      (((funEqs r).filter fun e => e.unfolds).map fun e => (sigOf e, bodyOf e))
      ((extend r.base r.fresh).map __eo_to_smt) t
  iq t ||
    ((substitutedE r ++ foldedE r).filter fun q =>
      decide (__eo_to_smt q.2.2 = q.2.1) && iq q.2.2).any
        (fun q => decide (q.1 = t)) ||
    p.assumedQuery D S Γ qs Rf.isEmpty (__eo_to_smt t)

/-- The facts that the lemmas of the sources, the paths, `Enables`, and the query cover in the
intended model, whatever the facts before them. -/
def baseCovIT (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (t : Term) : Bool :=
  (Sources.sourceFacts r).contains t || reachedIT r Rf t || enablesI r t || queryIT r Rf typed t

/-- The clauses that hold in the intended models of the clauses of the steps: the facts that the
lemmas cover, what the meanings of the steps say (`onlyClauses`), the refinements of the fields and
of the results of calls, and `X`. -/
def clausesOfIT (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm := []) : List SmtTerm :=
  let cov := baseCovIT r Rf typed
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter cov).map __eo_to_smt ++ onlyClauses r ++
    exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
    substClauses r cov ++
    asmClauses (pathsI r) D S Γ (queryEv r) Rf.isEmpty ++
    (if Rf.isEmpty then bodyCxClauses D S (pathsI r) (callsI r) r.fresh else []) ++ X

/-- The facts that follow from `clausesOfIT` directly, including `entailedBy`, `guardedSubst`,
`typedFn` over `(pathsI r).defs`, `plainSubst`, and the chains of clauses that make a literal true
under a blocker (`Coverage.hornFact`), also with the definitions of the steps in place
(`Coverage.hornSubst`), and unit propagation over true and false literals (`Coverage.unitFact`),
also by cases on the disjunctions of a failure (`Coverage.splitFact`), and by the parts of a
negated disjunction or implication once the definitions whose guards hold under the blocker are in
place (`Coverage.reachedSubst`), such as the root of the template of a query that negates a
quantifier, whose instance at the counterexample may fail. -/
def clausesBaseIT (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm) (t : Term) : Bool :=
  let C := clausesOfIT r Rf typed X
  Inox.entailedBy [] C r.baseLits (__eo_to_smt t) ||
    (guardedSubst r.fresh C r.baseLits t ||
      (typedFn r.fresh (pathsI r).defs r.baseLits (guardedSubst r.fresh C r.baseLits) t ||
        (plainSubst r.fresh C r.baseLits t ||
          (Coverage.hornFact C (__eo_to_smt t) || (Coverage.hornSubst r.fresh C t ||
            (Coverage.unitFact C (__eo_to_smt t) || (Coverage.splitFact C (__eo_to_smt t) ||
              Coverage.reachedSubst r.fresh (fun φ => Inox.entailedBy [] C r.baseLits φ) 8 t)))))))

/-- The facts that `clausesBaseIT` covers, and the guarded equations and conjunctions of Booleans
`(=> g (= a b))` and `(=> g (and a b))` whose parts `(=> g a)` and `(=> g b)` it covers, two levels
down (`Coverage.splitB`). -/
def clausesIT (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm) (t : Term) : Bool :=
  Coverage.splitB (clausesBaseIT r Rf typed X) 2 t

theorem clausesIT_of_base {r : TermSteps} {Rf : List Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term} (h : clausesBaseIT r Rf typed X t = true) :
    clausesIT r Rf typed X t = true := by
  simp [clausesIT, Coverage.splitB, h]

/-- The facts that the lemmas of the kinds cover in the intended model for arbitrary `Rf`, `typed`,
and extra clauses `X`. -/
def coveredITX (r : TermSteps) (Rf : List Refinement) (typed : Bool)
    (X : List SmtTerm) (t : Term) : Bool :=
  ((Sources.sourceFacts r).contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (reachedIT r Rf t ||
      (enablesI r t || (queryIT r Rf typed t || clausesIT r Rf typed X t)))

section Sound
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
/-- Non-function-typed variables (`AdtOkNF`) determine oracle typing for every type of `fixedTy`,
which are never function types (`fixedTy_ne_fun`), in any environment (`has_type_det_env`). -/
theorem hTy_of_adtOkNF {O : Oracle} (hTW : O.Answered) {P : Program} {Γ : List (Id × Ty)} {env : Env}
    (htys : env_types env = [])
    (hbound : ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : Inox.AdtTypings.AdtOkNF O P Γ env) :
    ∀ x A, fixedTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true := by
  intro x A hflat hx
  obtain ⟨w, hw⟩ := hbound x A hflat hx
  refine ⟨w, hw, ?_⟩
  cases env with
  | Env tys vars =>
    simp only [env_types] at htys
    subst htys
    exact has_type_det_env hTW [] vars w hflat (hAdt x A w hx hw (fixedTy_ne_fun hflat))

private theorem hTy_of_adtOk {O : Oracle} (hTW : O.Answered) {P : Program} {Γ : List (Id × Ty)} {env : Env}
    (htys : env_types env = [])
    (hbound : ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : Inox.AdtTypings.AdtOk O P Γ env) :
    ∀ x A, fixedTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true :=
  hTy_of_adtOkNF hTW htys hbound (Inox.AdtTypings.adtOkNF_of_adtOk hAdt)

private theorem eval_of_foldedE_intended [G.Reads] {r : TermSteps} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G O P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsI r) M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm × Term} (hq : q ∈ foldedE r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
  unfold foldedE at hq
  dsimp only at hq
  split at hq
  · cases hq
  · simp only [List.mem_flatMap] at hq
    obtain ⟨⟨defs, cs⟩, _, hq⟩ := hq
    dsimp only at hq
    split at hq
    · cases hq
    · simp only [List.mem_map, List.mem_filter] at hq
      obtain ⟨c', ⟨_, hnb⟩, rfl⟩ := hq
      refine (eval_subst2 ?_ hnb).symm
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
        obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp hf
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact foldOf_sound hO hty hS hP hE hM (foldOf_of_foldLook hf) (hsat.2 d (hsub hd.2))
      · obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp hb
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))

private theorem holds_reachedIT0 [G.Reads] (hO : O.Sound) (hTW : O.Answered)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e)
    {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M) (hJ : Inv G O P D S M (callsI r))
    {φ : SmtTerm} (h : reachedIT0 r Rf φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [reachedIT0, Bool.or_eq_true] at h
  subst hDr hSr hΓr
  rcases h with (((h | h) | h) | h) | h
  · exact unreach_sound hO hTW hty hS hP hEnv hC hJ h
  · exact guardedEq_sound hO hty hS hP hC hJ h
  · exact assumed_sound hO hty hS hP hC hEB hJ h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact bodyInst_sound hO hty hS hP (progPlain_programWithR_nil hpw h.1) hC hEB hJ h.2
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact bodyInst2_sound hO hty hS hP (progPlain_programWithR_nil hpw h.1) hC hEB hJ h.2

/-- A fact that `reachedIT` accepts holds in the intended models of the clauses before it. -/
theorem holds_reachedIT [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls)
    {t : Term} (h : reachedIT r Rf t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  have hC := ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hJ := inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hM hC
  simp only [reachedIT, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
    decide_eq_true_eq] at h
  rcases h with h | ⟨q, ⟨hq, hq0⟩, rfl⟩
  · exact holds_reachedIT0 hO hTW hty hS hP hpw hEnv hDr hSr hΓr hEB hC hJ h
  · rw [eval_of_substituted hty hsub hsat hq]
    exact holds_reachedIT0 hO hTW hty hS hP hpw hEnv hDr hSr hΓr hEB hC hJ hq0

set_option linter.internalConstructors false in
/-- A conjunct of a true conjunction is true. -/
theorem smtConjuncts_true {M : SmtModel} (ψ : SmtTerm) {φ : SmtTerm} (hm : φ ∈ smtConjuncts ψ)
    (h : __smtx_model_eval M ψ = .Boolean true) : __smtx_model_eval M φ = .Boolean true := by
  cases ψ with
  | and a b =>
    simp only [smtConjuncts, List.mem_append] at hm
    simp only [__smtx_model_eval] at h
    obtain ⟨ha, hb⟩ := Inox.and_eq_true h
    rcases hm with hm | hm
    · exact smtConjuncts_true a hm ha
    · exact smtConjuncts_true b hm hb
  | _ => simp only [smtConjuncts, List.mem_singleton] at hm; subst hm; exact h
termination_by sizeOf ψ

/-- The clauses of `asmClauses` hold in the models where the query has values. -/
theorem asmClauses_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P)
    {R : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D R eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env) {p : Paths} {M : SmtModel}
    (hM : Ctx G O P D S Γ env p M) {qs : List Expr}
    (hqs : ∀ q ∈ qs, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {c : SmtTerm} (hc : c ∈ asmClauses p D S Γ qs R.isEmpty) :
    __smtx_model_eval M c = SmtValue.Boolean true := by
  obtain ⟨ψ, -, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  · next ha =>
    have hA := assumedQuery_sound hO hty hS hP hpw hEnv hM hqs ha
    simp only [__smtx_model_eval] at hA
    rcases imp_true hA with h' | h'
    · cases h'
    · exact smtConjuncts_true ψ hc h'
  · cases hc

/-- A fact that `queryIT` accepts holds in the intended models of the clauses before it. -/
theorem holds_queryIT_nf [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {t : Term} (h : queryIT r Rf typed t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  have hC := ctx_intended hty hM hnd hsub hsat hbase hE halls
  have hTy : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true :=
    fun ht => hTy_of_adtOkNF hTW (htys ht) (hbound ht) (hAdt ht)
  simp only [queryIT, Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (H | ⟨q, ⟨hmem, he, H⟩, rfl⟩) | h
  · subst hDr hSr hΓr
    rcases H with h | H
    · exact instQuery_sound hO hTW hty hS hP hpw hEnv hC hqs hTy h
    · refine orFailQuery_sound hO hTW hty hS hP hpw hEnv hC hqs (hTy H.1) ?_ ?_ H.2
      · intro q hq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        obtain ⟨he, hr⟩ := List.mem_filter.mp he
        exact ⟨(hEB e he).1, hasBody_of_unfolds (hEB e he).2.1 hr,
          (hEB e he).2.2.1⟩
      · intro c hc
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hc
        exact hsat.2 t' (hsub ht')
  · have hC' : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsI r) M := hDr ▸ hSr ▸ hC
    have hs : __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact eval_of_substituted hty hsub hsat (substitutedE_sub hmem)
      · subst hDr hSr
        exact eval_of_foldedE_intended hO hty hS hP hEB hC' hsub hsat hmem
    rw [hs, ← he]
    subst hDr hSr hΓr
    rcases H with hi | H
    · exact instQuery_sound hO hTW hty hS hP hpw hEnv hC hqs hTy hi
    · refine orFailQuery_sound hO hTW hty hS hP hpw hEnv hC hqs (hTy H.1) ?_ ?_ H.2
      · intro q hq
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        obtain ⟨he, hr⟩ := List.mem_filter.mp he
        exact ⟨(hEB e he).1, hasBody_of_unfolds (hEB e he).2.1 hr,
          (hEB e he).2.2.1⟩
      · intro c hc
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hc
        exact hsat.2 t' (hsub ht')
  · subst hDr hSr hΓr
    exact assumedQuery_sound hO hty hS hP hpw hEnv hC hqs h

/-- A fact that `clausesBaseIT` accepts holds in the intended models of the clauses of the steps
where `clausesOfIT` holds. -/
theorem holds_clausesBaseIT (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps}
    {Rf : List Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (ht : clausesBaseIT r Rf typed X t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums)
    (hOnly : ∀ M, Good M → Satisfies M assums →
      ∀ st ∈ r.fresh, isEnablesStep st = false → st.Only M)
    (hDefs : ∀ M, Good M → Satisfies M assums →
      ∀ d ∈ (pathsI r).defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    (hC : ∀ M, Good M → Satisfies M assums → ∀ c ∈ clausesOfIT r Rf typed X,
      __smtx_model_eval M c = SmtValue.Boolean true) :
    Holds Good assums t := by
  intro M hM hsat
  have hK := kSound_baseLits hty hsat.1 fun u hu => hsat.2 u (hsub hu)
  simp only [clausesBaseIT, Bool.or_eq_true] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht
  · exact Inox.entailedBy_sound hty (eqs := []) (by intro e he; simp at he) hsat.1 (hC M hM hsat)
      hK ht
  · exact guardedSubst_sound hty hsub hsat (hC M hM hsat) hK ht
  · exact typedFn_sound hty hsat.1
      (fun st hst u hu => hsat.2 u (hsub (clause_mem_extend hst hu)))
      (hOnly M hM hsat) (hDefs M hM hsat) hK
      (fun _ h => guardedSubst_sound hty hsub hsat (hC M hM hsat) hK h) ht
  · exact plainSubst_sound hty hsub hsat (hC M hM hsat) hK ht
  · exact Coverage.hornFact_sound hty hsat.1 (hC M hM hsat) ht
  · exact Coverage.hornSubst_sound hty hsub hsat (hC M hM hsat) ht
  · exact Coverage.unitFact_sound hty hsat.1 (hC M hM hsat) ht
  · exact Coverage.splitFact_sound hty hsat.1 (hC M hM hsat) ht
  · exact Coverage.reachedSubst_sound hty hsub hsat
      (fun ψ h => Inox.entailedBy_sound hty (eqs := []) (by intro e he; simp at he) hsat.1
        (hC M hM hsat) hK h) ht

/-- A fact that `clausesIT` accepts holds in the intended models of the clauses of the steps
where `clausesOfIT` holds. -/
theorem holds_clausesIT (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps}
    {Rf : List Refinement} {typed : Bool}
    {X : List SmtTerm} {t : Term}
    (ht : clausesIT r Rf typed X t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums)
    (hOnly : ∀ M, Good M → Satisfies M assums →
      ∀ st ∈ r.fresh, isEnablesStep st = false → st.Only M)
    (hDefs : ∀ M, Good M → Satisfies M assums →
      ∀ d ∈ (pathsI r).defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    (hC : ∀ M, Good M → Satisfies M assums → ∀ c ∈ clausesOfIT r Rf typed X,
      __smtx_model_eval M c = SmtValue.Boolean true) :
    Holds Good assums t :=
  Coverage.splitB_sound hty (fun _ h => holds_clausesBaseIT hty h hsub hOnly hDefs hC) 2 t ht

/-- The facts that the lemmas of the kinds cover in the intended model with the refinements `Rf`
and the typings of the query (`coveredITX`), with the clauses `X` that hold in the
intended models that `K` selects. -/
def ruleIT [G.Reads] {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}
    {typed : Bool} (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    (K : SmtModel → Prop) (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) (X : List SmtTerm)
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    FactRule G O P D S Γ env r Rf where
  Good := K
  keeps := hK
  covers := coveredITX r Rf typed X
  sound := fun C t ht assums hsub => by
    have hTW := C.hTW
    have hnd := C.nodup
    obtain ⟨_, hO, _, hty, hS, hP, hEnv, _, _, _, _, _, hDr, hSr, hbase, hE, hEB, halls, hcx, hΓr,
      ⟨eqs, extra, fe, hpw⟩, hqs⟩ := C
    have hTy : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A → ∃ w,
        lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true :=
      fun ht => hTy_of_adtOkNF hTW (htys ht) (hbound ht) (hAdt ht)
    have hsub' : extend r.base r.fresh ⊆ assums :=
      fun a ha => hsub a (List.mem_append_left _ ha)
    simp only [coveredITX, Bool.or_eq_true] at ht
    rcases ht with (ht | ht) | ht | ht | ht | ht
    · intro M hMK hsat
      exact Sources.holds_sourceFact hO hty hS hP hE hMK.1
        ⟨hsat.1, fun u hu => hsat.2 u (hsub' hu)⟩ (List.contains_iff_mem.mp ht)
    · exact Sources.holds_axiom hty (fun M h hw hb => hcx M h.1 hw hb) ht hsub
    · intro M hMK hsat
      exact holds_reachedIT hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls
        ht hsub' M hMK.1 hsat
    · intro M hMK hsat
      exact holds_enablesI hO hTW hty hS hP hEnv hnd hbase hE halls
            ⟨hDr, hSr, hΓr, hqs, hEB⟩ ht hsub' M hMK.1 hsat
    · intro M hMK hsat
      exact holds_queryIT_nf hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls hqs
        htys hbound hAdt ht hsub' M hMK.1 hsat
    · refine holds_clausesIT hty ht hsub'
        (fun M hMK _ st hst _ => by
          have h := hMK.1.2.1 st hst
          cases st <;> first | exact h | simp_all [isEnablesStep])
        (fun M hMK hsat d hd =>
          (ctx_intended hty hMK.1 hnd hsub' hsat hbase hE halls).defs d hd)
        fun M hMK hsat c hc => ?_
      have hM := hMK.1
      have hKM := hMK.2
      have hC := ctx_intended hty hM hnd hsub' hsat hbase hE halls
      have hJ := inv_callsI hO hTW hty hS hP hEnv hDr hSr hEB hM hC
      have hext : ∀ u ∈ extend r.base r.fresh,
          __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true :=
        fun u hu => hsat.2 u (hsub' hu)
      have hbc : ∀ u, baseCovIT r Rf typed u = true →
          __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true := by
        intro u hu
        simp only [baseCovIT, Bool.or_eq_true] at hu
        rcases hu with ((hu | hu) | hu) | hu
        · exact Sources.holds_sourceFact hO hty hS hP hE hM ⟨hsat.1, hext⟩
            (List.contains_iff_mem.mp hu)
        · exact holds_reachedIT hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls
            hu hsub' M hM hsat
        · exact holds_enablesI hO hTW hty hS hP hEnv hnd hbase hE halls
            ⟨hDr, hSr, hΓr, hqs, hEB⟩ hu hsub' M hM hsat
        · exact holds_queryIT_nf hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls hqs
            htys hbound hAdt hu hsub' M hM hsat
      simp only [clausesOfIT, List.mem_append] at hc
      rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hu with hu | hu
        · exact hext u hu
        · exact hbc u (List.mem_filter.mp hu).2
      · exact onlyClauses_sound hty hnd hsub' hsat hM c hc
      · exact eval_exhaustClauses hty hsat.1 (hDr ▸ hS.data) _ c hc
      · simp only [valueClauses] at hc
        split at hc
        · cases hc
        · obtain ⟨u, hu, hc⟩ := List.mem_filterMap.mp hc
          split at hc
          swap
          · cases hc
          next hnb =>
          cases hc
          simp only [Bool.and_eq_true] at hnb
          have hσ : ∀ e ∈ valueBindings r.fresh, (Unreserved e.1 ∧ plainHead e.2.2 = true) ∧
              M.values (model_key e.1 e.2.1) = __smtx_model_eval M e.2.2 := by
            intro e he'
            obtain ⟨st, hst, hb⟩ := List.mem_filterMap.mp (List.mem_filter.mp he').1
            cases st <;> simp only [reduceCtorEq] at hb
            rename_i c' u'
            exact defBinding_sound hty hsat.1 hb
              (hext _ (clause_mem_extend (t := Extend.mkEq c' u') hst
                (List.mem_singleton.mpr rfl)))
          rw [eval_substN hσ _ _ hnb.2]
          exact hext u hu
      · simp only [substClauses, List.mem_map, List.mem_filter, Bool.or_eq_true,
          Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
        obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hc
        rw [← eval_of_substituted hty hsub' hsat hq]
        rcases hq' with hq' | hq'
        · exact hext _ hq'
        · exact hbc _ hq'
      · subst hDr hSr hΓr
        exact asmClauses_sound hO hty hS hP hpw hEnv hC hqs hc
      · split at hc
        · next hR =>
          subst hDr hSr
          refine bodyCxClauses_sound hO hty hS hP
            (progPlain_programWithR_nil hpw (List.isEmpty_iff.mp hR)) hC hEB hJ
            (fun k q ψ hst => ?_) hc
          have := hext _ (clause_mem_extend (t := Extend.mkImp ψ q) hst (List.mem_singleton.mpr rfl))
          simpa using this
        · cases hc
      · exact hX M hM hKM ⟨hsat.1, hext⟩ c hc

/-- The rules theorem in the intended model, generalized to arbitrary refinements `Rf`,
typed queries (`typed`, `AdtOkNF`),
invariant `K`, and extra clauses `X`. -/
theorem no_agreeing_model_of_rulesITK_nf [G.Reads] (sound : LogosSound) (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds)) (hcheck : closedCheck r = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheckExt r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G O P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G O P D S e)
    (halls : AllsOk G O P D S Γ env (pathsOf r).alls)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, fixedTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (coveredITX r Rf typed X) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rules
    ⟨sound, hO, hTW, hty, hS, hP, hEnv, ⟨certificate, checked, hAccept, hassums⟩, hcheck,
      htrust, hapart, hin, hDr, hSr, hbase, hE, hEB, halls, hcx, hΓr, ⟨eqs, extra, fe, hpw⟩, hqs⟩
    (ruleIT htys hbound hAdt K hK X hX) hfacts

end Sound

end Inox.Rules
