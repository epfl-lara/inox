/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Theorem
import Inox.Reached.Theorem
import Inox.Reached.BodyInst2Sound
import Inox.SetTypings.Nested
import Inox.AdtTypings.Sound

/-!
# The rules theorem, generalized to typed queries, refinements, body quantifiers, and nested sets

Generalizes `Inox/Rules/Kinds.lean` and `Inox/Rules/Theorem.lean` beyond `Rf = []` / untyped
queries in the intended model (`Intended G O P D S Γ env r`):

- `reachedIT0` and `reachedIT`: add `refined`, `refinedA`, and (`Rf = []`-guarded) `bodyInst` and
  `bodyInst2` over `pathsI r` and `callsI r`, plus the `substituted` instance wrappers;
- `queryIT`: generalizes `queryI` to arbitrary `Rf` and `typed` (with `AdtOk` on the variables of
  the query), including `substitutedE` and `foldedE` wrappers around `instQuery`, and `assumedQuery`;
- `refClausesI` and `clausesOfIT` / `clausesIT`: add `fieldClauses r Rf typed`, `refClausesI r Ra`,
  and `typedFn` over `(pathsI r).defs` and `refClausesI r Ra`;
- `coveredITX`, `coveredIT`, and `coveredITN`: combine the source, axiom, reached, enables, query,
  and clause checks, with `coveredITN` wrapping `coveredIT` in `Inox.SetTypings.setJustCoveredN`
  for nested sets of refined integers.

`ruleIT` makes these checks a `FactRule`, and `no_agreeing_model_of_rulesITK_nf`,
`no_agreeing_model_of_rulesIT` and `no_agreeing_model_of_rulesITN` establish intended-model
soundness for them.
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

/-- The clauses that the lemmas of the paths decide in the intended model, including result
refinements (`refined`), application refinements (`refinedA`), and (when `Rf = []`) function-body
quantifier instances (`bodyInst`, `bodyInst2`). -/
def reachedIT0 (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (Ra : List AppRef)
    (φ : SmtTerm) : Bool :=
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  p.unreach D S J φ || guardedEq p.eqs J φ || p.assumed D S J φ ||
    p.refined D S J Rr φ || p.refinedA D S Γ J Ra φ ||
    (Rf.isEmpty && p.bodyInst D S J φ) || (Rf.isEmpty && p.bodyInst2 D S J φ)

/-- `reachedIT0` directly or through an instance clause with its local definitions in place
(`substituted`). -/
def reachedIT (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (Ra : List AppRef)
    (t : Term) : Bool :=
  reachedIT0 r Rf Rr Ra (__eo_to_smt t) ||
    ((substituted r).filter fun q => reachedIT0 r Rf Rr Ra q.2).any (fun q => decide (q.1 = t))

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
refinements `Rf` and `typed`: `instQuery` directly or via `substitutedE ++ foldedE`, and
`assumedQuery`. -/
def queryIT (r : TermSteps) (Rf : List Refinement) (typed : Bool) (t : Term) : Bool :=
  let p := pathsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let qs := queryEv r
  let Qs := r.query.flatMap Inox.Instantiate.foralls
  p.instQuery D S Γ qs Qs Rf typed t ||
    ((substitutedE r ++ foldedE r).filter fun q =>
      decide (__eo_to_smt q.2.2 = q.2.1) && p.instQuery D S Γ qs Qs Rf typed q.2.2).any
        (fun q => decide (q.1 = t)) ||
    p.assumedQuery D S Γ qs Rf.isEmpty (__eo_to_smt t)

/-- The facts that the lemmas of the sources, the paths, `Enables`, and the query cover in the
intended model, whatever the facts before them. -/
def baseCovIT (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (t : Term) : Bool :=
  (Sources.sourceFacts r).contains t || reachedIT r Rf Rr Ra t || enablesI r t || queryIT r Rf typed t

/-- The refinements `Ra` of the results of the calls that the definitions of the steps name, under
the guards of guarded definitions of the steps, checked with `pathsI r` and `callsI r`. -/
def refClausesI (r : TermSteps) (Ra : List AppRef) : List SmtTerm :=
  if Ra.isEmpty then [] else
  let p := pathsI r
  let J := callsI r
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  let gs := (r.fresh.filterMap fun st => match st with
    | .defineGuarded _ g _ => some (__eo_to_smt g)
    | _ => none).eraseDups
  (Ra.flatMap fun e => p.defs.flatMap fun d =>
    if (match smtHead d.2 with
        | .UConst f _ => decide (f = nm e.g)
        | _ => false) then
      gs.map fun g =>
        let ss := selTermsA e.sels (e.xs.zip (smtArgs d.2))
        let φ := trP ((ss ++ e.xs.zip (smtArgs d.2)) ++ (e.y, d.2) :: outerTerms D Γ e.os) e.p
        SmtTerm.imp g (match e.d with
          | some q =>
            SmtTerm.or (.not (trP ((ss ++ e.xs.zip (smtArgs d.2)) ++ outerTerms D Γ e.os) q)) φ
          | none => φ)
    else []).filter (p.refinedA D S Γ J Ra)

/-- The clauses that hold in the intended models of the clauses of the steps: extending `clausesOfI`
with `fieldClauses r Rf typed` and `refClausesI r Ra`. -/
def clausesOfIT (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (X : List SmtTerm := []) : List SmtTerm :=
  let cov := baseCovIT r Rf Rr typed Ra
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  (extend r.base r.fresh ++ (r.facts ++ r.cxInst).filter cov).map __eo_to_smt ++ guardedTrueD r ++
    exhaustClauses D ((r.base ++ r.facts).map __eo_to_smt) ++ valueClauses r ++
    substClauses r cov ++ witClausesV r D S Γ true ++
    fieldClauses r Rf typed ++ refClausesI r Ra ++
    asmClauses (pathsI r) D S Γ (queryEv r) Rf.isEmpty ++ X

/-- The facts that follow from `clausesOfIT`, including `entailedBy`, `guardedSubst`, `typedFn`
over `(pathsI r).defs` and `refClausesI r Ra`, and `plainSubst`. -/
def clausesIT (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (X : List SmtTerm) (t : Term) : Bool :=
  let C := clausesOfIT r Rf Rr typed Ra X
  Inox.entailedBy [] C r.baseLits (__eo_to_smt t) ||
    (guardedSubst r.fresh C r.baseLits t ||
      (typedFn r.fresh (pathsI r).defs r.baseLits (refClausesI r Ra) t ||
        plainSubst r.fresh C r.baseLits t))

/-- The facts that the lemmas of the kinds cover in the intended model for arbitrary `Rf`, `Rr`,
`typed`, `Ra`, and extra clauses `X`. -/
def coveredITX (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (X : List SmtTerm) (t : Term) : Bool :=
  ((Sources.sourceFacts r).contains t || Sources.axiomB r (Sources.axiomSubst r t) t) ||
    (reachedIT r Rf Rr Ra t ||
      (enablesI r t || (queryIT r Rf typed t || clausesIT r Rf Rr typed Ra X t)))

/-- `coveredITX` without extra clauses (`X := []`). -/
def coveredIT (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (t : Term) : Bool :=
  coveredITX r Rf Rr typed Ra [] t

/-- `coveredITX` wrapped with nested-set refinement entailment (`Inox.SetTypings.setJustCoveredN`). -/
def coveredITNX (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (X : List SmtTerm) (qs : List (Id × Nat × Id × Expr)) (t : Term) : Bool :=
  Inox.SetTypings.setJustCoveredN r (Inox.SetTypings.nestZsOf qs) (coveredITX r Rf Rr typed Ra X) t

/-- `coveredIT` wrapped with nested-set refinement entailment (`Inox.SetTypings.setJustCoveredN`). -/
def coveredITN (r : TermSteps) (Rf : List Refinement) (Rr : List ResultRef) (typed : Bool)
    (Ra : List AppRef) (qs : List (Id × Nat × Id × Expr)) (t : Term) : Bool :=
  coveredITNX r Rf Rr typed Ra [] qs t

section Sound
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
/-- Non-function-typed variables (`AdtOkNF`) determine oracle typing for every flat type
(`flatTy`), since flat types are never function types (`flatTy_ne_fun`). -/
theorem hTy_of_adtOkNF {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {env : Env}
    (htys : env_types env = [])
    (hbound : ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : Inox.AdtTypings.AdtOkNF O P Γ env) :
    ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true := by
  intro x A hflat hx
  obtain ⟨w, hw⟩ := hbound x A hflat hx
  refine ⟨w, hw, ?_⟩
  cases env with
  | Env tys vars =>
    simp only [env_types] at htys
    subst htys
    exact has_type_vars_det vars [] w hflat (hAdt x A w hx hw (flatTy_ne_fun hflat))

private theorem hTy_of_adtOk {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {env : Env}
    (htys : env_types env = [])
    (hbound : ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : Inox.AdtTypings.AdtOk O P Γ env) :
    ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true :=
  hTy_of_adtOkNF htys hbound (Inox.AdtTypings.adtOkNF_of_adtOk hAdt)

/-- If the variables of `Γ` are bound via `bind_all`, each lookup in `Γ` succeeds in
`Env.Env [] bs`. -/
theorem bind_envBound {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs) :
    ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars (Env.Env [] bs)) x = .Ok w :=
  fun x A _ hx => bind_lookup_val Γ vs bs hbs x A hx

private theorem eval_of_foldedE_intended {r : TermSteps} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsI r) M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm × Term} (hq : q ∈ foldedE r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
  unfold foldedE at hq
  dsimp only at hq
  split at hq
  · cases hq
  · next hc =>
    have hR : realFreeB (dataOf r) = true := by
      cases h : realFreeB (dataOf r) <;> simp_all
    simp only [List.mem_flatMap] at hq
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
        exact foldOf_sound hO hty hS hP hE hR hM (foldOf_of_foldLook hf) (hsat.2 d (hsub hd.2))
      · obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp hb
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))

private theorem holds_reachedIT0 (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {M : SmtModel} (hC : Ctx G O P D S Γ env (pathsI r) M) (hJ : Inv G O P D S M (callsI r))
    {φ : SmtTerm} (h : reachedIT0 r Rf Rr Ra φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  simp only [reachedIT0, Bool.or_eq_true] at h
  subst hDr hSr hΓr
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact unreach_sound hO hTW hty hS hP hEnv hC hJ h
  · exact guardedEq_sound hO hty hS hP hC hJ h
  · exact assumed_sound hO hty hS hP hC hEB hJ h
  · exact refined_sound hO hTW hty hS hP hNA hEnv hC hJ hRr h
  · exact refinedA_sound hO hTW hty hS hP hEnv hC hJ hRa h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact bodyInst_sound hO hty hS hP (progPlain_programWithR_nil hpw h.1) hC hEB hJ h.2
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact bodyInst2_sound hO hty hS hP (progPlain_programWithR_nil hpw h.1) hC hEB hJ h.2

/-- A fact that `reachedIT` accepts holds in the intended models of the clauses before it. -/
theorem holds_reachedIT (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {t : Term} (h : reachedIT r Rf Rr Ra t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  have hC := ctx_intended hM hnd hsub hsat hbase hE halls
  have hJ := inv_intended hM
  simp only [reachedIT, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
    decide_eq_true_eq] at h
  rcases h with h | ⟨q, ⟨hq, hq0⟩, rfl⟩
  · exact holds_reachedIT0 hO hTW hty hS hP hpw hEnv hDr hSr hΓr hEB hRr hNA hRa hC hJ h
  · rw [eval_of_substituted hty hsub hsat hq]
    exact holds_reachedIT0 hO hTW hty hS hP hpw hEnv hDr hSr hΓr hEB hRr hNA hRa hC hJ hq0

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
theorem asmClauses_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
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
theorem holds_queryIT_nf (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {t : Term} (h : queryIT r Rf typed t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t := by
  intro M hM hsat
  have hC := ctx_intended hM hnd hsub hsat hbase hE halls
  have hTy : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
      lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true :=
    fun ht => hTy_of_adtOkNF (htys ht) (hbound ht) (hAdt ht)
  simp only [queryIT, Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with (h | ⟨q, ⟨hmem, he, hi⟩, rfl⟩) | h
  · subst hDr hSr hΓr
    exact instQuery_sound hO hTW hty hS hP hpw hEnv hC hqs hTy h
  · have hC' : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsI r) M := hDr ▸ hSr ▸ hC
    have hs : __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact eval_of_substituted hty hsub hsat (substitutedE_sub hmem)
      · subst hDr hSr
        exact eval_of_foldedE_intended hO hty hS hP hEB hC' hsub hsat hmem
    rw [hs, ← he]
    subst hDr hSr hΓr
    exact instQuery_sound hO hTW hty hS hP hpw hEnv hC hqs hTy hi
  · subst hDr hSr hΓr
    exact assumedQuery_sound hO hty hS hP hpw hEnv hC hqs h

/-- A fact that `queryIT` accepts holds in the intended models of the clauses before it. -/
theorem holds_queryIT (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hnd : (targetsOf r.fresh).Nodup)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {t : Term} (h : queryIT r Rf typed t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums) :
    Holds (Intended G O P D S Γ env r) assums t :=
  holds_queryIT_nf hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls hqs
    htys hbound (fun ht => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt ht)) h hsub

private theorem refClausesI_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra) {M : SmtModel}
    (hC : Ctx G O P D S Γ env (pathsI r) M) (hJ : Inv G O P D S M (callsI r))
    {c : SmtTerm} (hc : c ∈ refClausesI r Ra) :
    __smtx_model_eval M c = SmtValue.Boolean true := by
  unfold refClausesI at hc
  split at hc
  · cases hc
  · subst hDr hSr hΓr
    exact refinedA_sound hO hTW hty hS hP hEnv hC hJ hRa (List.mem_filter.mp hc).2

/-- A fact that `clausesIT` accepts holds in the intended models of the clauses of the steps
where `clausesOfIT` and `refClausesI` hold. -/
theorem holds_clausesIT (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps}
    {Rf : List Refinement} {Rr : List ResultRef} {typed : Bool} {Ra : List AppRef}
    {X : List SmtTerm} {t : Term}
    (ht : clausesIT r Rf Rr typed Ra X t = true) {assums : List Term}
    (hsub : extend r.base r.fresh ⊆ assums)
    (hOnly : ∀ M, Good M → Satisfies M assums →
      ∀ st ∈ r.fresh, isEnablesStep st = false → st.Only M)
    (hDefs : ∀ M, Good M → Satisfies M assums →
      ∀ d ∈ (pathsI r).defs, __smtx_model_eval M (.eq d.1 d.2) = SmtValue.Boolean true)
    (hRefs : ∀ M, Good M → Satisfies M assums →
      ∀ c ∈ refClausesI r Ra, __smtx_model_eval M c = SmtValue.Boolean true)
    (hC : ∀ M, Good M → Satisfies M assums → ∀ c ∈ clausesOfIT r Rf Rr typed Ra X,
      __smtx_model_eval M c = SmtValue.Boolean true) :
    Holds Good assums t := by
  intro M hM hsat
  have hK := kSound_baseLits hty hsat.1 fun u hu => hsat.2 u (hsub hu)
  simp only [clausesIT, Bool.or_eq_true] at ht
  rcases ht with ht | ht | ht | ht
  · exact Inox.entailedBy_sound hty (eqs := []) (by intro e he; simp at he) hsat.1 (hC M hM hsat)
      hK ht
  · exact guardedSubst_sound hty hsub hsat (hC M hM hsat) hK ht
  · exact typedFn_sound hty hsat.1
      (fun st hst u hu => hsat.2 u (hsub (clause_mem_extend hst hu)))
      (hOnly M hM hsat) (hDefs M hM hsat) hK (hRefs M hM hsat) ht
  · exact plainSubst_sound hty hsub hsat (hC M hM hsat) hK ht

/-- The facts that the lemmas of the kinds cover in the intended model with the refinements `Rf`,
`Rr` and `Ra` and the typings of the query (`coveredITX`), with the clauses `X` that hold in the
intended models that `K` selects. -/
def ruleIT {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {Rf : List Refinement}
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool} (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    (K : SmtModel → Prop) (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) (X : List SmtTerm)
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    FactRule G O P D S Γ env r Rf where
  Good := K
  keeps := hK
  covers := coveredITX r Rf Rr typed Ra X
  sound := fun C t ht assums hsub => by
    obtain ⟨PW, hTW⟩ := C.hTW
    have hnd := C.nodup
    obtain ⟨_, hO, _, hty, hS, hP, hEnv, _, _, _, _, _, hDr, hSr, hbase, hE, hEB, halls, hcx, hΓr,
      hWv, ⟨eqs, extra, fe, hpw⟩, hqs⟩ := C
    have hTy : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A → ∃ w,
        lookup_var (env_vars env) x = .Ok w ∧ O.DetC QEquiv.SQ (.has_type P env w A) true :=
      fun ht => hTy_of_adtOkNF (htys ht) (hbound ht) (hAdt ht)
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
        hRr hNA hRa ht hsub' M hMK.1 hsat
    · intro M hMK hsat
      exact holds_enablesI hO hTW hty hS hP hEnv hnd hbase hE halls ht hsub' M hMK.1 hsat
    · intro M hMK hsat
      exact holds_queryIT_nf hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls hqs
        htys hbound hAdt ht hsub' M hMK.1 hsat
    · refine holds_clausesIT hty ht hsub'
        (fun M hMK _ st hst _ => by
          have h := hMK.1.2 st hst
          cases st <;> first | exact h | simp_all [isEnablesStep])
        (fun M hMK hsat d hd =>
          (ctx_intended hMK.1 hnd hsub' hsat hbase hE halls).defs d hd)
        (fun M hMK hsat c hc =>
          refClausesI_sound hO hTW hty hS hP hEnv hDr hSr hΓr hRa
            (ctx_intended hMK.1 hnd hsub' hsat hbase hE halls)
            (inv_intended hMK.1) hc)
        fun M hMK hsat c hc => ?_
      have hM := hMK.1
      have hKM := hMK.2
      have hC := ctx_intended hM hnd hsub' hsat hbase hE halls
      have hJ := inv_intended hM
      have hext : ∀ u ∈ extend r.base r.fresh,
          __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true :=
        fun u hu => hsat.2 u (hsub' hu)
      have hbc : ∀ u, baseCovIT r Rf Rr typed Ra u = true →
          __smtx_model_eval M (__eo_to_smt u) = SmtValue.Boolean true := by
        intro u hu
        simp only [baseCovIT, Bool.or_eq_true] at hu
        rcases hu with ((hu | hu) | hu) | hu
        · exact Sources.holds_sourceFact hO hty hS hP hE hM ⟨hsat.1, hext⟩
            (List.contains_iff_mem.mp hu)
        · exact holds_reachedIT hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls
            hRr hNA hRa hu hsub' M hM hsat
        · exact holds_enablesI hO hTW hty hS hP hEnv hnd hbase hE halls hu hsub' M hM hsat
        · exact holds_queryIT_nf hO hTW hty hS hP hpw hEnv hDr hSr hΓr hnd hbase hE hEB halls hqs
            htys hbound hAdt hu hsub' M hM hsat
      simp only [clausesOfIT, List.mem_append] at hc
      rcases hc with ((((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
        rcases List.mem_append.mp hu with hu | hu
        · exact hext u hu
        · exact hbc u (List.mem_filter.mp hu).2
      · exact guardedTrueD_sound hty hsub' hsat
          (fun st hst _ => by
            have h := hM.2 st hst
            cases st <;> first | exact h | simp_all [isEnablesStep]) c hc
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
        exact witClausesV_sound hS hP hty hEnv hM.1 hsat.1 (fun _ => hWv) c hc
      · subst hDr hSr hΓr
        exact fieldClauses_sound hO hTW hty hS hpw hsat.1 hEnv hM.1.2.1 hTy hEB hM.1.1 hc
      · exact refClausesI_sound hO hTW hty hS hP hEnv hDr hSr hΓr hRa hC hJ hc
      · subst hDr hSr hΓr
        exact asmClauses_sound hO hty hS hP hpw hEnv hC hqs hc
      · exact hX M hM hKM ⟨hsat.1, hext⟩ c hc

/-- The rules theorem in the intended model, generalized to arbitrary refinements `Rf`,
result refinements `Rr`, typed queries (`typed`, `AdtOkNF`), application refinements `Ra`,
invariant `K`, and extra clauses `X`. -/
theorem no_agreeing_model_of_rulesITK_nf (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {K : SmtModel → Prop} (hK : ∀ st ∈ r.fresh, KeepsConst K st.const) {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → K M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (coveredITX r Rf Rr typed Ra X) (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → K M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rules
    ⟨sound, hO, ⟨PW, hTW⟩, hty, hS, hP, hEnv, ⟨certificate, checked, tups, fns, gs, hAccept, hr⟩, hcheck,
      htrust, hapart, hin, hDr, hSr, hbase, hE, hEB, halls, hcx, hΓr, hWv, ⟨eqs, extra, fe, hpw⟩, hqs⟩
    (ruleIT hRr hNA htys hbound hAdt hRa K hK X hX) hfacts

/-- `no_agreeing_model_of_rulesITK_nf` where every intended model counts (`K := fun _ => True`,
`X := []`). -/
theorem no_agreeing_model_of_rulesIT_nf (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredIT r Rf Rr typed Ra)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := fun M hA =>
  no_agreeing_model_of_rulesITK_nf sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr
    hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hRr hNA htys hbound hAdt hRa
    (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (X := [])
    (fun _ _ _ _ c hc => by simp at hc)
    (factsHoldExcept_mono (fun M hM => hM.1) (fun _ h => h) hfacts) M hA trivial

/-- `no_agreeing_model_of_rulesITK_nf`, of `AdtOk`, where every intended model counts (`K := fun _ => True`,
`X := []`). -/
theorem no_agreeing_model_of_rulesIT (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredIT r Rf Rr typed Ra)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesIT_nf sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin hDr
    hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hRr hNA htys hbound
    (fun ht => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt ht)) hRa hfacts

omit [FunTyping] [FunCodes] in
private theorem trV_nestV {fc1 fc2 : FunCodes} {D : List Data} {ρ : List (Id × Value)}
    {y : Id} {e : Expr} : ∀ k v, Inox.SetTypings.NestV k ρ y e v →
    @trV fc1 D v = @trV fc2 D v
  | 0, _, ⟨_, ws, rfl, hws⟩ => by
    have hwl : @trVl fc1 D ws = @trVl fc2 D ws := by
      rw [@trVl_eq fc1, @trVl_eq fc2]
      exact List.map_congr_left fun u hu => by
        obtain ⟨⟨_, rfl⟩, -⟩ := hws u hu
        rfl
    simp only [trV, hwl]
  | k + 1, _, ⟨_, ws, rfl, hws⟩ => by
    have hwl : @trVl fc1 D ws = @trVl fc2 D ws := by
      rw [@trVl_eq fc1, @trVl_eq fc2]
      exact List.map_congr_left fun u hu => trV_nestV k u (hws u hu)
    simp only [trV, hwl]

/-- In an agreeing model whose nested sets `qs`, of their types in `Γ`, satisfy `SetOkN`, the
constants of `nestZsOf qs` hold their depths (`NHold`). -/
theorem nHold_of_qs_env {D : List Data} {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    {qs : List (Id × Nat × Id × Expr)} (hV : VarsOk D Γ env M)
    (hΓ : ∀ q k y e, (q, k, y, e) ∈ qs → Γ.lookup q = some (Inox.SetTypings.setTyN k))
    (hset : Inox.SetTypings.SetOkN env qs) :
    Inox.SetTypings.NHold M (Inox.SetTypings.nestZsOf qs) := by
  intro r hr
  obtain ⟨⟨q, k, y, e⟩, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨v, hl, hv⟩ := hset q k y e hm
  have hev := hV q _ (hΓ q k y e hm) _ hl
  rw [Inox.SetTypings.trT_setTyN] at hev
  refine ⟨[], .nil, ?_⟩
  show Inox.SetTypings.NestOk (k + 1) [] y e
    (__smtx_model_eval M (.UConst (nm q) (Inox.SetTypings.smtSetN k)))
  rw [hev, @trV_nestV _ FunCodes.classes D [] y e k v hv]
  exact (Inox.SetTypings.nestOk_of_nestV D M.usortDom k v hv).2

/-- Where the sets `nzs` are of their depths in the intended models, the facts that
`setJustCoveredN` doesn't cover hold there as those that `covered` doesn't. -/
theorem factsHold_of_setJustifiedN_intended (hty : LogosTyping) {G : Graph}
    {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {env : Env}
    {r : TermSteps} {covered : Term → Bool} {K : SmtModel → Prop}
    {nzs : List Inox.SetTypings.NRef}
    (hN : ∀ M, Agrees G O P D S Γ env M → model_wf M → Inox.SetTypings.NHold M nzs)
    (h : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      (Inox.SetTypings.setJustCoveredN r nzs covered) (extend r.base r.fresh) r.facts) :
    FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ K M)
      covered (extend r.base r.fresh) r.facts := by
  have := Inox.Justified.factsHoldExcept_weaken (cov1 := covered)
    (cov2 := Inox.SetTypings.setJustCoveredN r nzs covered)
    (base := extend r.base r.fresh) (L := r.facts)
    (Good := fun M => Intended G O P D S Γ env r M ∧ K M)
    (fun t ht => by
      simp only [Inox.SetTypings.setJustCoveredN, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · exact .inl ht
      · refine .inr fun assums hsub M hM hsat => ?_
        exact Inox.SetTypings.setCoveredByN_sound hty hsat.1 (hN M hM.1.1 hsat.1)
          (fun a ha => hsat.2 a (hsub a ha)) ht)
    [] r.facts (by simp) (by simpa using h)
  simpa using this

/-- `no_agreeing_model_of_rulesITK_nf` (`K := fun _ => True`, with extra clauses `X`) with nested
sets `qs` of refined integers at any depth (`setTyN k`) whose members satisfy their predicates
(`Inox.SetTypings.SetOkN`). -/
theorem no_agreeing_model_of_rulesITN_nf (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOkNF O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {qs : List (Id × Nat × Id × Expr)}
    (hqsN : ∀ q k y e, (q, k, y, e) ∈ qs → Γ.lookup q = some (Inox.SetTypings.setTyN k))
    (hSetN : Inox.SetTypings.SetOkN env qs)
    {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredITNX r Rf Rr typed Ra X qs)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base := by
  have hfacts' : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ True)
      (coveredITNX r Rf Rr typed Ra X qs) (extend r.base r.fresh) r.facts :=
    factsHoldExcept_mono (fun _ h => h.1) (fun _ h => h) hfacts
  have hcov : FactsHoldExcept (fun M => Intended G O P D S Γ env r M ∧ True)
      (coveredITX r Rf Rr typed Ra X) (extend r.base r.fresh) r.facts :=
    factsHold_of_setJustifiedN_intended hty
      (fun _ hA _ => nHold_of_qs_env hA.2.1 hqsN hSetN) hfacts'
  exact fun M hA => no_agreeing_model_of_rulesITK_nf sound hO hTW hty hS hP hEnv hAccept hr hcheck
    htrust hapart hin hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hRr hNA htys hbound hAdt hRa
    (K := fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (X := X)
    (fun M hM _ hsat => hX M hM hsat) hcov M hA trivial

/-- `no_agreeing_model_of_rulesIT` (with extra clauses `X`) with nested sets `qs` of refined
integers at any depth (`setTyN k`) whose members satisfy their predicates
(`Inox.SetTypings.SetOkN`). -/
theorem no_agreeing_model_of_rulesITN (sound : LogosSound) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints} {gs : List String}
    (hr : termSteps checked tups fns gs = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true) (hin : intendedCheck r = true)
    (hDr : D = dataOf r) (hSr : S = sigsR r)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (QTyped O P D T ∨ QGuarded G O P D env x T b) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hcx : ∀ M, Intended G O P D S Γ env r M → model_wf M →
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) →
      Justified.CxOk r M)
    (hΓr : Γ = varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (hWv : WitsV G O P D S Γ env r)
    {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    (hpw : P = programWithR D Rf eqs extra fe)
    (hqs : ∀ q ∈ queryEv r, (∃ q', QTy D S Γ q q') ∧ ∃ n v, feval G O P n env q = .Ok v)
    {Rr : List ResultRef} (hRr : RrOk G O P D S Rr) (hNA : Rr ≠ [] → NoApp S)
    {typed : Bool}
    (htys : typed = true → env_types env = [])
    (hbound : typed = true → ∀ x A, flatTy A = true → Γ.lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hAdt : typed = true → Inox.AdtTypings.AdtOk O P Γ env)
    {Ra : List AppRef} (hRa : RaOk G O P D S env Ra)
    {qs : List (Id × Nat × Id × Expr)}
    (hqsN : ∀ q k y e, (q, k, y, e) ∈ qs → Γ.lookup q = some (Inox.SetTypings.setTyN k))
    (hSetN : Inox.SetTypings.SetOkN env qs)
    {X : List SmtTerm}
    (hX : ∀ M, Intended G O P D S Γ env r M → Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true)
    (hfacts : FactsHoldExcept (Intended G O P D S Γ env r) (coveredITNX r Rf Rr typed Ra X qs)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base :=
  no_agreeing_model_of_rulesITN_nf sound hO hTW hty hS hP hEnv hAccept hr hcheck htrust hapart hin
    hDr hSr hbase hE hEB halls hcx hΓr hWv hpw hqs hRr hNA htys hbound
    (fun ht => Inox.AdtTypings.adtOkNF_of_adtOk (hAdt ht)) hRa hqsN hSetN hX hfacts

end Sound

end Inox.Rules
