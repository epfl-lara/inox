/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Model
public import Inox.QuantSubst
public import Inox.SubstVar
public import Inox.Props
public import Inox.ExprEq
public import Inox.InvTypes
public import Inox.Source
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The clauses of the predicates of the query

A certificate unfolds a call `(p us)` of a predicate into symbols that name parts of its body: a fact
such as `(=> g (= (p us) c))`, where the steps define `c` by cases, name a quantifier of the body by
its instance `ψ` at a counterexample `k` (a `defineGuarded` step), and make `k` a counterexample (a
`skolem` step). Such a fact follows, by the entailment of `Inox.Refute`, from the clauses of the steps
and from those of `predClauses`: `(= (p us) body[us])`, for the calls whose arguments have values of the
types of the parameters, of the predicates whose calls to such arguments give a truth value
(`PredTotal tot`, for the predicates that `tot` marks). An argument is a constant of a variable of the
query, of any type, or a term of the sort of its type, for the types whose sorts have no other values than
those of the type (`argsB`). The quantifiers of the body that steps give counterexamples to, up to the
names of their variables, are replaced by their instances there (`nameQuants`), which have the same
truth: the clauses have no binders then, and the entailment reads no others.

So nothing is asked of the shape of the body, nor of that of the facts. `predClauses_hold`: in a model
where the calls of the functions and of the predicates and the variables agree, and where the clauses of the
steps hold, these clauses hold.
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

variable [FunTyping] [FunCodes]

/-! ## Quantifiers up to the name of their variable -/

theorem push_setConst (M : SmtModel) (k : native_String) (U : SmtType) (v : SmtValue)
    (z : native_String) (T : SmtType) (w : SmtValue) :
    native_model_push (setConst k U M v) z T w = setConst k U (native_model_push M z T w) v := by
  simp only [native_model_push, setConst]
  congr 1
  funext key
  by_cases h1 : key = model_key k U
  · subst h1
    simp [model_key]
  · simp [h1]

/-- Two terms without binders have the same value with their variables `s1` and `s2` bound to a
value where their instances at a constant that they don't mention are the same. -/
theorem eval_push_alpha {s1 s2 : native_String} {T : SmtType} {b1 b2 : SmtTerm}
    (hb1 : noBinder b1 = true) (hb2 : noBinder b2 = true) {kn : native_String}
    (hk : Unreserved kn) (hm1 : mentions kn T b1 = false) (hm2 : mentions kn T b2 = false)
    (he : substVar s1 T (.UConst kn T) b1 = substVar s2 T (.UConst kn T) b2) (M : SmtModel)
    (w : SmtValue) :
    __smtx_model_eval (native_model_push M s1 T w) b1 =
      __smtx_model_eval (native_model_push M s2 T w) b2 := by
  have key : ∀ s b, noBinder b = true → mentions kn T b = false →
      __smtx_model_eval (native_model_push M s T w) b =
        __smtx_model_eval (setConst kn T M w) (substVar s T (.UConst kn T) b) := by
    intro s b hb hm
    rw [eval_substVar s T rfl rfl _ b hb, eval_setConst_self, push_setConst,
      eval_setConst hk _ _ _ hm]
  rw [key s1 b1 hb1 hm1, key s2 b2 hb2 hm2, he]

/-- Two universal quantifiers whose bodies have no binders have the same value where their
instances at a constant that they don't mention are the same. -/
theorem eval_forall_alpha {s1 s2 : native_String} {T : SmtType} {b1 b2 : SmtTerm}
    (hb1 : noBinder b1 = true) (hb2 : noBinder b2 = true) {kn : native_String}
    (hk : Unreserved kn) (hm1 : mentions kn T b1 = false) (hm2 : mentions kn T b2 = false)
    (he : substVar s1 T (.UConst kn T) b1 = substVar s2 T (.UConst kn T) b2) (M : SmtModel) :
    __smtx_model_eval M (.not (.exists s1 T (.not b1))) =
      __smtx_model_eval M (.not (.exists s2 T (.not b2))) := by
  have h := eval_push_alpha hb1 hb2 hk hm1 hm2 he M
  simp only [__smtx_model_eval]
  classical
  congr 1
  exact dite_congr (by simp only [h]) (fun _ => rfl) (fun _ => rfl)

/-- The name of the constant at which `sameForallB` compares the instances of two quantifiers. -/
def alphaName : native_String := SmtEval.native_string_lit "alpha!k"

/-- The terms `q` and `q'` are the same, or universal quantifiers of the same sort whose bodies have
no binders and the same instances at a constant that they don't mention. -/
def sameForallB (q q' : SmtTerm) : Bool :=
  decide (q = q') || match q, q' with
    | .not (.exists s1 T1 (.not b1)), .not (.exists s2 T2 (.not b2)) =>
      decide (T1 = T2) && noBinder b1 && noBinder b2 && decide (Unreserved alphaName) &&
        !mentions alphaName T1 b1 && !mentions alphaName T1 b2 &&
        decide (substVar s1 T1 (.UConst alphaName T1) b1 = substVar s2 T1 (.UConst alphaName T1) b2)
    | _, _ => false

theorem sameForallB_sound {q q' : SmtTerm} (h : sameForallB q q' = true) (M : SmtModel) :
    __smtx_model_eval M q = __smtx_model_eval M q' := by
  unfold sameForallB at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [of_decide_eq_true h]
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hT, hb1⟩, hb2⟩, hk⟩, hm1⟩, hm2⟩, he⟩ := h
    subst hT
    exact eval_forall_alpha hb1 hb2 hk hm1 hm2 he M
  · cases h

/-! ## The check -/

/-- The right side of an equation. -/
def rhsOf (e : Equation) : SmtTerm :=
  match __eo_to_smt e.term with
  | .eq _ rhs => rhs
  | t => t

/-- The terms `us` have values of the types of the parameters `ps`: each is the constant of a variable of
`Γ` of the type, or of the sort of the type, where the values of this sort are those of values of the
type (`typed_invB`). -/
def argsB (D : List Data) (Γ : List (Id × Ty)) : List (Id × Ty) → List SmtTerm → Bool
  | [], [] => true
  | p :: ps, u :: us =>
    (Γ.any (fun q => match Γ.lookup q.1 with
      | some T => tyBeq T p.2 && decide (u = .UConst (nm q.1) (trT D T))
      | none => false) ||
      (kind D p.2).isSome && invTyB D p.2 && decide (__smtx_typeof u = trT D p.2)) &&
    argsB D Γ ps us
  | _, _ => false

/-- The body of the predicate that `a` calls, at the arguments of `a`, where the predicate is that of an
equation of `eqs` that `tot` marks and the arguments have values of the types of its parameters. -/
def callBodies (D : List Data) (Γ : List (Id × Ty)) (eqs : List Equation) (tot : Id → Bool)
    (a : SmtTerm) : List SmtTerm :=
  (eqs.filter fun e =>
    (sigOf e).prop && tot (sigOf e).name && decide (smtHead (lhsOf e) = smtHead a) &&
      paramsB e.params (smtArgs a) && (smtArgs a).all noVarB &&
      argsB D Γ (sigOf e).params (smtArgs a) && quantOnly (rhsOf e)).map fun e =>
    substSmt (bindParams e.params (smtArgs a)) (rhsOf e)

/-- The quantifiers of the `skolem` steps of `r`, with their instances at the counterexamples. -/
def skolemQuants (r : TermSteps) : List (Term × Term) :=
  r.fresh.filterMap fun st => match st with
    | .skolem _ q ψ =>
      if Instantiate.instanceOf q ψ && decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
          decide (__smtx_typeof (__eo_to_smt q) = .Bool) then some (q, ψ) else none
    | _ => none

/-- `t` with each of the quantifiers that its connectives join and that `Q` has, up to the name of its
variable, replaced by its instance. -/
def nameQuants (Q : List (Term × Term)) : SmtTerm → SmtTerm
  | .exists s T b =>
    match Q.find? fun q => sameForallB (.not (.exists s T b)) (__eo_to_smt q.1) with
    | some q => .not (__eo_to_smt q.2)
    | none => .exists s T b
  | .not a => .not (nameQuants Q a)
  | .and a b => .and (nameQuants Q a) (nameQuants Q b)
  | .or a b => .or (nameQuants Q a) (nameQuants Q b)
  | .imp a b => .imp (nameQuants Q a) (nameQuants Q b)
  | .eq a b => .eq (nameQuants Q a) (nameQuants Q b)
  | .ite c a b => .ite (nameQuants Q c) (nameQuants Q a) (nameQuants Q b)
  | t => t

/-- The clauses of the calls of predicates among the terms `ts`: each has the truth of its body at the
arguments, with the quantifiers that the steps of `r` give counterexamples to as their instances. -/
def predClauses (r : TermSteps) (tot : Id → Bool) (ts : List SmtTerm) : List SmtTerm :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Q := skolemQuants r
  ts.flatMap fun a => (callBodies (dataOf r) Γ r.equations tot a).map fun b => .eq a (nameQuants Q b)

/-! ## Soundness -/

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D S) in
/-- What the rule needs of the equations of the predicates: each is that of a predicate of `S`,
whose body, with the parameters bound to the arguments, is true or false as its calls hold or
fail, and makes true the Booleans that it assumes around it (`pcondsE`) where they do, where the calls
of the functions agree. -/
def PredEqsOk (eqs : List Equation) : Prop :=
  ∀ e ∈ eqs, (sigOf e).prop = true → sigOf e ∈ S ∧ e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e)) ∧
    (∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) →
      ∀ vs n b, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
        ptruth G O P n (sigOf e).name [] vs = .Ok b →
        __smtx_model_eval (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))))
          (tr D S (sigOf e).params (bodyOf e)) = .Boolean b) ∧
    ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) →
      ∀ vs n b, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
        ptruth G O P n (sigOf e).name [] vs = .Ok b →
        ∀ p ∈ pcondsE (bodyOf e), infer D S (sigOf e).params p = some .bool →
        __smtx_model_eval (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))))
          (tr D S (sigOf e).params p) = .Boolean true

variable (G O P D S) in
/-- The calls of the predicates of `S` that `tot` marks, to arguments of their types, hold or fail
with some fuel. -/
def PredTotal (tot : Id → Bool) : Prop :=
  ∀ s ∈ S, s.prop = true → tot s.name = true → ∀ vs,
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → ∃ n b, ptruth G O P n s.name [] vs = .Ok b

/-- No predicate is marked. -/
theorem predTotal_none : PredTotal G O P D S (fun _ => false) :=
  fun _ _ _ h => by cases h

/-- The arguments that `argsB` accepts have values of the types of the parameters, in a model where
the variables agree. -/
theorem args_vals (hty : LogosTyping) (hD : DataOk D) (hFo : FoData D) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hw : model_wf M) (hV : VarsOk D Γ env M) (hEnv : EnvTy D Γ env)
    (hbnd : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w) :
    ∀ (ps : List (Id × Ty)) (us : List SmtTerm), argsB D Γ ps us = true →
      ∃ vs, List.Forall₂ (HasV D) vs (ps.map Prod.snd) ∧
        us.map (__smtx_model_eval M) = vs.map (trV D)
  | [], [], _ => ⟨[], .nil, rfl⟩
  | p :: ps, u :: us, h => by
    simp only [argsB, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, h⟩ := h
    obtain ⟨vs, hvs, hus⟩ := args_vals hty hD hFo hw hV hEnv hbnd ps us h
    suffices hv : ∃ v, HasV D v p.2 ∧ __smtx_model_eval M u = trV D v by
      obtain ⟨v, hv, he⟩ := hv
      exact ⟨v :: vs, .cons hv hvs, by simp only [List.map_cons, hus, he]⟩
    rcases hq with ⟨q, -, hq⟩ | ⟨⟨hk, hi⟩, ht⟩
    · split at hq
      · next T hT =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨hTp, rfl⟩ := hq
        have hTp := tyBeq_eq _ _ hTp
        obtain ⟨w, hw⟩ := hbnd q.1 T hT
        exact ⟨w, by rw [← hTp]; exact hEnv q.1 T hT w hw, hV q.1 T hT w hw⟩
      · cases hq
    · have hF := fragTy_of_kind hFo hk
      obtain ⟨h1, h2⟩ := hty.1 M u hw (ht ▸ trT_ne hD hF)
      exact typed_invB hD hF hi (h1.trans ht) h2
  | [], _ :: _, h => by simp [argsB] at h
  | _ :: _, [], h => by simp [argsB] at h

/-- A call has the value of the body of its predicate at its arguments, true or false, in a model where
the calls of the functions and of the predicates and the variables agree. -/
theorem callBodies_sound (hty : LogosTyping) (hD : DataOk D) (hFo : FoData D) {eqs : List Equation}
    (hPE : PredEqsOk G O P D S eqs)
    {tot : Id → Bool} (htot : PredTotal G O P D S tot) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M)
    (hpc : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) (hEnv : EnvTy D Γ env)
    (hbnd : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {a q : SmtTerm} (h : q ∈ callBodies D Γ eqs tot a) :
    ∃ b, __smtx_model_eval M a = .Boolean b ∧ __smtx_model_eval M q = .Boolean b := by
  simp only [callBodies, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨e, ⟨he, ⟨⟨⟨⟨⟨hp, ht⟩, hhead⟩, hpar⟩, hnv⟩, hva⟩, hqo⟩, rfl⟩ := h
  obtain ⟨hs, hpe, hterm, hbody, -⟩ := hPE e he hp
  obtain ⟨vs, hvs, hus⟩ := args_vals hty hD hFo hw hV hEnv hbnd _ _ hva
  obtain ⟨n, b, hb⟩ := htot _ hs hp ht vs hvs
  have hrhs : rhsOf e = tr D S (sigOf e).params (bodyOf e) := by simp only [rhsOf, hterm]
  -- the call
  have hlhs : lhsOf e = spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
      ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2) := by simp only [lhsOf, hterm]
  rw [hlhs, smtHead_spine] at hhead
  have ha : a = spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty) (smtArgs a) := by
    conv_lhs => rw [← spine_head_args a]
    rw [← hhead]
    rfl
  refine ⟨b, ?_, ?_⟩
  · rw [ha, eval_spine M _ _ rfl, hus]
    exact hpc n _ hs hp [] vs b hvs hb
  -- the body
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hpar
  have hσ' : ∀ x ∈ bindParams e.params (smtArgs a),
      Unreserved x.1 ∧ plainHead x.2.2 = true ∧ noVarB x.2.2 = true :=
    fun x hx => ⟨(hσ x hx).1, (hσ x hx).2, hnv _ (mem_bindParams_snd hx)⟩
  rw [eval_substQ hσ' M _ hqo, bindingValues_bindParams, hus, hpe, hrhs]
  exact hbody M hw hc vs n b hvs hb

/-- An equality of two terms of the same truth value holds. -/
theorem eval_eq_of_bool {M : SmtModel} {x y : SmtTerm} {b : Bool}
    (hx : __smtx_model_eval M x = .Boolean b) (hy : __smtx_model_eval M y = .Boolean b) :
    __smtx_model_eval M (.eq x y) = .Boolean true := by
  show __smtx_model_eval_eq _ _ = _
  rw [hx, hy]
  cases b <;> rfl

/-- Replacing the quantifiers of `Q` by instances of the same truth keeps the value. -/
theorem eval_nameQuants {M : SmtModel} {Q : List (Term × Term)}
    (hQ : ∀ q ∈ Q, ∃ b, __smtx_model_eval M (__eo_to_smt q.1) = .Boolean b ∧
      __smtx_model_eval M (__eo_to_smt q.2) = .Boolean b) :
    ∀ t, __smtx_model_eval M (nameQuants Q t) = __smtx_model_eval M t := by
  intro t
  induction t using nameQuants.induct (Q := Q) with
  | case1 s T b q hq =>
    simp only [nameQuants, hq]
    have hs := List.find?_some hq
    replace hs := sameForallB_sound hs M
    obtain ⟨c, h1, h2⟩ := hQ q (List.mem_of_find?_eq_some hq)
    rw [h1] at hs
    have e : ∀ x : SmtTerm, __smtx_model_eval M (.not x) = __smtx_model_eval_not (__smtx_model_eval M x) :=
      fun _ => rfl
    rw [e] at hs ⊢
    rw [h2]
    generalize __smtx_model_eval M (.exists s T b) = v at hs ⊢
    cases v <;> simp only [__smtx_model_eval_not, reduceCtorEq] at hs
    simp only [SmtValue.Boolean.injEq] at hs
    subst hs
    simp [__smtx_model_eval_not, native_not]
  | case2 s T b hq => simp only [nameQuants, hq]
  | case3 a iha => simp only [nameQuants, __smtx_model_eval, iha]
  | case4 a b iha ihb => simp only [nameQuants, __smtx_model_eval, iha, ihb]
  | case5 a b iha ihb => simp only [nameQuants, __smtx_model_eval, iha, ihb]
  | case6 a b iha ihb => simp only [nameQuants, __smtx_model_eval, iha, ihb]
  | case7 a b iha ihb => simp only [nameQuants, __smtx_model_eval, iha, ihb]
  | case8 c a b ihc iha ihb => simp only [nameQuants, __smtx_model_eval, ihc, iha, ihb]
  | case9 t => simp only [nameQuants]

/-- A quantifier that a step gives a counterexample has the truth of its instance there, in a model where
the clauses of the steps hold. -/
theorem skolemQuants_hold (hty : LogosTyping) {r : TermSteps} {M : SmtModel} (hw : model_wf M)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true) :
    ∀ q ∈ skolemQuants r, ∃ b, __smtx_model_eval M (__eo_to_smt q.1) = .Boolean b ∧
      __smtx_model_eval M (__eo_to_smt q.2) = .Boolean b := by
  intro p hp
  obtain ⟨st, hst, hp⟩ := List.mem_filterMap.mp hp
  split at hp
  · next k q ψ =>
    split at hp
    · next hc =>
      cases hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hi, hψ⟩, hq⟩ := hc
      obtain ⟨bq, hbq⟩ := eval_bool hty hw hq
      obtain ⟨bψ, hbψ⟩ := eval_bool hty hw hψ
      have hsk := hcl (mkImp ψ q) (clause_mem_extend hst (by simp [Step.clauses]))
      simp only [eo_to_smt_mkImp] at hsk
      rw [show __smtx_model_eval M (.imp (__eo_to_smt ψ) (__eo_to_smt q)) =
        __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt ψ))
          (__smtx_model_eval M (__eo_to_smt q)) from rfl, hbψ, hbq] at hsk
      refine ⟨bq, hbq, ?_⟩
      cases bq
      · cases bψ
        · exact hbψ
        · cases hsk
      · exact Instantiate.instanceOf_sound hw hi hbq
    · cases hp
  · cases hp

/-- **The clauses of `predClauses` hold** in a model where the calls of the functions and of the
predicates and the variables agree, and where the clauses of the steps hold. -/
theorem predClauses_hold (hty : LogosTyping) {r : TermSteps} (hD : DataOk (dataOf r))
    (hFo : FoData (dataOf r)) (hPE : PredEqsOk G O P (dataOf r) (sigsR r) r.equations) {tot : Id → Bool}
    (htot : PredTotal G O P (dataOf r) (sigsR r) tot) {env : Env} {M : SmtModel} (hw : model_wf M)
    (hA : Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      env M)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hbnd : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true)
    {ts : List SmtTerm} {c : SmtTerm} (h : c ∈ predClauses r tot ts) :
    __smtx_model_eval M c = .Boolean true := by
  have hQ := skolemQuants_hold hty hw hcl
  obtain ⟨a, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  obtain ⟨v, h1, h2⟩ := callBodies_sound hty hD hFo hPE htot hw hA.1 hA.2.2 hA.2.1 hEnv hbnd hb
  exact eval_eq_of_bool h1 (by rw [eval_nameQuants hQ, h2])

end Sound

end Inox.Rules
