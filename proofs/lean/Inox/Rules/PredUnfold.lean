/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Model
public import Inox.QuantSubst
public import Inox.SubstVar
public import Inox.Props
public import Inox.ExprEq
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
# The unfolding of a predicate at a counterexample of its quantifier

A certificate unfolds a call `(p us)` of a predicate whose body is a quantifier into a symbol `c`
that names the quantifier: the fact `(=> g (= (p us) c))`. The steps define `c` under `g` as the
instance `ψ` of the quantifier `q` at a counterexample `k` (a `defineGuarded` step) and make `k`
a counterexample (a `skolem` step), so that `c` is `q` where the clauses of the steps hold.

`predUnfoldB` accepts such a fact where `q` is the body of the equation of `p` at the arguments
`us`, which are variables of the query of the types of the parameters, and where the calls of `p`
to such arguments give a truth value (`PredTotal tot`, for the predicates that `tot` marks).
`holds_predUnfoldB`: in a model where the calls of the functions and of the predicates and the
variables agree, and where the clauses of the steps hold, such a fact holds.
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

/-- The terms `us` are the constants of variables of `Γ` of the types `ps`. -/
def varArgsB (D : List Data) (Γ : List (Id × Ty)) : List (Id × Ty) → List SmtTerm → Bool
  | [], [] => true
  | p :: ps, u :: us =>
    Γ.any (fun q => match Γ.lookup q.1 with
      | some T => tyBeq T p.2 && decide (u = .UConst (nm q.1) (trT D T))
      | none => false) && varArgsB D Γ ps us
  | _, _ => false

/-- `a` is a call of a predicate of an equation of `eqs` that `tot` marks, to constants of variables of
`Γ`, and `q` is the body of the equation at its arguments. -/
def predEqB (D : List Data) (Γ : List (Id × Ty)) (eqs : List Equation) (tot : Id → Bool)
    (a q : SmtTerm) : Bool :=
  eqs.any fun e =>
    (sigOf e).prop && tot (sigOf e).name && decide (smtHead (lhsOf e) = smtHead a) &&
      paramsB e.params (smtArgs a) && (smtArgs a).all noVarB &&
      varArgsB D Γ (sigOf e).params (smtArgs a) && quantOnly (rhsOf e) &&
      sameForallB q (substSmt (bindParams e.params (smtArgs a)) (rhsOf e))

/-- The fact `t` is `(=> g (= a c))`, where the steps define `c` under `g` as the instance `ψ`, or
`(=> true ψ)`, of a quantifier `q` of a counterexample, and `a` is a call of a predicate whose body
at its arguments is `q` (`predEqB`). -/
def predUnfoldB (r : TermSteps) (tot : Id → Bool) (t : Term) : Bool :=
  decide (__smtx_typeof (__eo_to_smt t) = .Bool) &&
    match t with
    | .Apply (.Apply (.UOp .imp) g) (.Apply (.Apply (.UOp .eq) a) c) =>
      r.equations.any (fun e => tot (sigOf e).name) && r.fresh.any fun st => match st with
        | .skolem _ q ψ => r.fresh.any fun st' => match st' with
          | .defineGuarded c' g' rhs =>
            decide (c' = c) && decide (g' = g) &&
              decide (rhs = ψ ∨ rhs = mkImp (.Boolean true) ψ) && Instantiate.instanceOf q ψ &&
              decide (__smtx_typeof (__eo_to_smt ψ) = .Bool) &&
              decide (__smtx_typeof (__eo_to_smt q) = .Bool) &&
              predEqB (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
                r.equations tot (__eo_to_smt a) (__eo_to_smt q)
          | _ => false
        | _ => false
    | _ => false

/-! ## Soundness -/

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

variable (G O P D S) in
/-- What the rule needs of the equations of the predicates: each is that of a predicate of `S`,
whose body, with the parameters bound to the arguments, is true or false as its calls hold or
fail, where the calls of the functions agree. -/
def PredEqsOk (eqs : List Equation) : Prop :=
  ∀ e ∈ eqs, (sigOf e).prop = true → sigOf e ∈ S ∧ e.params = ptys D (sigOf e).params ∧
    __eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (sigOf e).params (bodyOf e)) ∧
    ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) →
      ∀ vs n b, List.Forall₂ (HasV D) vs ((sigOf e).params.map Prod.snd) →
        ptruth G O P n (sigOf e).name [] vs = .Ok b →
        __smtx_model_eval (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))))
          (tr D S (sigOf e).params (bodyOf e)) = .Boolean b

variable (G O P D S) in
/-- The calls of the predicates of `S` that `tot` marks, to arguments of their types, hold or fail
with some fuel. -/
def PredTotal (tot : Id → Bool) : Prop :=
  ∀ s ∈ S, s.prop = true → tot s.name = true → ∀ vs,
    List.Forall₂ (HasV D) vs (s.params.map Prod.snd) → ∃ n b, ptruth G O P n s.name [] vs = .Ok b

/-- No predicate is marked. -/
theorem predTotal_none : PredTotal G O P D S (fun _ => false) :=
  fun _ _ _ h => by cases h

/-- The constants of variables that `varArgsB` accepts have values of the types of the parameters,
in a model where the variables agree. -/
theorem varArgs_vals {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} (hV : VarsOk D Γ env M)
    (hEnv : EnvTy D Γ env)
    (hbnd : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w) :
    ∀ (ps : List (Id × Ty)) (us : List SmtTerm), varArgsB D Γ ps us = true →
      ∃ vs, List.Forall₂ (HasV D) vs (ps.map Prod.snd) ∧
        us.map (__smtx_model_eval M) = vs.map (trV D)
  | [], [], _ => ⟨[], .nil, rfl⟩
  | p :: ps, u :: us, h => by
    simp only [varArgsB, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨q, -, hq⟩, h⟩ := h
    obtain ⟨vs, hvs, hus⟩ := varArgs_vals hV hEnv hbnd ps us h
    split at hq
    · next T hT =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      obtain ⟨hTp, rfl⟩ := hq
      have hTp := tyBeq_eq _ _ hTp
      obtain ⟨w, hw⟩ := hbnd q.1 T hT
      refine ⟨w :: vs, .cons ?_ hvs, ?_⟩
      · rw [← hTp]; exact hEnv q.1 T hT w hw
      · simp only [List.map_cons, hus, hV q.1 T hT w hw]
    · cases hq
  | [], _ :: _, h => by simp [varArgsB] at h
  | _ :: _, [], h => by simp [varArgsB] at h

/-- A call that `predEqB` accepts has the value of the body of its predicate at its arguments, in
a model where the calls of the functions and of the predicates and the variables agree. -/
theorem predEqB_sound (hty : LogosTyping) {eqs : List Equation} (hPE : PredEqsOk G O P D S eqs)
    {tot : Id → Bool} (htot : PredTotal G O P D S tot) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M)
    (hpc : ∀ m, PCallsOk G O P D S m M) (hV : VarsOk D Γ env M) (hEnv : EnvTy D Γ env)
    (hbnd : ∀ x A, Γ.lookup x = some A → ∃ w, lookup_var (env_vars env) x = .Ok w)
    {a q : SmtTerm} (h : predEqB D Γ eqs tot a q = true) :
    __smtx_model_eval M a = __smtx_model_eval M q := by
  simp only [predEqB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨e, he, ⟨⟨⟨⟨⟨⟨⟨hp, ht⟩, hhead⟩, hpar⟩, hnv⟩, hva⟩, hqo⟩, hsame⟩⟩ := h
  obtain ⟨hs, hpe, hterm, hbody⟩ := hPE e he hp
  obtain ⟨vs, hvs, hus⟩ := varArgs_vals hV hEnv hbnd _ _ hva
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
  have hcall : __smtx_model_eval M a = .Boolean b := by
    rw [ha, eval_spine M _ _ rfl, hus]
    exact hpc n _ hs hp [] vs b hvs hb
  -- the body
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hpar
  have hσ' : ∀ x ∈ bindParams e.params (smtArgs a),
      Unreserved x.1 ∧ plainHead x.2.2 = true ∧ noVarB x.2.2 = true :=
    fun x hx => ⟨(hσ x hx).1, (hσ x hx).2, hnv _ (mem_bindParams_snd hx)⟩
  rw [hcall, sameForallB_sound hsame M, eval_substQ hσ' M _ hqo, bindingValues_bindParams, hus,
    hpe, hrhs]
  exact (hbody M hw hc vs n b hvs hb).symm

/-- A fact that `predUnfoldB` accepts holds in a model where the calls of the functions and of the
predicates and the variables agree, and where the clauses of the steps hold. -/
theorem holds_predUnfoldB (hty : LogosTyping) {r : TermSteps}
    (hPE : PredEqsOk G O P (dataOf r) (sigsR r) r.equations) {tot : Id → Bool}
    (htot : PredTotal G O P (dataOf r) (sigsR r) tot) {env : Env} {M : SmtModel} (hw : model_wf M)
    (hA : Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      env M)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hbnd : ∀ x A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some A →
      ∃ w, lookup_var (env_vars env) x = .Ok w)
    (hcl : ∀ c ∈ extend r.base r.fresh, __smtx_model_eval M (__eo_to_smt c) = .Boolean true)
    {t : Term} (h : predUnfoldB r tot t = true) :
    __smtx_model_eval M (__eo_to_smt t) = .Boolean true := by
  simp only [predUnfoldB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htb, h⟩ := h
  split at h
  case h_2 => cases h
  next g a c =>
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨-, st, hst, h⟩ := h
  cases st
  case skolem k q ψ =>
    simp only [List.any_eq_true] at h
    obtain ⟨st', hst', h⟩ := h
    cases st'
    case defineGuarded c' g' rhs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hrhs⟩, hi⟩, hψb⟩, hqb⟩, hpq⟩ := h
      obtain ⟨hgb, heqb⟩ := typeof_imp_bool (x := __eo_to_smt g')
        (y := __eo_to_smt (.Apply (.Apply (.UOp .eq) a) c')) htb
      obtain ⟨bg, hbg⟩ := eval_bool hty hw hgb
      show __smtx_model_eval_imp _ _ = _
      cases bg
      · obtain ⟨be, hbe⟩ := eval_bool hty hw heqb
        rw [hbg, hbe]
        cases be <;> rfl
      -- the guard holds: the symbol is the instance, which the counterexample makes the quantifier
      have hdef := hcl (mkImp g' (Inox.Extend.mkEq c' rhs)) (clause_mem_extend hst' (by simp [Step.clauses]))
      have hsk := hcl (mkImp ψ q) (clause_mem_extend hst (by simp [Step.clauses]))
      simp only [eo_to_smt_mkImp, eo_to_smt_mkEq] at hdef hsk
      obtain ⟨bq, hbq⟩ := eval_bool hty hw hqb
      obtain ⟨bψ, hbψ⟩ := eval_bool hty hw hψb
      have hψq : bψ = bq := by
        cases bq
        · cases bψ
          · rfl
          · rw [show __smtx_model_eval M (.imp (__eo_to_smt ψ) (__eo_to_smt q)) =
              __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt ψ))
                (__smtx_model_eval M (__eo_to_smt q)) from rfl, hbψ, hbq] at hsk
            cases hsk
        · have := Instantiate.instanceOf_sound hw hi hbq
          rw [hbψ] at this; cases this; rfl
      subst hψq
      have hrv : __smtx_model_eval M (__eo_to_smt rhs) = .Boolean bψ := by
        rcases hrhs with rfl | rfl
        · exact hbψ
        · simp only [eo_to_smt_mkImp]
          show __smtx_model_eval_imp _ _ = _
          simp only [hbψ]
          cases bψ <;> rfl
      have hcv : __smtx_model_eval M (__eo_to_smt c') = .Boolean bψ := by
        rw [show __smtx_model_eval M (.imp (__eo_to_smt g') (.eq (__eo_to_smt c')
            (__eo_to_smt rhs))) = __smtx_model_eval_imp (__smtx_model_eval M (__eo_to_smt g'))
              (__smtx_model_eval M (.eq (__eo_to_smt c') (__eo_to_smt rhs))) from rfl, hbg] at hdef
        rcases imp_true hdef with h0 | h0
        · cases h0
        · exact eval_eq_bool h0 hrv
      have hav : __smtx_model_eval M (__eo_to_smt a) = .Boolean bψ := by
        rw [predEqB_sound hty hPE htot hw hA.1 hA.2.2 hA.2.1 hEnv hbnd hpq, hbq]
      rw [hbg]
      show __smtx_model_eval_imp _ (__smtx_model_eval_eq _ _) = _
      rw [hav, hcv]
      cases bψ <;> rfl
    all_goals simp at h
  all_goals simp at h

end Sound

end Inox.Rules
