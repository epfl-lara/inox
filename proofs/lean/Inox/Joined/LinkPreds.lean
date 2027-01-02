/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.PredQuants
public import Inox.PropSolution
public import Inox.Reached.Theorem
public import Inox.Reached.Sound
public import Inox.Joined.Foralls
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
# Predicates where the fields of datatypes may be refined

The certificates of the input that is linked to its query (`Inox/Joined`) may have equations that
define predicates (`Sig.prop`), whose bodies are propositions of the fragment: `predsCheck ok`
accepts them where the quantifiers of their bodies have parameters that `ok` accepts, and the
expressions of the query and the base clauses are, as without predicates, of `QTy` and their
translations (`plainBaseB`).

The calls of the predicates agree with the intended model (`pcallsOk_star_of`) where every
quantifier that `ok` accepts agrees with the model (`QuantsAgree`). In the program of a linked
query, whose constructors have the refinements of the fields of the input, the quantifiers whose
parameters range over the types that reach no refined field do (`quantsAgree_bindsOk`,
`linkQuants`), and all of them do where the input has no refinements.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## The check -/

/-- The equations of `r` define functions, or predicates whose bodies have quantifiers of
parameters that `ok` accepts; the expressions of the query are of `QTy`, and the base clauses are
their translations (`plainBaseB`). `plainCheck` is the check where `ok` accepts nothing, without
predicates. -/
def predsCheck (ok : List Param → Bool) (r : TermSteps) : Bool :=
  (r.equations.all fun e => !(sigOf e).prop || quantsB ok (bodyOf e)) &&
    ((queryOf r.tuples (appIds r) r.query).all fun q =>
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome) &&
    r.base.all (plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query)

omit [FunTyping] [FunCodes] in
/-- A certificate without predicates passes the check, whatever the quantifiers it accepts. -/
theorem predsCheck_of_plain {r : TermSteps} (h : plainCheck r = true) (ok : List Param → Bool) :
    predsCheck ok r = true := by
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  simp only [predsCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨⟨fun e he => .inl (h.1.1 e he), h.1.2⟩, h.2⟩

omit [FunTyping] [FunCodes] in
/-- The base clauses are translations of expressions of the query of `QTy` (`plainBaseB`). -/
theorem plainBase_of_predsCheck {ok : List Param → Bool} {r : TermSteps}
    (h : predsCheck ok r = true) :
    r.base.all (plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query) = true := by
  simp only [predsCheck, Bool.and_eq_true] at h
  exact h.2

omit [FunTyping] [FunCodes] in
/-- The expressions of the query are of `QTy`. -/
theorem queryQ_of_predsCheck {ok : List Param → Bool} {r : TermSteps}
    (h : predsCheck ok r = true) :
    ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome = true := by
  simp only [predsCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2

export Inox.Joined (qchain)

/-- The expression `q` of the query is a proposition of the fragment that may call predicates
(`PTy`), whose quantifiers and those of the propositions that it assumes around it (`pcondsE`) have
parameters that `ok` accepts. -/
def propQueryB (ok : List Param → Bool) (r : TermSteps) (q : Expr) : Bool :=
  qchain q && pinfer (dataOf r) (sigsR r) true (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q &&
    quantsB ok q && (pcondsE q).all (quantsB ok) &&
    !qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q

/-- The base clause `t` is the translation of an expression of the query that passes `propQueryB`,
or of a proposition of the fragment that it assumes around it (`propBaseB` of that expression). -/
def propBaseQ (ok : List Param → Bool) (r : TermSteps) (t : Term) : Bool :=
  r.query.any fun s => propQueryB ok r (back r.tuples (appIds r) (__eo_to_smt s)) &&
    propBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) [s] t

/-- `predsCheck` where the expressions of the query may also be propositions that call predicates
(`propQueryB`), and the base clauses their translations or those of the propositions that they
assume around them (`propBaseB`). -/
def predsCheckP (ok : List Param → Bool) (r : TermSteps) : Bool :=
  (r.equations.all fun e => !(sigOf e).prop || quantsB ok (bodyOf e)) &&
    ((queryOf r.tuples (appIds r) r.query).all fun q =>
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome || propQueryB ok r q) &&
    r.base.all fun t =>
      plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query t ||
      propBaseQ ok r t

omit [FunTyping] [FunCodes] in
/-- A certificate that passes `predsCheck` passes `predsCheckP`. -/
theorem predsCheckP_of {ok : List Param → Bool} {r : TermSteps} (h : predsCheck ok r = true) :
    predsCheckP ok r = true := by
  simp only [predsCheck, Bool.and_eq_true, List.all_eq_true] at h
  simp only [predsCheckP, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨fun e he => Bool.or_eq_true_iff.mp (h.1.1 e he), fun q hq => .inl (h.1.2 q hq)⟩,
    fun t ht => .inl (h.2 t ht)⟩

omit [FunTyping] [FunCodes] in
/-- The parts of `predsCheckP`: the bodies of the predicates, the expressions of the query and the
base clauses. -/
theorem predsCheckP_parts {ok : List Param → Bool} {r : TermSteps} (h : predsCheckP ok r = true) :
    (r.equations.all fun e => !(sigOf e).prop || quantsB ok (bodyOf e)) = true ∧
    (∀ q ∈ queryOf r.tuples (appIds r) r.query,
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome = true ∨ propQueryB ok r q = true) ∧
    ∀ t ∈ r.base, plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query t = true ∨
      propBaseQ ok r t = true := by
  simp only [predsCheckP, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [List.all_eq_true, Bool.or_eq_true] at h2 h3
  exact ⟨h1, h2, h3⟩

omit [FunTyping] [FunCodes] in
/-- An expression of the query with an equality of function values is of `QTy`. -/
theorem queryQ_of_fnEq {ok : List Param → Bool} {r : TermSteps} (h : predsCheckP ok r = true)
    {q : Expr} (hq : q ∈ queryOf r.tuples (appIds r) r.query)
    (hf : qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      q = true) :
    (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      q).isSome = true :=
  ((predsCheckP_parts h).2.1 q hq).resolve_right fun h' => by
    simp only [propQueryB, Bool.and_eq_true, Bool.not_eq_true'] at h'
    rw [h'.2] at hf; cases hf

omit [FunTyping] [FunCodes] in
/-- An expression of the query that is not a proposition under assumptions is of `QTy`. -/
theorem queryQ_of_chain {ok : List Param → Bool} {r : TermSteps} (h : predsCheckP ok r = true)
    {q : Expr} (hq : q ∈ queryOf r.tuples (appIds r) r.query) (hc : qchain q = false) :
    (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      q).isSome = true :=
  ((predsCheckP_parts h).2.1 q hq).resolve_right fun h' => by
    simp only [propQueryB, Bool.and_eq_true] at h'
    rw [h'.1.1.1.1] at hc; cases hc

omit [FunTyping] [FunCodes] in
/-- An expression of the query that passes `propQueryB` has no equality of function values. -/
theorem fnEq_of_propQuery {ok : List Param → Bool} {r : TermSteps} {q : Expr}
    (h : propQueryB ok r q = true) :
    hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q =
      false := by
  simp only [propQueryB, Bool.and_eq_true, Bool.not_eq_true', qhOnly, Bool.or_eq_false_iff] at h
  exact h.2.1

omit [FunTyping] [FunCodes] in
/-- An expression of the query that passes `propQueryB` holds as it evaluates (`qhOnly`). -/
theorem qhOnly_of_propQuery {ok : List Param → Bool} {r : TermSteps} {q : Expr}
    (h : propQueryB ok r q = true) :
    qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q =
      false := by
  simp only [propQueryB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- The calls of the predicates agree with a model that gives their symbols the same values as one
where they do. -/
theorem PCallsOk.of_same {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {n : Int} {M M' : SmtModel}
    (h : ∀ s ∈ S, ∀ ws,
      applyAll M' (__smtx_model_eval M' (.UConst (nm s.name) (s.toDef D).ty)) ws =
        applyAll M (__smtx_model_eval M (.UConst (nm s.name) (s.toDef D).ty)) ws)
    (hc : PCallsOk G O P D S n M) : PCallsOk G O P D S n M' :=
  fun s hs hp tenv vs b hvs ht => (h s hs _).trans (hc s hs hp tenv vs b hvs ht)

/-! ## The calls of the predicates -/

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The quantifiers whose parameters `ok` accepts agree with the models where their bodies do and
their instances don't get stuck. -/
def QuantsAgree (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (ok : List Param → Bool) : Prop :=
  ∀ (Γ ps : List (Id × Ty)) (q : Expr) (env : Env), ok (ps.map fun p => .Param p.1 p.2) = true →
    ps ≠ [] → (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, smtNoReal (trT D p.2) = true) →
    (ps.map Prod.fst).Nodup → HasTy D S (ps ++ Γ) q .BooleanType →
    (∀ m, Ev G O P D S m (ps ++ Γ) q .BooleanType) →
    EnvTy D Γ env → (partialFns P = true → NSAt G O P D env ps q) →
    QAllAt G O P D S Γ env (ps.map fun p => .Param p.1 p.2) q

/-- The bodies of the predicates have quantifiers of parameters that `ok` accepts. -/
def PredQuants (G : Graph) (P : Program) (S : List Sig) (ok : List Param → Bool) : Prop :=
  ∀ s ∈ S, s.prop = true → ∀ body, HasBody G P s body → quantsB ok body = true

/-- Every quantifier agrees where the fields are not refined. -/
theorem quantsAgree_plain (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) : QuantsAgree G O P D S (fun _ => true) :=
  fun _ _ _ _ _ hne hB hR hn hq hev hE hns =>
    ev_foralls_env hO hS hPD hpl hne hB hR hn hq hev hE hns

/-- The quantifiers that `bindsOk plain ns D` accepts agree, in a program that doesn't refine
the fields of the datatypes `ns`, and none where `plain` is set. -/
theorem quantsAgree_bindsOk (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hS : SigOk D S) (hPD : ProgData D P) {plain : Bool} {ns : List Id}
    (hpl : plain = true → ProgPlain D P) (hpn : Inox.TypedTerms.PlainOn ns D P) :
    QuantsAgree G O P D S (Inox.TypedTerms.bindsOk plain ns D) :=
  fun _ _ _ _ hok hne hB hR hn hq hev hE hns =>
    (Bool.or_eq_true_iff.mp hok).elim
      (fun h => ev_foralls_env hO hS hPD (hpl h) hne hB hR hn hq hev hE hns)
      (fun h =>
        Inox.TypedTerms.ev_foralls_plain hO hTW hS hPD hpn h hne hB hR hn hq hev hE hns)

/-- A call of a predicate that holds or fails makes the term of its body true or false in the
models where the calls of the functions agree and the parameters are set to the arguments, where
the quantifiers of its body agree. -/
theorem pcall_eval_of [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {ok : List Param → Bool} (hq : QuantsAgree G O P D S ok) (hPB : PredBodies G P D S)
    (hPQ : PredQuants G P S ok) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) {s : Sig} (hs : s ∈ S) (hpr : s.prop = true)
    {body : Expr} (hb : HasBody G P s body) {vs : List Value} {n : Int} {b : Bool}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : ptruth G O P n s.name [] vs = .Ok b) :
    __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
      (tr D S s.params body) = .Boolean b := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  obtain ⟨bs, hbs, ht⟩ := ptruth_body hO hb h
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  have hBd : EnvBd s.params (Env.Env (bind_types [] [] []) bs) := fun x T hx => by
    obtain ⟨u, hu, -⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    exact ⟨u, hu⟩
  exact pev_of hO hty hS hP.data (fun m => call_ty' hO hty hS hP m) hq (hPB s hs hpr body hb)
    (hPQ s hs hpr body hb) n _ b hE hBd nofun ht _ hwf' (fun m => hcallsT m (hc m)) (fun h => by cases h)
    (hVgen bs hbs)

/-- A call of a predicate that holds or fails makes true the conditions that its body assumes around
it (`pcondsE`) that are Booleans of the fragment, in the models where the calls of the functions agree
and the parameters are set to the arguments: the body only has a truth where its assumptions hold. -/
theorem pcall_conds [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) {s : Sig} (hs : s ∈ S)
    {body : Expr} (hb : HasBody G P s body) {vs : List Value} {n : Int} {b : Bool}
    (hvs : List.Forall₂ (HasV D) vs (s.params.map Prod.snd))
    (h : ptruth G O P n s.name [] vs = .Ok b) {p : Expr} (hp : p ∈ pcondsE body)
    (hpt : HasTy D S s.params p .BooleanType) :
    __smtx_model_eval (setConsts M (bindValues (ptys D s.params) (vs.map (trV D))))
      (tr D S s.params p) = .Boolean true := by
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  obtain ⟨bs, hbs, ht⟩ := ptruth_body hO hb h
  have hE : EnvTy D s.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s.params vs bs hbs hvs x T hx
    rw [lookup_var_det hw hu]; exact huT
  obtain ⟨m, hm⟩ := pcondsE_hold hO ht p hp
  have hev := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hpt
  have hbv := Inox.FMono.ftruth_bool hm (bool_of_ev hev hE)
  exact (hev _ _ hE hbv).2 _ hwf' (hcallsT m (hc m)) (hVgen bs hbs)

open Classical in
/-- The calls of the predicates agree with the model of the functions and of the predicates,
where the quantifiers of their bodies agree. -/
theorem pcallsOk_star_of [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {ok : List Param → Bool} (hq : QuantsAgree G O P D S ok)
    (hPB : PredBodies G P D S) (hPQ : PredQuants G P S ok) {M0 N : SmtModel}
    (cd : Codes) (hM0 : model_wf M0) (hN : model_wf N) (hu : N.usortDom = M0.usortDom)
    (n : Int) : PCallsOk G O P D S n (Model.star (defs D S) (interpP G O P D S) M0 cd N) := by
  intro s hs hpr tenv vs b hvs h
  rw [ptruth_tenv hP hs] at h
  obtain ⟨-, -, -, hret, body, hb⟩ := (hP.1 s hs).2 hpr
  have hv : HasV D (.BoolV b) s.ret := by rw [hret]; trivial
  refine star_apply hS (interpP G O P D S) M0 N cd hs hvs hv ?_
  rw [interpP, predInterp, ite_eq_left ⟨s, hs, hpr, rfl⟩]
  show SmtValue.Boolean _ = SmtValue.Boolean b
  congr 1
  cases b
  · refine decide_eq_false ?_
    rintro ⟨s', hs', vs', n', hd, hvs', hm, h'⟩
    have := sig_eq_of_name hS.nodup hs' hs (nm_inj (congrArg Def.name hd))
    subst this
    have hw := wf_star (defs D S) (interpOf G O P D S) M0 cd hM0 hN hu
    have hc := fun m => callsOk_star (G := G) (O := O) (P := P) hO hty hS hP cd hM0 hN hu m
    have e1 := pcall_eval_of hO hty hS hP hq hPB hPQ hw hc hs hpr hb hvs h
    have e2 := pcall_eval_of hO hty hS hP hq hPB hPQ hw hc hs hpr hb hvs' h'
    rw [← hm] at e2
    rw [e1] at e2; cases e2
  · exact decide_eq_true ⟨s, hs, vs, n, rfl, hvs, rfl, h⟩

end Agree

/-- The bodies of the predicates of the equations that the check accepts have quantifiers of
parameters that `ok` accepts. -/
theorem predQuants_of_check {G : Graph} {O : Oracle} (R : List Refinement) {D : List Data}
    (hD : DataOk D) (hF : FoData D) {eqs : List Equation} {U : List Sig} {extra : List FunDef}
    (hS : sigCheck D (sigsOf eqs ++ U) = true)
    (h : eqs.all (eqCheckP D (sigsOf eqs ++ U)) = true) {fe : FunctionEquality}
    (hG : ∀ e ∈ eqs, AnswerOk G O (programWithR D R eqs extra fe) D e)
    (hUp : ∀ s ∈ U, s.prop = false) {ok : List Param → Bool}
    (hq : eqs.all (fun e => !(sigOf e).prop || quantsB ok (bodyOf e)) = true) :
    PredQuants G (programWithR D R eqs extra fe) (sigsOf eqs ++ U) ok := by
  intro s hs hp body hb
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    rw [hb.unique (hasBody_of_eqP R hD hF hS he ((hG e he).ty.none_of_prop hp)
      (List.all_eq_true.mp h e he) hp)]
    have := List.all_eq_true.mp hq e he
    rw [hp] at this
    simpa using this
  · rw [hUp s hs] at hp; cases hp

/-! ## The base clauses -/

variable {fe : FunctionEquality}

/-- The base clauses are true in a model that agrees with a solution, in the reading `QH`, where
they are translations of expressions of the query of `QTy` (`plainBaseB`). -/
theorem base_true_of_plainBase {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true)
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations,
      AnswerOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) e)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome = true → ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
      qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
      QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q)
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M) :
    ∀ t, plainBaseB r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.query t = true →
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, -⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' (fun e he => (hG e he).ty) hU (freeSigs_prop r)
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  intro t ht
  obtain ⟨q, hq, hqi, h⟩ := baseFor_of_check hD hF ht
  obtain ⟨n, hn⟩ := hsol q hq hqi
  have hqh : QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q := by
    rcases hn with hn | ⟨_, hn⟩
    · exact .bool hn
    · exact hn
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · rw [htr, tr_of_q hqq]
    exact qh_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hwf (hA.1 n) hA.2
      ((qh_of_q hqq).1 hqh) (hasTy_of_q hqq)
  · rw [htr]
    exact bool_sound hO hty hS hP.data (call_ty' hO hty hS hP n) hEnv hwf (hA.1 n) hA.2 hpt
      (eval_of_pHolds hpt (qh_conds hO hqh p hp))

/-- The base clauses that are translations of propositions of the query (`propBaseB`), or of the
propositions that these assume around them, are true in a model where the calls of the functions
and of the predicates and the variables agree with a solution, in which the propositions of the
query hold, where the quantifiers that `ok` accepts agree. -/
theorem base_true_of_propBase {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true) {ok : List Param → Bool}
    {extra : List FunDef}
    (hG : ∀ e ∈ r.equations,
      AnswerOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) e)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hqa : QuantsAgree G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) ok)
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, propQueryB ok r q = true →
      ∃ n, ftruth G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q = .Ok true)
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M)
    (hpc : ∀ m, PCallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      m M) :
    ∀ t, propBaseQ ok r t = true →
      __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, _⟩, -⟩ := hsrc
  have hF := foData_of_check hD'
  have hD := dataOk_of_check hD'
  have hS := sigOk_of_check hD hF hS'
  have hP := progTy_of_checkR (O := O) Rf hD hF hS' hE' (fun e he => (hG e he).ty) hU (freeSigs_prop r)
  have hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) := by
    intro x T hx w hw'
    obtain ⟨u, hu, huT⟩ := bind_lookup _ vs bs hbs hvs x T hx
    rw [lookup_var_det hw' hu]; exact huT
  intro t ht
  simp only [propBaseQ, propBaseB, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_singleton, exists_eq_left] at ht
  obtain ⟨s, hs, hok', hqi, ht⟩ := ht
  have hq := List.mem_map_of_mem (f := fun s => back r.tuples (appIds r) (__eo_to_smt s)) hs
  obtain ⟨n, hn⟩ := hsol _ hq hok'
  simp only [propQueryB, Bool.and_eq_true, List.all_eq_true] at hok'
  obtain ⟨⟨⟨⟨-, -⟩, hqb⟩, hpcs⟩, -⟩ := hok'
  -- the proposition whose translation `t` is, which holds with some fuel
  obtain ⟨p, hpi, hpq, ⟨m, hm⟩, htr⟩ : ∃ p, pinfer (dataOf r) (sigsR r) true
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p = true ∧ quantsB ok p = true ∧
      (∃ m, ftruth G O (programWithR (dataOf r) Rf r.equations extra fe) m (Env.Env [] bs) p = .Ok true) ∧
      __eo_to_smt t = tr (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) p := by
    rcases ht with ht | ⟨p, hp, hpi, htr⟩
    · exact ⟨_, hqi, hqb, ⟨n, hn⟩, ht⟩
    · exact ⟨p, hpi, hpcs p hp, pcondsE_hold hO hn p hp, htr⟩
  rw [htr]
  exact pev_of hO hty hS hP.data (fun m => call_ty' hO hty hS hP m) hqa
    (pinfer_sound hD hF _ true _ p hpi) hpq m _ true hEnv (envBd_of_bind hbs) nofun hm M hwf hA.1
    (fun _ => hpc) hA.2

/-- The base clauses of a certificate that passes `predsCheckP` are true in a model where the calls
of the functions and of the predicates and the variables agree with a solution: one in which the
expressions of `QTy` evaluate to `true` (or hold as `QH` reads them), and the propositions of the
query (`propQueryB`) hold. -/
theorem base_true_of_predsP {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true) {ok : List Param → Bool}
    (hpp : predsCheckP ok r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations,
      AnswerOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) e)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    (hqa : QuantsAgree G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) ok)
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsolB : ∀ q ∈ queryOf r.tuples (appIds r) r.query,
      (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        q).isSome = true → ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
      qhOnly (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
      QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q)
    (hsolP : ∀ q ∈ queryOf r.tuples (appIds r) r.query, propQueryB ok r q = true →
      ∃ n, ftruth G O (programWithR (dataOf r) Rf r.equations extra fe) n (Env.Env [] bs) q = .Ok true)
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M)
    (hpc : ∀ m, PCallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      m M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := fun t ht =>
  ((predsCheckP_parts hpp).2.2 t ht).elim
    (base_true_of_plainBase hO hty hsrc hG hU hvs hbs hsolB hwf hA t)
    (base_true_of_propBase hO hty hsrc hG hU hqa hvs hbs hsolP hwf hA hpc t)

/-! ## The program of a linked query -/

end Inox.Bridge

namespace Inox.Joined

open Inox.Bridge Inox.Semantics

/-- The parameters of the quantifiers of the predicates that the arm of the input `R` linked to the
query of `r` by `L` accepts: any where the input has no refinements, and otherwise those of the types
that reach no refined field (`bindsPlain`). -/
def linkQuants (R : InputRead) (r : TermSteps) (L : Link) : List Param → Bool :=
  Inox.TypedTerms.bindsOk (L.refinements R).isEmpty
    (Inox.TypedTerms.plainNames (L.refinements R) (dataOf r)) (dataOf r)

/-- The quantifiers that `linkQuants` accepts agree in the program of the linked query. -/
theorem quantsAgree_link [FunTyping] [FunCodes] {G : Graph} {O : Oracle} (hO : O.Sound)
    {PW : Program} (hTW : O.TypingWF PW) {R : InputRead} {r : TermSteps} {L : Link}
    {S : List Sig} (hS : SigOk (dataOf r) S) :
    QuantsAgree G O (linkProgram R r L) (dataOf r) S (linkQuants R r L) :=
  quantsAgree_bindsOk hO hTW hS (progData_programWithR _ _ _ _ _)
    (fun h => progPlain_programWithR_nil rfl (List.isEmpty_iff.mp h))
    Inox.TypedTerms.plainOn_programWithR

end Inox.Joined
