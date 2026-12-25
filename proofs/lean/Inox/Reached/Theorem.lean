/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Steps
public import Inox.Rules.Enables
public import Inox.PropQuery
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
variable {fe : FunctionEquality}

/-! ## The theorem -/

/-- What the check of `Inox/Source.lean` gives for a function of the equations, with its body, in
a program that has the functions `extra` after them
and the refinements `R`. -/
theorem eqBody_of_checkR (R : List Refinement) {D : List Data} (hD : DataOk D) (hF : FoData D)
    {eqs : List Equation} {U : List Sig}
    {extra : List FunDef} (hS : sigCheck D (sigsOf eqs ++ U) = true) {e : Equation} (he : e ∈ eqs)
    (h : eqCheck D (sigsOf eqs ++ U) e = true) {G : Graph} {O : Oracle}
    (hG : AnswerOk G O (programWithR D R eqs extra fe) D e) :
    EqBody G O (programWithR D R eqs extra fe) D (sigsOf eqs ++ U) e := by
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
  have hpf := sigOf_prop_of_check h
  simp only [eqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, ht⟩, hk⟩, hi⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  have hnd := (sigOk_of_check hD hF hS).nodup
  rw [List.map_append] at hnd
  refine ⟨hG.bodyOk fun hG =>
    ⟨hG, lookup_fun_append_left extra (lookup_funOf (List.nodup_append.mp hnd).1 e he)⟩, ?_,
    hp, ht, hpf⟩
  rw [kind_spec hk]
  exact infer_sound hD hF _ _ _ k (hi.trans hk)

/-! ## The codes of the lambdas that are not variables of the query

The intended model gives the code of a lambda that is not a variable of the query the closure of
its body: nothing else constrains that constant. The model is built as that of the variables of
the query and of these codes (`varsModel`), at the values of a solution and the closures. -/

/-- What the certificate decides of `CodesFresh`. -/
def codesB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (Lc : List Equation) : Bool :=
  decide ((codesOf Γ Lc).map Prod.fst).Nodup && varsCheck D S (codesOf Γ Lc) &&
    (codesOf Γ Lc).all fun p => r.fresh.all fun st =>
      match asConst (__eo_to_smt st.const) with
      | some (s, T) => !decide (nm p.1 = s ∧ trT D p.2 = T)
      | none => true

theorem append_env_eq : ∀ (bs vars : List Binding), append_env bs vars = bs ++ vars
  | [], _ => by simp [append_env]
  | b :: bs, vars => by simp [append_env, append_env_eq bs vars]

omit [FunTyping] [FunCodes] in
/-- A flat type (`flatTy`) is never a function type. -/
theorem flatTy_ne_fun {A : Ty} (hA : flatTy A = true) :
    ∀ As B, A ≠ .FunctionType As B := by
  intro As B h
  subst h
  simp [flatTy] at hA

/-- The base clauses are true in a model that agrees with a solution, in the reading `QH`. -/
theorem base_true_of_solutionQR {G : Graph} [G.Reads] {O : Oracle} (hO : O.Sound) (hty : LogosTyping)
    {r : TermSteps} {Rf : List Refinement} (hsrc : sourceCheck r = true)
    (hplain : plainCheck r = true) {extra : List FunDef}
    (hG : ∀ e ∈ r.equations,
      AnswerOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) e)
    (hU : FreeOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r)
      (freeSigs r))
    {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV (dataOf r)) vs ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs)
    (hsol : ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval G O (programWithR (dataOf r) Rf r.equations extra fe)
      n (Env.Env [] bs) q = .Ok (.BoolV true) ∨
      hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
      QH G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r) (sigsR r) n
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) q)
    {M : SmtModel} (hwf : model_wf M)
    (hA : (∀ m, CallsOk G O (programWithR (dataOf r) Rf r.equations extra fe) (dataOf r)
      (sigsR r) m M) ∧ VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (Env.Env [] bs) M) :
    ∀ t ∈ r.base, __smtx_model_eval M (__eo_to_smt t) = SmtValue.Boolean true := by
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
  simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
  intro t ht
  obtain ⟨q, hq, -, h⟩ := baseFor_of_check hD hF (hplain.2 t ht)
  obtain ⟨n, hn⟩ := hsol q hq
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

/-- What `LamCore` asks of the equation `e` that the certificate decides: all of it but the value
of the code of the lambda, where it is a variable of the query, and the type of its closure. -/
def lamClosB (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, C) :: xs =>
    (match Γ.lookup c with
      | some C' => tyEqB D C' C
      | none => true) &&
    (S.any fun s => s.app && decide (s.name = (sigOf e).name) &&
      tysEqB D (s.params.map Prod.snd) ((sigOf e).params.map Prod.snd) &&
      tyEqB D s.ret (sigOf e).ret) &&
    decide ((sigOf e).params.map Prod.fst).Nodup &&
    ((sigOf e).params.all fun p => S.all fun s' => p.1 != s'.name) &&
    (kind D (sigOf e).ret).isSome &&
    decide (infer D S (xs ++ Γ) (bodyOf e) = kind D (sigOf e).ret) &&
    decide (e.params = ptys D (sigOf e).params) &&
    decide (__eo_to_smt e.term = .eq
      (spine (.UConst (nm (sigOf e).name) ((sigOf e).toDef D).ty)
        ((ptys D (sigOf e).params).map fun q => .UConst q.1 q.2))
      (tr D S (xs ++ Γ) (bodyOf e)))
  | [] => false

/-- The variables that are bound to values have values. -/
theorem bind_lookup_val : ∀ (ps : List (Id × Ty)) (vs : List Value) (bs : List Binding),
    bind_all (ps.map Prod.fst) vs = .Ok bs →
    ∀ x T, ps.lookup x = some T → ∃ v, lookup_var (env_vars (Env.Env [] bs)) x = .Ok v
  | [], _, _, _, x, T, hx => by simp at hx
  | (y, U) :: ps, [], bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    cases h
  | (y, U) :: ps, v :: vs, bs, h, x, T, hx => by
    simp only [List.map_cons] at h
    rw [bind_all] at h
    ok_split h
    rename_i bs' hbs'
    cases h
    by_cases hxy : x = y
    · subst hxy
      exact ⟨v, by simp only [env_vars]; rw [lookup_var, dite_eq_left_of_eq_true (eq_true rfl)]⟩
    · have hx' : ps.lookup x = some T := by
        have hb : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup, hb] at hx
        exact hx
      obtain ⟨w, hw⟩ := bind_lookup_val ps vs bs' hbs' x T hx'
      exact ⟨w, by
        simp only [env_vars] at hw ⊢
        rw [lookup_var, dite_eq_right_of_eq_false (eq_false hxy)]; exact hw⟩

/-- The variables bound to values have values. -/
theorem envBd_of_bind {ps : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (h : bind_all (ps.map Prod.fst) vs = .Ok bs) : EnvBd ps (Env.Env [] bs) :=
  bind_lookup_val ps vs bs h

/-- The equations of `es` that are those of closures of their bodies (`lamClosB`), each read in the
context of the query `Γ` and of the codes `Λ` of those kept before it. -/
def lamsKeep (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) :
    List (Id × Ty) → List Equation → List Equation
  | _, [] => []
  | Λ, e :: es =>
    if lamClosB D S (Γ ++ Λ) e then e :: lamsKeep D S Γ (Λ ++ (codeOf Γ e).toList) es
    else lamsKeep D S Γ Λ es

/-- The equations of the applications of the lambdas of `r` that are those of closures of their
bodies, up to the values of their codes (`lamClosB`), where the bodies read the variables of the
query and the codes of the lambdas before them as variables: all of them where their codes that are
not variables of the query are fresh (`codesB`), and otherwise those whose codes are variables. -/
def lamsOf (r : TermSteps) : List Equation :=
  -- the bodies read the variables of the query and the codes of the lambdas as variables, and
  -- not as calls of functions of no parameters (`globalsOf`)
  let L0 := r.lambdas.map fun e => { e with locals :=
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query ++
      codesOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.lambdas).map Prod.fst }
  let L := lamsKeep (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    [] L0
  if codesB (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r L
  then L
  else lamsKeep (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) []
    (L0.filter fun e => (codeOf (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e).isNone)

section Solutions

/-! ## The theorems on the solutions of the query

Each takes the soundness of the logic and of the oracle, and an accepted certificate whose steps
`r` pass their checks (the section variables below). The variants differ in what more they take
of the program and of the solution. -/

variable {G : Graph} {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) {certificate : Logos.Sexp} {checked : Checked}
  {r : TermSteps} (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String}
  {fns : FnHints}
include sound hO hTW hty hAccept

set_option hygiene false in
/-- The variables of the query of the steps `r`, with their types. -/
local notation "Γr" => varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query

set_option hygiene false in
/-- The program of the equations of `r`, with the refinements `Rf` of the fields of its
constructors and the functions `extra` after them. -/
local notation "Pr" => programWithR (dataOf r) Rf r.equations extra fe

section Guarded

/-! ### Steps read with guard symbols `gs`, which `hgs` vouches for -/

variable {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
  (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
  {Rf : List Refinement} {Rr : List ResultRef} {Ls : List Equation} {extra : List FunDef}
  (hapart : apart (dataOf r) (sigsR r) Γr r = true)
  (hRf : propsOk r Rf = true) (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
  (hU : FreeOk G O Pr (dataOf r) (sigsR r) (freeSigs r))
  (hRr : RrOk G O Pr (dataOf r) (sigsR r) Rr)
  (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
include hr hcheck htrust hsrc hapart hRf hG hU hRr hNA

end Guarded

/-! ### Steps read without guard symbols -/

variable (hr : termSteps checked tups fns = .ok r)
  (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
include hr hcheck htrust hsrc

section Apart

/-! ### Of the programs with refinements, and the queries told apart (`apart`) -/

variable {Rf : List Refinement} {Rr : List ResultRef} {Ls : List Equation} {extra : List FunDef}
  (hapart : apart (dataOf r) (sigsR r) Γr r = true)
  (hRf : propsOk r Rf = true) (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
  (hU : FreeOk G O Pr (dataOf r) (sigsR r) (freeSigs r))
  (hRr : RrOk G O Pr (dataOf r) (sigsR r) Rr)
  (hNA : (Rr ≠ [] ∨ Ls ≠ []) → NoApp (sigsR r))
include hapart hRf hG hU hRr hNA

end Apart

end Solutions

end Inox.Bridge
