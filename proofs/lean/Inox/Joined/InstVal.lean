/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BodyVal
public import Inox.Reached.CondAlls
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
# The instances of quantifiers whose bodies call functions

A quantifier skips the instances whose evaluation gets stuck, so an instance of a quantifier that
holds is true only where its body has a value. `eval_allsInst` (`Inox/Reached/CondAlls.lean`) covers
the bodies that never get stuck (`safeB`), which call no functions. Here is the general case: the
instance is true unless one of the conditions under which its body may have no value (`valC`) holds.
-/

namespace Inox.Rules
open Inox.Semantics Inox.Bridge Inox.Model
open Eo SmtEval Smtm Inox.Fresh Inox.Extend

variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

/-- The parameters `ps` of a quantifier of the query, bound to values of their types that terms `us`
of the query have: an expression of them and of the variables of the query has through the instance
at `us` the value that it has where they are bound. -/
theorem at_bounds (hty : LogosTyping) (hS : SigOk D S) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P D S n M) {vars : List Binding} (hE : EnvTy D Γ (.Env [] vars))
    (hV : VarsOk D Γ (.Env [] vars) M) (hBd : EnvBd Γ (.Env [] vars)) {ps : List (Id × Ty)}
    (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hn : (ps.map Prod.fst).Nodup) {us : List SmtTerm}
    (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M)) {bs : List Binding}
    (hbs : bind_all (ps.map Prod.fst) vs = .Ok bs) :
    At G O P D S M (ps ++ Γ) (substSmt (bindParams (ptys D ps) us))
      (boundModels D M ps (vs.map (trV D))) (.Env [] (append_env bs vars)) := by
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp
  have hsub : ∀ t, noBinder t = true → noVarB t = true →
      __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) t) =
        __smtx_model_eval (boundModels D M ps (vs.map (trV D))) t := fun t h h' => by
    rw [eval_subst hσ M _ h, bindingValues_bindParams, ← hv, boundModels, triples_eq_bindValues,
      eval_pushAll_noVar _ h']
  refine ⟨fun e T h => hsub _ (noBinder_tr h) (noVarB_tr h), hsub, wf_bounds hw (typedAll_trV hS.data M hvs),
    fun n => callsOk_bounds hB (hC n) _, varsOk_bounds hn hV hvs hbs, envTy_bounds hE hvs hbs,
    envBd_bounds hBd hvs hbs, rfl⟩

/-- The conditions under which the instance at `us` of a quantifier over `ps` of the body `b` may have
no value, given that the calls of `J` have some where their guards hold, also at values of the same SMT values
for the functions `Rs`: none where the body never
gets stuck. -/
def instC (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (Γ ps : List (Id × Ty))
    (b : Expr) (us : List SmtTerm) : List SmtTerm :=
  if safeB D S (ps ++ Γ) b then []
  else valC D S J Rs (ps ++ Γ) (substSmt (bindParams (ptys D ps) us)) b

/-- The instance of a universal quantifier that holds, at terms `us` of the sorts of its parameters
whose values are those of values `vs` that the program gives the types of the parameters, is true
unless one of the conditions of `instC` holds. -/
theorem eval_allsInstC [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {vars : List Binding}
    (hE : EnvTy D Γ (.Env [] vars)) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ (.Env [] vars) M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hBd : EnvBd Γ (.Env [] vars)) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {Rs : List Id} (hR : RespOk G O P D S Rs)
    (ha : asmC G O P (.Env [] vars) (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M)) :
    Hit M (instC D S J Rs Γ ps b us) ∨
      __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
        SmtValue.Boolean true := by
  unfold instC
  split
  · next hsb =>
    exact .inr (eval_allsInst hO hTW hty hS hP hE hw hc hV hB hn hb hsb hBd ha hp hvs hv)
  have hus := hvs.imp fun _ _ h => h.1
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs) (by simp [hus.length_eq])
  have hA := at_bounds (P := P) hty hS hw hc hE hV hBd hB hn hp hus hv hbs
  refine (valC_ok hO hty hS hP hw hJ hR hb hA).imp id fun ⟨n, v, hval⟩ => ?_
  rcases Inox.FLocal.asmC_inv hO ha with ⟨e, -⟩ | ⟨-, h3⟩
  · cases e
  have hpt : ∀ {vs : List Value} {ps : List (Id × Ty)} (env : Env),
      List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps →
      O.params_have_types P env vs (ps.map fun p => .Param p.1 p.2) = true := by
    intro vs ps env h
    induction h generalizing env with
    | nil => exact hO.params_have_types _ _ _ _ (by wf_leaf)
    | @cons v p vs ps h _ ih =>
      have h1 := ih (env_bind env p.1 v)
      have hw := hTW.wfc_params_cons (hTW.has_type (h.2 env))
        (hTW.wf (q := .params_have_types _ _ _ _) h1)
      rw [List.map_cons, (hTW.so hO).params_have_types _ _ _ _ hw]
      simp only [h.2, h1, Bool.and_self]
  obtain ⟨m, hi⟩ := h3 vs (fun _ => hpt _ hvs) fun _ _ ⟨m, hm⟩ => by
    simp only [finstanceA, params_map_ids, hbs] at hm
    have h1 := ev_mono hO (le_max_left n m) hval
    have h2 := (Inox.FMono.feval_mono_all hO (le_max_right n m) b _).stuck hm
    rw [h1] at h2
    cases h2
  replace hi := Inox.FMono.ftinstance_bool hi
    (by
      simp only [finstanceA, params_map_ids, hbs]
      exact fun v hv => (hA.bool hO hty hS hP hb hv).imp fun _ h => h.1)
  simp only [finstanceA, params_map_ids, hbs] at hi
  obtain ⟨c, hc', he⟩ := hA.bool hO hty hS hP hb hi
  cases hc'
  exact he

end Inox.Rules
