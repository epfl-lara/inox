/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.BodyVal
public import Inox.Reached.CondAlls
public import Inox.Bridge.StuckTerm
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
holds is true only where its body doesn't. `eval_allsInst` (`Inox/Reached/CondAlls.lean`) covers
the bodies that never get stuck (`safeB`). Here is the general case: the
instance is true unless one of the conditions under which its body may have no value (`valC`) holds, or
one of those under which it may get stuck (`stuckC`), where its calls aren't all known to have values: a
quantifier has no truth where an instance diverges, so that an instance that doesn't get stuck has a value.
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

/-- The conditions `G` with the terms `ts`. -/
def undersC (w : SmtTerm → SmtTerm) (ts : List SmtTerm) (G : List SmtTerm) : List SmtTerm :=
  ts.foldr (fun t G => underC (w t) G) G

/-- The operations `L`, each with facts of the path to it, are the only ones that may get stuck. -/
def riskIn (L : List (List (Expr × Bool) × Expr)) : Risks := fun Φ _ e =>
  L.any fun q => exprBeq q.2 e && q.1.all fun f => Φ.any fun g => exprBeq f.1 g.1 && f.2 == g.2

/-- The conditions under which an expression of variables of the types `Γ` may get stuck, given that the
calls of `J` have values where their guards hold, as terms of the query through `w`: those under which
one of its operations that may get stuck (`risksOf`) may have no value (`valC`), with the facts of the path
to it. The calls of functions that never get stuck are none of these, though they may diverge. -/
def stuckC (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (Γ : List (Id × Ty))
    (w : SmtTerm → SmtTerm) (e : Expr) : List SmtTerm :=
  let L := risksOf D S Γ [] e
  if dataCheck D && safeE D S (riskIn L) [] Γ e then
    L.flatMap fun q => undersC w (factTerms D S Γ q.1) (valC D S J Rs Γ w q.2)
  else [.Boolean true]

omit [FunTyping] in
theorem Hit.unders {M : SmtModel} {w : SmtTerm → SmtTerm} {G : List SmtTerm} (h : Hit M G) :
    ∀ {ts : List SmtTerm}, (∀ t ∈ ts, __smtx_model_eval M (w t) = .Boolean true) → Hit M (undersC w ts G)
  | [], _ => h
  | t :: _, ht => Hit.under (ht t List.mem_cons_self)
      (Hit.unders h fun t' h' => ht t' (List.mem_cons_of_mem _ h'))

/-- One of the conditions of `stuckC` holds where the expression gets stuck. -/
theorem stuckC_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {M : SmtModel} (hw : model_wf M) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {Rs : List Id} (hR : RespOk G O P D S Rs) {e : Expr} {T : Ty} (h : HasTy D S Γ e T)
    {w : SmtTerm → SmtTerm} {N : SmtModel} {env : Env} (hA : At G O P D S M Γ w N env) {n : Int}
    (hst : feval G O P n env e = .Stuck) : Hit M (stuckC D S J Rs Γ w e) := by
  unfold stuckC
  dsimp only
  split
  swap
  · exact hit_true
  next hs =>
  obtain ⟨hD, hs⟩ := (Bool.and_eq_true _ _).mp hs
  have hF := foData_of_check hD
  by_contra hno
  refine noStuckP hO hty hS hP.data (call_ty' hO hty hS hP n) h hs env hA.ty hA.bd ?_
    (fun _ hq => nomatch hq) hst
  intro Φ o T' ho ho' hΦ _ hst'
  obtain ⟨q, hq, hqo⟩ := List.any_eq_true.mp ho'
  obtain ⟨hqe, hqf⟩ := (Bool.and_eq_true _ _).mp hqo
  obtain rfl := exprBeq_eq _ _ hqe
  refine hno ?_
  rcases valC_ok hO hty hS hP hw hJ hR ho hA with hit | hval
  swap
  · exact absurd hval (not_val_of_stuck hO hst')
  obtain ⟨g, hg, hgt⟩ := hit.unders (w := w) (ts := factTerms D S Γ q.1) fun t ht => by
    have hb : noBinder t = true ∧ noVarB t = true := by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
      have hT := infer_sound hS.data hF S Γ _ _ (of_decide_eq_true (List.mem_filter.mp hf).2)
      split
      · exact ⟨noBinder_tr hT, noVarB_tr hT⟩
      · exact ⟨by simpa [noBinder] using noBinder_tr hT, by simpa [noVarB] using noVarB_tr hT⟩
    rw [hA.subst t hb.1 hb.2]
    refine factTerms_true hO hty hS hP hA.ty hA.wf hA.calls hA.vars hF (n := n) (fun f hf => ?_) t ht
    obtain ⟨g, hg, hfg⟩ := List.any_eq_true.mp (List.all_eq_true.mp hqf f hf)
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hfg
    rw [exprBeq_eq _ _ h1, eq_of_beq h2]
    exact hΦ g hg
  exact ⟨g, List.mem_flatMap.mpr ⟨q, hq, hg⟩, hgt⟩

/-- The conditions under which the instance at `us` of a quantifier over `ps` of the body `b` may have
no value, given that the calls of `J` have some where their guards hold, also at values of the same SMT values
for the functions `Rs`: none where the body never
gets stuck, and those under which it may get stuck where the calls of `J` leave open whether it has a value,
unless these say nothing. -/
def instC (D : List Data) (S : List Sig) (J : List (SmtTerm × SmtTerm)) (Rs : List Id) (Γ ps : List (Id × Ty))
    (b : Expr) (us : List SmtTerm) : List SmtTerm :=
  if safeB D S (ps ++ Γ) b then []
  else
    let w := substSmt (bindParams (ptys D ps) us)
    let V := valC D S J Rs (ps ++ Γ) w b
    if V.isEmpty then V else
      let K := stuckC D S J Rs (ps ++ Γ) w b
      if K.contains (.Boolean true) then V else K

/-- The body of a universal quantifier that holds is true, at values that the program gives the types of the
parameters and that terms `us` of the query have, unless one of the conditions of `instC` holds. -/
theorem runs_allsInstC [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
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
      ∃ N env n, At G O P D S M (ps ++ Γ) (substSmt (bindParams (ptys D ps) us)) N env ∧
        feval G O P n env b = .Ok (.BoolV true) := by
  have hus := hvs.imp fun _ _ h => h.1
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs) (by simp [hus.length_eq])
  have hA := at_bounds (P := P) hty hS hw hc hE hV hBd hB hn hp hus hv hbs
  by_cases hst : ∃ m, finstance G O P m (.Env [] vars) (ps.map fun p => .Param p.1 p.2) vs b = .Stuck
  · left
    obtain ⟨m, hm⟩ := hst
    simp only [finstanceA, params_map_ids, hbs] at hm
    unfold instC
    split
    · next hsb =>
      exact absurd hm (noStuck hO hty hS hP.data (call_ty' hO hty hS hP m) hb hsb _ hA.ty hA.bd)
    · dsimp only
      have hV := (valC_ok hO hty hS hP hw hJ hR hb hA).resolve_right (not_val_of_stuck hO hm)
      split
      · exact hV
      split
      · exact hV
      · exact stuckC_ok hO hty hS hP hw hJ hR hb hA hm
  right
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
  obtain ⟨m, hi⟩ := h3 vs (fun _ => hpt _ hvs) fun _ _ => hst
  replace hi := Inox.FMono.ftinstance_bool hi
    (by
      simp only [finstanceA, params_map_ids, hbs]
      exact fun v hv => (hA.bool hO hty hS hP hb hv).imp fun _ h => h.1)
  simp only [finstanceA, params_map_ids, hbs] at hi
  exact ⟨_, _, m, hA, hi⟩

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
  refine (runs_allsInstC hO hTW hty hS hP hE hw hc hV hB hn hb hBd hJ hR ha hp hvs hv).imp id ?_
  rintro ⟨N, env, n, hA, hi⟩
  obtain ⟨c, hc', he⟩ := hA.bool hO hty hS hP hb hi
  cases hc'
  exact he

/-- **The calls of the instance of a quantifier have values**: those that evaluation goes through in the
instance at `us` of the body of a universal quantifier that holds, unless one of the conditions of `instC`
holds. -/
theorem called_allsInstC [G.Reads] (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping)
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
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M)) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {c : SmtTerm}
    (hr : reachesW (substSmt (bindParams (ptys D ps) us)) K c true (tr D S (ps ++ Γ) b) = true) :
    Hit M (instC D S J Rs Γ ps b us) ∨ Called G O P D S M c := by
  refine (runs_allsInstC hO hTW hty hS hP hE hw hc hV hB hn hb hBd hJ hR ha hp hvs hv).imp id ?_
  rintro ⟨N, env, n, hA, hi⟩
  obtain ⟨s2, hs2, us0, vs0, rfl, hus0, hvs0, hcall0⟩ :=
    called_of_reachesW hO hty hS hP (call_ty' hO hty hS hP n) hb _ _ hA.ty hi N hA.wf (hA.calls n) hA.vars M _ hw
      hA.through K hK c hr
  refine ⟨s2, hs2, us0.map (substSmt _), vs0, ?_, by rw [List.map_map]; exact hus0, hvs0, hcall0⟩
  rw [substSmt_spine]
  congr 1
  simp only [substSmt, substConst]
  rw [List.find?_eq_none.mpr]
  intro e he hbe
  simp only [Bool.and_eq_true, beq_iff_eq] at hbe
  have hm := mem_bindParams he
  rw [ptys, List.mem_map] at hm
  obtain ⟨z, hz, hze⟩ := hm
  exact (hB z hz).fresh s2 hs2 (nm_inj ((congrArg Prod.fst hze).trans hbe.1))

end Inox.Rules
