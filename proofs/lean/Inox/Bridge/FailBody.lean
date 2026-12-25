/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.PropFail
public import Inox.AvoidVar
public import Inox.Reached.CondAlls
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# The failures of bodies under assumptions of propositions

`failBodyP` is `failT` that also gives the failure of the assumptions `PropAssume p b` of
propositions of `propB` (`falseIff_propAssume`), such as those that the refinements of the
parameters and the results of functions lower to. Their terms have the quantifiers of the
propositions. `failKWP` is `failKW` with `failBodyP` for the bodies, whose terms are substituted
at the arguments of the calls also where they have quantifiers, when the arguments have no variables
(`eval_substQ`). `eval_allsInst_or_failsP` is `eval_allsInst_or_fails` for these terms: at an
instance of a quantifier, the term of the failure of the body is evaluated where the bound variables
of the quantifier have the values of the instance, which it doesn't read (`eval_push_avoid`).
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

/-- `failT`, and the failure `(or (not p) fb)` of the assumptions `PropAssume p b` of propositions of
`propB` (with parameters of quantifiers of `dataFree` types), for the failure `fb` of `b`. -/
def failBodyP (D : List Data) (S : List Sig) (call : Id → List SmtTerm → Option SmtTerm)
    (Γ : List (Id × Ty)) : Expr → Option SmtTerm
  | .PropAssume p b =>
    if propB D S true call Γ p then
      (failBodyP D S call Γ b).map fun y => .or (.not (tr D S Γ p)) y
    else none
  | e => failT D S call (fun _ _ => none) Γ e

theorem failBodyP_eq {D : List Data} {S : List Sig} {call : Id → List SmtTerm → Option SmtTerm}
    {Γ : List (Id × Ty)} {e : Expr} (h : ∀ p b, e ≠ .PropAssume p b) :
    failBodyP D S call Γ e = failT D S call (fun _ _ => none) Γ e := by
  cases e <;> first
    | rfl
    | exact absurd rfl (h _ _)

theorem hasTy_propAssume_body {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {p b : Expr}
    {T : Ty} (h : HasTy D S Γ (.PropAssume p b) T) : HasTy D S Γ b T := by
  cases h <;> assumption

section Spec
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The term of `failBodyP` is false exactly where the expression has a value, in the models where
the calls and the variables agree (`failT_spec`). -/
theorem failBodyP_spec [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hTW : O.TypingWF P) (hS : SigOk D S)
    (hF : FoData D) (hP : ProgTy G O D S P) {call : Id → List SmtTerm → Option SmtTerm}
    (hcall : CallSpec G O P D S call) :
    ∀ (n : Nat) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}, sizeOf e < n → HasTy D S Γ e T →
      ∀ {env : Env} {M : SmtModel}, EnvTy D Γ env →
      (∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v) →
      model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
      ∀ {t : SmtTerm}, failBodyP D S call Γ e = some t → FalseIff M t (Val G O P env e)
  | 0, _, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, Γ, e, T, hs, h => by
    intro hE hV hw hc hVars t ht
    by_cases hpa : ∃ p b, e = .PropAssume p b
    · obtain ⟨p, b, rfl⟩ := hpa
      rw [failBodyP] at ht
      split at ht
      swap
      · cases ht
      next hp =>
      obtain ⟨fb, hfb, rfl⟩ := Option.map_eq_some_iff.mp ht
      have hb := hasTy_propAssume_body h
      exact falseIff_propAssume hO
        (propB_agree hO hty hTW hS hF hP (free := true) (fun h => absurd h (by decide)) hcall hp) ⟨hE, hV, hw, hc, hVars⟩
        (failBodyP_spec hO hty hTW hS hF hP hcall n (by simp at hs; omega) hb hE hV hw hc hVars hfb)
    · rw [failBodyP_eq fun p b he => hpa ⟨p, b, he⟩] at ht
      exact failT_spec hO hty hS hP hcall h hE hV hw hc hVars appSpec_none ht

/-! ## The failures of the calls -/

/-- `failKW` with the failures `failBodyP` of the bodies, whose terms are substituted at the
arguments where they have no binders, or where they have quantifiers and the arguments have no
variables. -/
def failKWP (D : List Data) (S : List Sig) (base : Id → List SmtTerm → Option SmtTerm)
    (B : List (Sig × Expr)) : Nat → Id → List SmtTerm → Option SmtTerm
  | 0, f, ts => base f ts
  | k + 1, f, ts =>
    match B.find? (·.1.name == f) with
    | some (s, body) =>
      (failBodyP D S (failKWP D S base B k) s.params body).bind fun ft =>
        if ((noBinder ft || (quantOnly ft && ts.all noVarB)) && paramsB (ptys D s.params) ts) = true
        then some (substSmt (bindParams (ptys D s.params) ts) ft)
        else none
    | none => base f ts

theorem noVarB_of_mem_bindParams : ∀ {ps : List (native_String × SmtType)} {us : List SmtTerm},
    (us.all noVarB) = true → ∀ e ∈ bindParams ps us, noVarB e.2.2 = true
  | [], _, _, e, he => by simp [bindParams] at he
  | _ :: _, [], _, e, he => by simp [bindParams] at he
  | p :: ps, u :: us, h, e, he => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [bindParams, List.zipWith_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact noVarB_of_mem_bindParams h.2 e he

/-- Substituting the terms `us` for the parameters `ps` in a term without binders, or with
quantifiers where the terms have no variables, gives the value of the term where the parameters
have the values of the terms (`eval_subst`, `eval_substQ`). -/
theorem eval_subst_params (hty : LogosTyping) {M : SmtModel} (hw : model_wf M)
    {ps : List (native_String × SmtType)} {us : List SmtTerm} (hp : paramsB ps us = true)
    {ft : SmtTerm} (h : (noBinder ft || (quantOnly ft && us.all noVarB)) = true) :
    __smtx_model_eval M (substSmt (bindParams ps us) ft) =
      __smtx_model_eval (setConsts M (bindValues ps (us.map (__smtx_model_eval M)))) ft := by
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hw hp
  rw [← bindingValues_bindParams]
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact eval_subst hσ M _ h
  · simp only [Bool.and_eq_true] at h
    exact eval_substQ (fun e he => ⟨(hσ e he).1, (hσ e he).2, noVarB_of_mem_bindParams h.2 e he⟩)
      M _ h.1

/-- The terms of `failKWP` are those of the failures of the calls, where those of `base` are. -/
theorem failKWP_spec [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hTW : O.TypingWF P) (hS : SigOk D S)
    (hF : FoData D) (hP : ProgTy G O D S P) {base : Id → List SmtTerm → Option SmtTerm}
    (hbase : CallSpec G O P D S base) {B : List (Sig × Expr)}
    (hB : ∀ p ∈ B, p.1 ∈ S ∧ HasBody G P p.1 p.2 ∧ HasTy D S p.1.params p.2 p.1.ret) :
    ∀ k : Nat, CallSpec G O P D S (failKWP D S base B k)
  | 0 => hbase
  | k + 1 => by
    intro s hs M hwf hC vs ts hvs hts tenv t ht
    rw [failKWP] at ht
    split at ht
    swap
    · exact hbase s hs hwf hC vs ts hvs hts tenv ht
    next s' body hfind =>
    obtain ⟨hs', hbody, hbty⟩ := hB _ (List.mem_of_find?_eq_some hfind)
    have hname := List.find?_some hfind
    simp only [beq_iff_eq] at hname
    have hss : s' = s := sig_eq_of_name hS.nodup hs' hs hname
    subst hss
    simp only [Option.bind_eq_some_iff] at ht
    obtain ⟨ft, hft, ht⟩ := ht
    split at ht
    swap
    · cases ht
    next hc =>
    cases ht
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS (hS.fresh s' hs)
      hwf hvs
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s'.params.map Prod.fst) (vs := vs)
      (by simpa using hvs.length_eq.symm)
    have hE : EnvTy D s'.params (Env.Env (bind_types [] [] tenv) bs) := by
      intro x T hx w hw
      obtain ⟨u, hu, huT⟩ := bind_lookup s'.params vs bs hbs hvs x T hx
      rw [lookup_var_det hw hu]
      exact huT
    have htot : ∀ x T, s'.params.lookup x = some T →
        ∃ v, lookup_var (env_vars (Env.Env (bind_types [] [] tenv) bs)) x = .Ok v := by
      intro x T hx
      obtain ⟨u, hu, -⟩ := bind_lookup s'.params vs bs hbs hvs x T hx
      exact ⟨u, hu⟩
    have hV : VarsOk D s'.params (Env.Env (bind_types [] [] tenv) bs)
        (setConsts M (bindValues (ptys D s'.params) (vs.map (trV D)))) :=
      fun x T hx v hv => hVgen bs hbs x T hx v hv
    obtain ⟨b, hb, hbp⟩ := failBodyP_spec hO hty hTW hS hF hP (failKWP_spec hO hty hTW hS hF hP hbase hB k)
      _ (Nat.lt_succ_self _) hbty hE htot hwf' (fun m => hcallsT m (hC m)) hV hft
    refine ⟨b, ?_, hbp.trans ⟨?_, ?_⟩⟩
    · rw [eval_subst_params hty hwf hc.2 hc.1, hts]
      exact hb
    · rintro ⟨n, v, hv⟩
      refine ⟨max n 0 + 1, v, ?_⟩
      rw [fcall_body hbody (by omega), hbs]
      exact val_le hO (by omega) hv
    · rintro ⟨n, v, hv⟩
      by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hv
        cases hv
      · rw [fcall_body hbody hn, hbs] at hv
        exact ⟨_, _, hv⟩

/-! ## Instances of quantifiers whose bodies fail -/

omit [FunTyping] [FunCodes] in
/-- The values of terms that don't read the variables `ks` don't depend on them. -/
theorem eval_pushAll_avoid (σ : List (native_String × SmtType × SmtValue)) {u : SmtTerm} :
    ∀ {M : SmtModel} (ks : List (native_String × SmtType)) (ws : List SmtValue),
      (∀ k ∈ ks, avoidK k u = true) →
      __smtx_model_eval (setConsts (pushAll M ks ws) σ) u = __smtx_model_eval (setConsts M σ) u
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | M, (s, T) :: ks, w :: ws, h => by
    rw [pushAll, eval_pushAll_avoid σ ks ws (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      ← push_setConsts, eval_push_avoid s T w _ u (h _ List.mem_cons_self)]

/-- `eval_allsInst_or_fails` for the failures `failBodyP` of the bodies, whose terms may have
quantifiers that don't read the bound variables of the parameters. -/
theorem eval_allsInst_or_failsP [G.Reads] (hO : O.Sound) (hTW : O.TypingWF P)
    (hty : LogosTyping) (hS : SigOk D S) (hF : FoData D) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)}
    {env : Env} (hE : EnvTy D Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hBd : EnvBd Γ env)
    (ha : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} (hp : paramsB (ptys D ps) us = true) {vs : List Value}
    (hvs : List.Forall₂ (fun v p => HasV D v p.2 ∧ ∀ env', O.has_type P env' v p.2 = true) vs ps)
    (hv : vs.map (trV D) = us.map (__smtx_model_eval M))
    {call : Id → List SmtTerm → Option SmtTerm} (hcall : CallSpec G O P D S call) {ft : SmtTerm}
    (hft : failBodyP D S call (ps ++ Γ) b = some ft)
    (hsub : (noBinder ft || (quantOnly ft && us.all noVarB)) = true)
    (havoid : ∀ k ∈ ptys D ps, avoidK k ft = true) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
        SmtValue.Boolean true ∨
      __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) ft) = SmtValue.Boolean true := by
  by_cases hst : ∃ m, finstance G O P m env (ps.map fun p => .Param p.1 p.2) vs b = .Stuck
  swap
  · exact .inl (eval_allsInst_of hO hTW hty hS hP hE hw hc hV hB hn hb ha hp hvs hv
      fun _ _ => hst)
  right
  cases env with
  | Env tys vars =>
  have hus := hvs.imp fun _ _ h => h.1
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hus])
  obtain ⟨m, hst⟩ := hst
  simp only [finstanceA, params_map_ids, hbs] at hst
  obtain ⟨bb, hbb, hbf⟩ := failBodyP_spec hO hty hTW hS hF hP hcall _ (Nat.lt_succ_self _) hb
    (envTy_bounds hE hus hbs) (envBd_bounds hBd hus hbs) (wf_bounds hw (typedAll_trV hS.data M hus))
    (fun m => callsOk_bounds hB (hc m) _) (varsOk_bounds hn hV hus hbs) hft
  have hnv' : ¬ Val G O P (.Env tys (append_env bs vars)) b := by
    rintro ⟨n, v, h⟩
    have h1 := (Inox.FMono.feval_mono_all hO (le_max_left n m) b _).ok h
    have h2 := (Inox.FMono.feval_mono_all hO (le_max_right n m) b _).stuck hst
    rw [h1] at h2
    cases h2
  have hbT : bb = true := by
    cases bb
    · exact absurd (hbf.mp rfl) hnv'
    · rfl
  subst hbT
  refine Eq.trans ?_ hbb
  rw [eval_subst_params hty hw hp hsub, ← hv, boundModels, triples_eq_bindValues,
    eval_pushAll_avoid _ _ _ havoid]

end Spec

end Inox.Bridge
