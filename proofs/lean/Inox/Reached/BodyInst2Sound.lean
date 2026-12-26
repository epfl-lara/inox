/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Sound
public import Inox.Reached.BodyInst2
public import Inox.QuantSubst
public import Inox.SubstVar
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
# Instances of quantifiers of two variables that bodies assume hold

Where evaluation goes through the assumption of a universal quantifier of several variables in a
call that gives a value, the quantifier is true for Inox, so its term, with the arguments of the
call for the parameters, is true (`ev_foralls`, `eval_substQ`). Its instance at constants then
holds (`forall2_inst`), which gives `bodyInst2_sound`.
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

section Sound
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- What `inst2` accepts holds where the quantifier does. -/
theorem inst2_sound (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {φ ψ : SmtTerm}
    (h : inst2 φ ψ = true) (hφ : __smtx_model_eval M φ = .Boolean true) :
    __smtx_model_eval M ψ = .Boolean true := by
  unfold inst2 at h
  split at h
  swap
  · cases h
  rename_i s1 T1 s2 T2 b
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hnb, hbt⟩, hT1⟩, hT2⟩, k1, -, hk1, k2, -, hk2, rfl⟩ := h
  exact forall2_inst hw hnb hT1 hT2 (fun w1 w2 h1 c1 h2 c2 =>
    eval_bool hty (wf_push (wf_push hw s1 h1 c1) s2 h2
      (by rw [show (native_model_push M s1 T1 w1).usortDom = M.usortDom from rfl]; exact c2))
      hbt) hφ

theorem quantOnly_exs : ∀ (ks : List (native_String × SmtType)) (t : SmtTerm),
    quantOnly t = true → quantOnly (exs ks t) = true
  | [], _, h => h
  | _ :: ks, t, h => by simp only [exs, quantOnly]; exact quantOnly_exs ks t h

/-- The term of a universal quantifier of several parameters over a Boolean of the fragment has
no binders but quantifiers. -/
theorem quantOnly_tr_foralls {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {q : Expr}
    (hq : HasTy D S (ps ++ Γ) q .BooleanType) :
    quantOnly (tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q)) = true := by
  have htr : tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) q) =
      .not (exs (ptys D ps) (.not (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) q)))) := by
    simp [tr, paramPairs_map]
  rw [htr]
  simp only [quantOnly]
  apply quantOnly_exs
  simp only [quantOnly]
  apply quantOnly_substSmt
  · intro e he
    simp only [boundSubst, List.mem_map] at he
    obtain ⟨k, -, rfl⟩ := he
    rfl
  · exact quantOnly_of_noBinder _ (noBinder_tr hq)

/-- An instance of a universal quantifier of two variables that a body assumes, where evaluation
goes through the assumption in a call that gives a value, holds, in a program without
refinements. -/
theorem bodyInst2B_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G O P D S e) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O P D S m M) {K : List (SmtTerm × Bool)} (hK : KSound M K)
    {ψ c' : SmtTerm} (hpar : Called G O P D S M c') (h : bodyInst2B D S eqs K ψ c' = true) :
    __smtx_model_eval M ψ = SmtValue.Boolean true := by
  simp only [bodyInst2B, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hnv, e, he, ⟨hhead, hparams⟩, a, _, h⟩ := h
  obtain ⟨hs, hbody, hbty, hpe, hterm⟩ := hE e he
  obtain ⟨s', hs', us, vs, rfl, hus, hvs, n, v, hcall⟩ := hpar
  simp only [lhsOf, hterm, decide_eq_true_eq, smtHead_spine, smtArgs_spine, smtHead, smtArgs,
    List.nil_append] at hhead hparams hnv h
  have hss : sigOf e = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj (uconst_inj hhead))
  subst hss
  obtain ⟨hσ, _⟩ := params_of_paramsB hty hw hparams
  obtain ⟨hw', hc0', hV'⟩ := bound_model (G := G) (O := O) (P := P) hS hs hw hvs
  have hc' := fun m => hc0' m (hcalls m)
  have hM' : setConsts M (bindingValues M (bindParams e.params us)) =
      setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D))) := by
    rw [bindingValues_bindParams, hpe, hus]
  have hT : Through D S (sigOf e).params (substSmt (bindParams e.params us)) M
      (setConsts M (bindValues (ptys D (sigOf e).params) (vs.map (trV D)))) := by
    intro e' T' h'
    rw [← hM']
    exact eval_subst hσ M _ (noBinder_tr h')
  have hnvσ : ∀ q ∈ bindParams e.params us, noVarB q.2.2 = true :=
    fun q hq => hnv _ (mem_bindParams_snd hq)
  have hWB : BinderFree (substSmt (bindParams e.params us)) :=
    fun t ht => noBinder_substSmt (fun q hq => noBinder_of_noVarB _ (hnvσ q hq)) t ht
  obtain ⟨⟨hr, hm⟩, hRq⟩ := h
  obtain ⟨bs, _, hbs, hA⟩ :=
    assumed_of_call hO hty hS hP hbody hbty hvs (hcall.call hP hs hbody) hw' hc' hV' hw hT hK hr
  refine inst2_sound hty hw hm ?_
  have hshape : ∃ s1 T1 s2 T2 b, substSmt (bindParams e.params us) (tr D S (sigOf e).params a) =
      .not (.exists s1 T1 (.exists s2 T2 (.not b))) := by
    unfold inst2 at hm
    split at hm
    · next s1 T1 s2 T2 b heq => exact ⟨s1, T1, s2, T2, b, heq⟩
    · cases hm
  obtain ⟨s1, T1, s2, T2, b, hφ⟩ := hshape
  rcases hA with ⟨hnb, _⟩ | ⟨x, T', q, hB, hq, _, hφ', hF⟩ | ⟨ps, q, hl, hB, hn, hq, hsq, hφ', hF⟩
  · have := hnb hWB
    rw [hφ] at this
    simp [noBinder] at this
  · rw [hφ, tr_forall] at hφ'
    simp [substSmt, boundSubst, ptys] at hφ'
  · have hne : ps ≠ [] := fun h => by simp [h] at hl
    have hEnv : EnvTy D (sigOf e).params (Env.Env (bind_types [] [] []) bs) := by
      intro y U hy v hv
      obtain ⟨u', hu', hu'T⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
      rw [lookup_var_det hv hu']; exact hu'T
    have hBd : EnvBd (sigOf e).params (Env.Env (bind_types [] [] []) bs) := fun y U hy => by
      obtain ⟨u', hu', -⟩ := bind_lookup (sigOf e).params vs bs hbs hvs y U hy
      exact ⟨u', hu'⟩
    have hR' := qNoReal_forall (qNoReal_substSmt _ _ (hφ' ▸ hRq))
    have hQ := ev_foralls hO hS hP.data hpl hne hB
      (fun p hp => hR' p (by simpa [paramPairs_map] using hp)) hn hq
      (fun m => ev hO hty hS hP.data (call_ty' hO hty hS hP m) hq)
      (fun _ m => noStuck hO hty hS hP.data (call_ty' hO hty hS hP m) hq hsq) _ _ hEnv hBd hF _
      hw' hc' (hV' _ hbs)
    rw [← hφ', eval_substQ (fun b hb => ⟨(hσ b hb).1, (hσ b hb).2, hnvσ b hb⟩) M _
      (quantOnly_tr_foralls hq), hM']
    exact hQ

/-- A clause that states an instance of a universal quantifier of two variables that a body
assumes, where the guard of the call holds, is true, in a program without refinements. -/
theorem bodyInst2_sound [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    (hE : ∀ e ∈ p.eqs, EqBody G O P D S e) {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P D S M J)
    {φ : SmtTerm} (h : p.bodyInst2 D S J φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  unfold Paths.bodyInst2 at h
  split at h
  · next g ψ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨hg, hψ⟩, q, hq, hk, ha⟩ := h
    show __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M ψ) = _
    obtain ⟨bg, hbg⟩ := eval_bool hty hM.wf hg
    cases bg
    · obtain ⟨b, hb⟩ := eval_bool hty hM.wf hψ
      rw [hbg, hb]
      cases b <;> rfl
    · have hK := kSound_under hty hM.wf (kSound_append
        (kSound_closeK hM.close (p.defs.length + p.ones.length) (lits_sound g true hbg)) hM.known)
      have hpar := hJ q hq (hK _ (known_mem hk))
      have hψv : __smtx_model_eval M ψ = SmtValue.Boolean true := by
        rcases Bool.or_eq_true_iff.mp ha with ha | ha
        · exact bodyInst2B_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar ha
        · obtain ⟨h', ψ', rfl⟩ : ∃ h' ψ', ψ = .imp h' ψ' := by
            cases ψ <;> simp_all
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          have hψ' := bodyInst2B_sound hO hty hS hP hpl hE hM.wf hM.calls hK hpar ha.2
          show __smtx_model_eval_imp (__smtx_model_eval M h') (__smtx_model_eval M ψ') = _
          rw [hψ']
          exact eval_imp_true hty hM.wf ha.1
      rw [hψv]
      exact eval_imp_true hty hM.wf hg
  · simp at h

end Sound

end Inox.Bridge
