/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Model.Context
import all Inox.FEval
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

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]
open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)
variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

set_option linter.unusedVariables false

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the values of the variables of the query, and the facts of the functions, lambdas and witnesses that the graph answers. -/
theorem linkModel_keyA {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} :
    let cd : Ty → Value → ℤ :=
      linkCd O R.program
    let AW0 : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs)) (Link.exs R)
    let AW : List (Semantics.Id × Value) :=
      Link.allWits O R L AW0
    let AWg : List (Semantics.Id × Value) :=
      List.flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs)) (Link.exs R)
    let WD : Semantics.Id → Option Bool :=
      truthVal O R r L (Env.Env [] bs)
    let gS : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    LinkModelCtx0 O r R L0 vs bs cd L AW0 AW AWg WD gS →
    ∃ bs', LinkModelCtx1 O r R L0 vs bs cd L AW0 AW AWg WD gS (queryVal O cd R r L bs AW AWg WD) bs' := by
  intro cd AW0 AW AWg WD gS hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl, hgiOk⟩ := id hK
  let g : Id → Value := queryVal O cd R r L bs AW AWg WD
  have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v) := by
    intro x T y hx hy
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsN x T hx
    exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
  -- the values of the datatypes of the elements of the sets and the maps of the variables
  have hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R) := dataHas_link hC.ctorInj hdm
  have hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none → L.fk R T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
    intro x T hx hf hs hk
    have := (hprim _ (Inox.Lowered.mem_of_lookup hx)).1
    simp only [hf, hs, hk, Bool.or_false, Option.isSome_none] at this
    exact this
  obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
  have hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
      CVal O R.program (erase T) v ∧ Has (L.sig R).kinds (CodeTy O R L) k v := by
    intro x T k v hx hk hv
    have he := (hprim _ (Inox.Lowered.mem_of_lookup hx)).2
    simp only [hk, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at he
    obtain ⟨he, hi⟩ := he
    have he := Inox.Lowered.tyEq_eq _ _ _ he
    obtain ⟨v', hv', ht⟩ := hVO x T hx
    rw [hv] at hv'; cases hv'
    have hsy : ByResults.on → PerS O R.program (erase T) v v := fun on => by
      have hlo := PerLink.looses (O := O) (R := R) (L := L) on
      rcases PerLink.var (O := O) (R := R) (L := L) on x T hx (by rw [hk]; rfl) with ⟨h1, h2⟩ | ⟨h1 | ⟨h1, h3⟩, h2⟩
      rotate_left
      · exact (PerLink.res (L := L) on).loose _ _ (selfFn_res (hlo ▸ h1)) h2 (erase_erase T) (he ▸ tcv_of_clTy hO hTW
          (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht)
      · exact innerTy_per hO hTW on (fk_spec hk).2.2.2 h1 h3 h2 he (he ▸ tcv_of_clTy hO hTW
          (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht) ht
      have ht' : O.has_type R.program (.Env [] bs) v (erase T) = true := by
        rcases h2 with h2 | ⟨h2, h3⟩
        · rwa [h2] at ht
        · rw [← he]; exact has_type_erase_isFn hO hTW h2 (fun _ => h3) ht bs
      exact (((PerLink.res (L := L) on).told.1 _ (hlo ▸ h1) _ v).1 ht').2 on
    have hc : CVal O R.program (erase T) v := ⟨he ▸ tcv_of_clTy hO hTW
      (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht, hsy⟩
    exact ⟨hc, innerTy_has hO hTW (fk_spec hk).2.2.2 hi he hc ht⟩
  have hvC : ∀ x T0 v, R.vars.lookup x = some T0 → lookup_var bs x = .Ok v →
      HasColls (Dist O R.program) v := by
    intro x T0 v hx hv
    obtain ⟨v', hv', ht⟩ := hVO x T0 hx
    rw [hv] at hv'; cases hv'
    exact hasColls_of_has_type hO hTW.toAnswered ht
  have hEnv := noInput_env (G := appGraph cd O R L (codesT O R.program cd) (dataOf r))
    (P0 := linkProgram R r L0) (fun _ h => h) linkCT_takes hC hlinkL hLp0 hFb0 hbs (hff.imp fun _ _ => .inl)
    ((heldAt_vars hO hTW hft R.vars vs (fun _ h => h) hvsO).imp fun _ _ h _ _ _ => h) hg hl' hDH hpd hO hTW
      (fun x T k v h1 h2 h3 => (hfkT x T k v h1 h2 h3).2) hvC
  have hEnvO := noInput_env (G := appGraph cd O R L (codesT O R.program cd) (dataOf r))
    (P0 := linkProgram R r L0) (fun _ h => h) ownCT_takes hC hlinkL hLp0 hFb0 hbs (hff.imp fun _ _ => .inl)
    ((heldAt_vars hO hTW hft R.vars vs (fun _ h => h) hvsO).imp fun _ _ h _ _ _ => h) hg hl' (dataHas_link hC.ctorInj hdm)
    hpd hO hTW (fun x T k v h1 h2 h3 => (hfkT x T k v h1 h2 h3).2) hvC
  -- an uninterpreted function that has an interpretation at the type arguments that the link
  -- gives it is answered by the code of that interpretation
  have hUnI : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
      (L.θs.lookup f).getD [] = θ → ∀ {f0 tps0 ps pts0 r0 b},
      lookup_interpretation R.interps (L.fn f) θ = .Ok (.Interpretation f0 tps0 ps pts0 r0 b) →
      ∃ T, interpAt R (L.fn f) θ = interpClosure T ps b ∧ CodeTy O R L g (interpAt R (L.fn f) θ) ∧
        ∃ B, codesAt (linkCT O cd R L) g (codesT O R.program cd)
            (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) = some B ∧ B (interpAt R (L.fn f) θ) ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
            gc [] = .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) := by
    intro f c0 g θ hc hg hθ f0 tps0 ps _ _ b hl
    have hm := Inox.Lowered.mem_of_lookup hc
    obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
    have hfm := List.mem_of_find?_eq_some hfd
    have hff : f' = L.fn f := by simpa using List.find?_some hfd
    subst hff
    -- the type of the function at `θ`, which applications of its function values have
    have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
      rcases hθs : L.θs.lookup f with _ | θ'
      · rw [hθs, Option.getD_none] at hθ
        subst hθ
        obtain ⟨rfl, hfn⟩ := htp0 hθs
        rw [hfn] at hfd
        exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
      · rw [hθs, Option.getD_some] at hθ
        subst hθ
        obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
        exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
    obtain ⟨hmi, ps', _, _, b', hi⟩ := lookup_interpretation_mem hl
    simp only [Interpretation.Interpretation.injEq] at hi
    obtain ⟨h1, h2, rfl, -, -, rfl⟩ := hi
    subst f0 tps0
    have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
    have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
    have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
      simp only [interpAt, hl, hty, htps]
    have hft := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).1
    have hht := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).2.1
    have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := by
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [hlen.2] at hxT
      exact hgT.trans hxT.symm
    have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
      rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
    obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
    refine ⟨tyAt (tps.zip θ) T, hw, ?_, B0, hB0, hb0, ?_⟩
    · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [hlen.2] at hxT
      rw [hw]
      refine codeTy_of_typed (hgT.trans hxT.symm) (funTyped_plain hO hft) fun hlo E => ?_
      have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
        rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
      rw [erase_plainTy]
      exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
        ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
    · have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
      obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
        rcases h' : L.υ.find? (·.2 == c0) with _ | q
        · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
        · exact ⟨q, h'⟩
      have hq1 : q = (f, c0) := by
        have hqm := List.mem_of_find?_eq_some hq
        have hqe : q.2 = c0 := by simpa using List.find?_some hq
        exact eq_of_nodup_map hU.1 hqm hm hqe
      subst hq1
      exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl⟩
  have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
      (L.θs.lookup f).getD [] = θ → ∀ fuel vs res,
      unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = .Ok res →
      ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
        fapply noGraph O R.program fuel w vs = .Ok res ∧
        ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
          j = cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ) := by
    intro f c g θ hc hg hθ fuel vs r hr
    rw [unintEvalAt_unfolds] at hr
    by_cases hpos : fuel ≤ 0
    · simp [hpos] at hr
    simp only [hpos, ite_false, InputRead.program] at hr
    split at hr
    · next f0 tps0 ps _ _ b hl =>
      obtain ⟨T, hw, hcd, B, hB, hb, gc, hgc, hgcv⟩ := hUnI f c g θ hc hg hθ hl
      split at hr
      · next bs hbs =>
        exact ⟨_, _, B, hcd, hB, hb, by rw [hw, fapply_interp hpos hbs]; exact hr, gc, hgc, hgcv, rfl⟩
      · cases hr
      · cases hr
    · cases hr
    · cases hr
  -- under partial functions, an uninterpreted call that gets stuck is lowered to an
  -- application of its code that gets stuck
  have hUnGS : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
      (L.θs.lookup f).getD [] = θ →
      ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
        gc [] = .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) ∧
        ∀ fuel vs, unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = .Stuck → ∀ ks k vs',
          (L.sig R).apps g = some (ks, k) →
          Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
          VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
            gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: vs') = .Stuck := by
    intro f c0 g θ hc hg hθ
    have hm := Inox.Lowered.mem_of_lookup hc
    obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
    have hfm := List.mem_of_find?_eq_some hfd
    have hff : f' = L.fn f := by simpa using List.find?_some hfd
    subst hff
    have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
      rcases hθs : L.θs.lookup f with _ | θ'
      · rw [hθs, Option.getD_none] at hθ
        subst hθ
        obtain ⟨rfl, hfn⟩ := htp0 hθs
        rw [hfn] at hfd
        exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
      · rw [hθs, Option.getD_some] at hθ
        subst hθ
        obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
        exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
    have hGc : appGraph cd O R L (codesT O R.program cd) (dataOf r) c0 =
        some fun _ => .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) := by
      have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
      obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
        rcases h' : L.υ.find? (·.2 == c0) with _ | q
        · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
        · exact ⟨q, h'⟩
      have hq1 : q = (f, c0) := by
        have hqm := List.mem_of_find?_eq_some hq
        have hqe : q.2 = c0 := by simpa using List.find?_some hq
        exact eq_of_nodup_map hU.1 hqm hm hqe
      subst hq1
      simp only [appGraph, hT, hq, hθ]
    have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
    have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
    rw [hlen.2] at hxT
    have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := hgT.trans hxT.symm
    have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
      rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
    have hdF : ∃ As B, erase (interpTy R (L.fn f) θ) = .FunctionType As B := by
      rw [hdT, Link.dTy, hgT, Option.getD_some]; exact ⟨_, _, rfl⟩
    have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) : L.θs.lookup f ≠ none := by
      intro hθs
      rw [hθs, Option.getD_none] at hθ
      subst hθ
      obtain ⟨rfl, -⟩ := htp0 hθs
      obtain ⟨ps0, b0, _, _, hmi0⟩ := hit.2.1 (L.fn f) _ hfm
      obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
      exact hw _ hl
    have hoff (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) (on : ByResults.on) :
        L.qfTy (erase (interpTy R (L.fn f) θ)) = false := by
      obtain ⟨θ', hθs⟩ := Option.ne_none_iff_exists'.mp (hne hw)
      rw [hθs, Option.getD_some] at hθ
      subst hθ
      exact PerLink.mono (O := O) (R := R) on _ _ hθs
    refine ⟨_, hGc, rfl, fun fuel vs hst ks k vs' hk hHas hvks => ?_⟩
    rw [unintEvalAt_unfolds] at hst
    by_cases hpos : fuel ≤ 0
    · simp [hpos] at hst
    simp only [hpos, ite_false, InputRead.program] at hst
    cases hl : lookup_interpretation R.interps (L.fn f) θ with
    | Ok i =>
      rw [hl] at hst
      obtain ⟨hmi, ps, _, _, b, rfl⟩ := lookup_interpretation_mem hl
      have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
        simp only [interpAt, hl, hty, htps]
      have hft := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).1
      have hht := (hit.2.2 (L.fn f) tps T hfm θ ps _ _ b hmi hlen.1).2.1
      have hcd : CodeTy O R L g (interpAt R (L.fn f) θ) := by
        rw [hw]
        refine codeTy_of_typed happ (funTyped_plain hO hft) fun hlo E => ?_
        have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
          rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
        rw [erase_plainTy]
        exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
          ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
      have hfa : fapply noGraph O R.program fuel (interpAt R (L.fn f) θ) vs = .Stuck := by
        rw [hw]
        simp only at hst
        split at hst
        · next bs hbs => rw [fapply_interp hpos hbs]; exact hst
        · next hbs => exact fapply_interp_stuck hpos hbs
        · cases hst
      obtain ⟨B, hj, hb⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
      exact hAppS g ks k hk _ hcd _ B hj hb vs vs' hHas hvks fuel hfa
    | Stuck =>
      have hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ)) := by
        simp only [interpAt, hl, interpTy]
      rw [hw]
      exact appGraph_stuckV hO hTW hCC.1 hgT hdT (hoff (by simp [hl])) vs'
    | OutOfFuel =>
      have hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ)) := by
        simp only [interpAt, hl, interpTy]
      rw [hw]
      exact appGraph_stuckV hO hTW hCC.1 hgT hdT (hoff (by simp [hl])) vs'
  have hDc0 : dataCheck (dataOf r) = true := by
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    exact hsrc2.1.1.1.1
  have hUn : Inox.Lowered.UnintsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r))
      O R.program (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
    intro f c g h fuel vs res hr
    simp only [Link.sig] at h
    split at h
    · next c0 g0 hc hg hp =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hfn, hθ⟩ := plainFn_spec hp
      obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, hj⟩ :=
        hUnG f c0 g0 [] hc hg (by rw [hθ]; rfl) fuel vs res
          (by rw [hfn, unintEval_at]; exact hr)
      have hk0 := ukey_plain hp
      obtain ⟨hk1, hk2⟩ := ukey_spec hk0
      refine ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, fun t ht => ?_,
        fun t ht ks k hk hHas v' hv' => ?_⟩
      · rw [hj]
        simp only [Link.sig, hk0, Option.bind_some] at ht
        obtain ⟨i, hl⟩ := interp_plain hit hυ hc hp
        have := utyp_graph (cd := cd) (D := dataOf r) hO hTW hit htys ht hl
        rwa [hk2] at this
      · have hgu : (L.sig R).uguard f [] = L.uguardOf R f := by
          simp only [Link.sig, hk0, Option.bind_some]
        rw [hgu]
        exact restyp_graph hO hTW hCC.1 hit hgtc hψ hυ (dataOk_of_check hDc0) (foData_of_check hDc0)
          hdm hC.ctorInj htys hnq hc hg
          (by simpa only [Link.sig, hk0, Option.any_some] using ht) hk hHas
          (by rw [hk1, hk2, unintEval_at]; exact hr) hv'
    · cases h
  have hUnT : ∀ f θ c g, (L.sig R).unintsT f θ = some (c, g) → ∀ fuel vs res,
      unintEvalAt noGraph O R.program fuel f θ vs = .Ok res →
      ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
        fapply noGraph O R.program fuel w vs = .Ok res ∧
        ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) := by
    intro f θ c g h fuel vs r hr
    simp only [Link.sig] at h
    split at h
    · next n hn =>
      obtain ⟨rfl, hθ⟩ := ukey_spec hn
      split at h
      · next c0 g0 hc hg =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, -⟩ :=
          hUnG n c0 g0 θ hc hg hθ fuel vs r hr
        exact ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6⟩
      · cases h
    · cases h
  -- the typing symbols that the lowering guards the calls at type arguments by hold
  have hUnTy : Inox.Lowered.TypsOkT noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      R.program (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
    intro f θ c g h fuel vs res hr
    obtain ⟨n, hn, rfl, rfl, hc, hg⟩ := unintAt_key (.inr h)
    refine ⟨fun t ht gc j hgc hj => ?_, fun t ht ks k hk hHas v' hv' => ?_⟩
    · simp only [Link.sig, hn, Option.bind_some] at ht
      obtain ⟨i, hl⟩ := unintEvalAt_interp hr
      obtain ⟨gt, h1, h2⟩ := utyp_graph (cd := cd) (D := dataOf r) hO hTW hit htys ht hl
      obtain ⟨_, _, _, _, _, _, _, gc', h5, h6, hj'⟩ := hUnG n c g _ hc hg rfl fuel vs res hr
      rw [h5] at hgc
      cases hgc
      rw [h6] at hj
      cases hj
      exact ⟨gt, h1, hj' ▸ h2⟩
    · have hgu : (L.sig R).uguard (L.fn n) (L.unintTargs n) = L.uguardOf R n := by
        simp only [Link.sig, hn, Option.bind_some]
      rw [hgu]
      exact restyp_graph hO hTW hCC.1 hit hgtc hψ hυ (dataOk_of_check hDc0) (foData_of_check hDc0)
        hdm hC.ctorInj htys hnq hc hg
        (by simpa only [Link.sig, hn, Option.any_some] using ht) hk hHas hr hv'
  -- the functions of the input whose calls the graph answers by the values of the
  -- uninterpreted functions that their bodies call
  have hGF : GfCalls noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
    gfCalls_link hO hTW hCC hit hdm hψ hgtc hC.ctorInj (dataFo_link L R) hgfnd hgiOk
  -- the same of the calls of these functions in the semantics
  have hGFs0 := gfSem_link (cd := cd) hO hTW hCC hit hdm hψ hgtc hC.ctorInj (dataFo_link L R) hgfnd hgiOk
  have hAppSem := app_link_sem (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac hnq
    hC.ctorInj (dataFo_link L R)
  have hGFs : SemCalls (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R) (codesT O R.program cd)
      (CodeTy O R L) (linkCT O cd R L) :=
    ⟨hGFs0, hAppSem, fun f g hfg => by
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hfg
        obtain rfl : q.1 = f := by simpa using List.find?_some hq
        have hm := List.mem_of_find?_eq_some hq
        obtain ⟨gg, ff, -, -, h1, h2, -, h3⟩ := nf_graph_check (cd := cd) (O := O)
          (C := codesT O R.program cd) (D := dataOf r) hnfnd.1 hm (hnfnd.2 _ hm)
        refine ⟨gg, ff, h1, h2, fun vs v hv => ?_⟩
        obtain ⟨b, hb, hbi⟩ := h3 vs
        cases b with
        | false => exact hb
        | true => exact absurd ⟨v, hv⟩ (hbi.mp rfl),
      fun u c g ks k h hk fuel vs vs' v hHas hvks hv => by
      simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hθ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold unintSem at hv
        by_cases hpos : fuel ≤ 0
        · simp [hpos] at hv
        simp only [hpos, ite_false, InputRead.program] at hv
        split at hv
        · next f0 tps0 ps _ _ b hl =>
          obtain ⟨T, hw, hcd, B, hB, hb, gc, hgc, hgcv⟩ :=
            hUnI u _ _ [] hc hg (by rw [(plainFn_spec hθ).2]; rfl)
              (by rw [(plainFn_spec hθ).1]; exact hl)
          split at hv
          · next bs hbs =>
            obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ := hAppSem _ ks k hk _ hcd _ B hB hb vs vs' hHas hvks
              fuel v (by rw [hw, apply_interp hpos hbs]; exact hv)
            exact ⟨hkr, r', rr, _, gc, hgc, hgcv, gg, hgg, hggv⟩
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases h⟩
  -- the typing symbols of refinements are answered by the typing of their types
  have hTI : ∀ t T b0 rs, (L.sig R).tysI t = some T → refChainB T = some (b0, rs) →
      ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
        ∀ v, WitV.WitV0 v b0 → ∃ b, gt [v] = .Ok (.BoolV b) ∧
          (b = true → O.has_type R.program (.Env [] []) v T = true) := by
    intro t T b0 rs h hrs
    obtain ⟨t0, hf⟩ := tysKept_spec h hrs
    refine ⟨_, tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      t t0 (primK b0) T hf, fun v hv => ⟨_, rfl, fun hb => ?_⟩⟩
    have hb := @of_decide_eq_true _ (Classical.propDecidable _) hb
    obtain ⟨v', htr, hat⟩ := hb
    obtain ⟨u, hut, huk⟩ := (typingAt_iff (show (primK b0).noFn = true by cases b0 <;> rfl)).mp
      (hat.1.resolve_right fun ⟨_, _, _, _, ho, _⟩ => absurd ho.1 (by simp [refChainB_isFnTy hrs]))
    have hu := witV0_of_has hO (refChainB_kept hrs) (refChain_types hO hTW T b0 rs hrs hut).1
    obtain rfl : v' = u := vk_primLike_eq (primK_primLike b0) huk
    obtain rfl := trV_inj_kept hu hv htr
    exact hut
  -- the closed lambdas that the link names by constants
  have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1 p (hLlm ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 _ _)) p).trans h'
  -- the lambdas that are those of their constants up to the names of the variables they bind
  have hlrc : ∀ p ∈ L.lr, lrCheck R L p = true := by
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    rcases hLL with rfl | rfl
    · exact fun p hp =>
        (congrFun ((lrCheck_inBs R _ _).trans (lrCheck_refs R L0 [] L0.rf)) p).trans (h.2.2.2 p hp)
    · exact fun p hp =>
        (congrFun ((lrCheck_inBs R _ _).trans (lrCheck_refs R L0 _ _)) p).trans (h.2.2.2 p hp)
  have hLams : ∀ c ps0 b0 k, (L.sig R).lams c = some (ps0, b0, k) →
      letsIn ps0 ((L.sig R).lamDefs c) = true ∧ ∀ vs ws,
      List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
        ((L.sig R).lamArgs c) ws →
      ∃ (h0 : Id) (Ts : List Ty) (U : Ty) (vs2 : List Binding),
        (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
        L.appTy R h0 = some (.FunctionType Ts U) ∧
        LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
          (letsE ((L.sig R).lamDefs c) (.Lambda ps0 b0)) (.FunctionType Ts U) ∧
        LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps0 (letsE ((L.sig R).lamDefs c) b0)) (.FunctionType Ts U) ∧
        (∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs p.1 = .Ok a) ∧
        EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs vs2 ∧
        ∀ f, FunPlain O R (.FunctionType Ts U) f ∧
            (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) f f) →
          cd (.FunctionType Ts U) f = cd (.FunctionType Ts U)
            (letsFn O R.program ((L.sig R).lamDefs c) ps0 b0 vs2) →
          Has (L.sig R).kinds (CodeTy O R L) k f ∧
          ∃ v', (VK (L.sig R).cmap (codesT O R.program cd) k f v' (linkCT O cd R L) ∧
            ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc ws = .Ok v') ∧
            ∀ h, (k = .code h ∨ ∃ n, k = .fn h n) → codeVal k v' (cd (L.dTy R h) f) := by
    intro c ps0 b0 k hl
    -- a lambda of the link, whose closures `W` makes of their codes
    obtain ⟨h0, W, hlk0, hmem, hok, hgr, hHas, hVK, hW⟩ : ∃ (h0 : Id) (W : Int → Value),
        (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
        (c, ps0, b0, h0) ∈ L.lm ++ (L.lc ++ L.lf) ∧ LamTOk R L c ps0 b0 h0 ∧
        appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some (fun ws =>
          .Ok (W (cd (L.dTy R h0) (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0
            (zipB (((L.la.lookup c).getD []).map Prod.fst)
              (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) ∧
        (∀ v, CodeTy O R L h0 v → Has (L.sig R).kinds (CodeTy O R L) k v) ∧
        (∀ ps b e j B, codesAt (linkCT O cd R L) h0 (codesT O R.program cd) j = some B → B (.ClosureV ps b e) →
          VK (L.sig R).cmap (codesT O R.program cd) k (.ClosureV ps b e) (W j) (linkCT O cd R L)) ∧
        ∀ h, (k = .code h ∨ ∃ n, k = .fn h n) → h = h0 ∧ ∀ j, codeVal k (W j) j := by
      simp only [Link.sig] at hl
      cases hlk : L.lm.lookup c with
      | some q =>
        obtain ⟨ps, b, h⟩ := q
        rw [hlk] at hl
        obtain ⟨rfl, rfl, rfl⟩ : ps = ps0 ∧ b = b0 ∧ LK.fn h ps.length = k := by
          simpa using hl
        have hmem := Inox.Lowered.mem_of_lookup hlk
        obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ := lamFree_spec (hlmc _ hmem)
        obtain ⟨hld, hok⟩ := lamTOk_of_lm hwit hnd (hlc _ hmem)
        refine ⟨h, mkClo h (Inox.Lowered.fnParams ps.length), rfl, List.mem_append_left _ hmem, hok, ?_,
          fun _ h => .fn h, fun ps b e j B hj hb =>
          ⟨j, _, .mk hj hb, rfl, Inox.Lowered.fnParams_nodup _,
            Inox.Lowered.fnParams_length _⟩, fun _ hk => by
              rcases hk with he | ⟨_, he⟩ <;> cases he
              exact ⟨rfl, fun _ => ⟨_, rfl⟩⟩⟩
        rw [lam_graph hlk hTn hυc hmc hcsc', hld]
        simp only [Option.getD_none, letsFn_nil hO]
        rfl
      | none =>
        rw [hlk] at hl
        obtain ⟨⟨ps, b, h⟩, hl', he⟩ : ∃ q, (L.lc.lookup c <|> L.lf.lookup c) = some q ∧
            (q.1, q.2.1, LK.code q.2.2) = (ps0, b0, k) := Option.map_eq_some_iff.mp hl
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        cases hlk2 : L.lc.lookup c with
        | some q =>
          obtain rfl : q = (ps, b, h) := by simpa [hlk2] using hl'
          have hmem := Inox.Lowered.mem_of_lookup hlk2
          obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, -⟩ :=
            lcCheck_spec (hlcc _ hmem)
          exact ⟨h, _, rfl, List.mem_append_right _ (List.mem_append_left _ hmem),
            lamTOk_of_lc (hlcc _ hmem), lf_graph hl' hTn hυc hmc hcsc' hlmn hfpc,
            fun _ h => .code h, fun _ _ _ _ _ hj hb => Inox.Lowered.vk_code_of hj hb, fun _ hk => by
              rcases hk with he | ⟨_, he⟩ <;> cases he
              exact ⟨rfl, fun _ => rfl⟩⟩
        | none =>
          have hlf : L.lf.lookup c = some (ps, b, h) := by simpa [hlk2] using hl'
          have hmem := Inox.Lowered.mem_of_lookup hlf
          obtain ⟨-, hTn, hυc, hmc, hcsc', -, -, hlmn, -, hfpc, -⟩ :=
            lfCheck_spec (hlfc _ hmem)
          exact ⟨h, _, hlf, List.mem_append_right _ (List.mem_append_right _ hmem),
            lamTOk_of_lf (hlfc _ hmem), lf_graph hl' hTn hυc hmc hcsc' hlmn hfpc,
            fun _ h => .code h, fun _ _ _ _ _ hj hb => Inox.Lowered.vk_code_of hj hb, fun _ hk => by
              rcases hk with he | ⟨_, he⟩ <;> cases he
              exact ⟨rfl, fun _ => rfl⟩⟩
    obtain ⟨hwit, hnd, hds, Ts, U, hT, hwf, hwf'⟩ := hok
    refine ⟨hds, fun vs ws hws => ?_⟩
    replace hws : List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
      LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
        ((L.la.lookup c).getD []) ws := hws
    generalize has : (L.la.lookup c).getD [] = as at hws hwit hnd hgr hwf hwf' ⊢
    -- the values decoded from the codes of the captured values are of the classes of these
    have hdec := lamArgs_dec (O := O) (cd := cd) hO hnq hCC.1 hC.ctorInj
      (cloSorts_spec hψ (cloSorts_ok L R)) hwit hws
    have hrel : EnvSame O R.program (L.laCtx R c as) vs
        (zipB (as.map Prod.fst) (decArgs (L.decs O cd R c as) ws)) := by
      intro x T hx
      obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
      obtain ⟨d, ⟨u, hu, hc⟩, hd⟩ := lookup_zipB hdec hnd p hp
      refine .inl ⟨u, d, hu, hd, ?_⟩
      rcases hc with ⟨-, T0, hT0, htc, hcs⟩ | ⟨g, hs, hcd, j, hcu, hcv⟩
      · obtain rfl : T = T0 := by rw [← hTp, hT0]; rfl
        exact hcs
      · rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts', U', hg', hA, hlt⟩
        · rw [hs] at hn'; cases hn'
        · have hgg : g = g' := Option.some.inj (hs.symm.trans hg')
          subst hgg
          obtain ⟨T0, hAT, hfu, -, hsu⟩ := hcd
          rw [hA] at hAT
          cases hAT
          obtain rfl : T = .FunctionType Ts' U' := by rw [← hTp, hlt]; rfl
          -- the two function values that the code stands for are of one class
          have hcl := hcu.csame hCC.1 hcv
          simp only [Link.dTy, hA, Option.getD_some] at hcl
          exact hcl
    refine ⟨h0, Ts, U, _, hlk0, hT, hwf, hwf', fun p hp => ?_, hrel, fun f hf hcf => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, u, h, _⟩ := forall₂_mem hws q hq
      exact ⟨u, h⟩
    · have hdT : L.dTy R h0 = .FunctionType Ts U := by simp only [Link.dTy, hT, Option.getD_some]
      have hcd := codeTy_lam hO hTW hT hf hmem
      obtain ⟨ps1, b1, e1, rfl⟩ := codeTy_clo hcd
      obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := h0)
        (T := L.dTy R h0) rfl (.ClosureV ps1 b1 e1)
      rw [hdT, hcf] at hB0
      refine ⟨hHas _ hcd, _, ⟨hVK _ _ _ _ _ hB0 hb0, _, hgr, by rw [hdT]; rfl⟩, fun h hk => ?_⟩
      obtain ⟨rfl, hq⟩ := hW h hk
      rw [hdT, hcf]
      exact hq _
  have hLift : LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
    intro c ps0 b0 k hl
    obtain ⟨hds, h⟩ := hLams c ps0 b0 k hl
    refine ⟨hds, fun vs ws hws => ?_⟩
    obtain ⟨_, Ts, U, vs2, -, -, hwf, hwf', hb, hrel, h⟩ := h vs ws hws
    obtain ⟨hf, hc⟩ := lamWf_letsFn hO hTW (PerLink.res (L := L0)) hwf hwf' hb hrel
    obtain ⟨h1, v', h2, -⟩ := h _ hf hc
    exact ⟨h1, v', h2⟩
  -- the closures of lambdas, those that apply them with their codes
  have hLamG : ∀ Θ c e k env, (((L.sig R).at Θ).NamesLam c e k ∨ env_types env = [] ∧
        ∃ ps0 b0, (L.sig R).lams c = some (ps0, b0, k) ∧
          e = letsE ((L.sig R).lamDefs c) (.Lambda ps0 b0)) → TyOk O Θ env →
      ∀ ws, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
        ((L.sig R).lamArgs c) ws →
      ∀ fuel v, feval noGraph O R.program fuel env e = .Ok v →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', (VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
            gc ws = .Ok v') ∧
          ∀ h, (k = .code h ∨ ∃ n, k = .fn h n) → codeVal k v' (cd (L.dTy R h) v) := by
    intro Θ c e k ⟨tys, vs⟩ hN hTy ws hws fuel v hv
    obtain ⟨ps0, b0, hl, ps1, b1, hren, hq⟩ : ∃ ps0 b0, (L.sig R).lams c = some (ps0, b0, k) ∧ ∃ ps1 b1,
        ((ps1, b1) = (ps0, b0) ∨ (ps1, b1) ∈ (L.sig R).lamRens c) ∧
        ((tys = [] ∨ NoTyParams e) ∧ e = letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1) ∨
          (L.sig R).lamInst e = true ∧ (∀ a u, Θ.lookup a = some u → erase u = u) ∧
          Inox.TypeSubst.esubst (Inox.TypeSubst.outS (Inox.TypeSubst.domS Θ)) e = e ∧
          Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e =
            letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1)) := by
      rcases hN with ⟨ps0, b0, hl, ⟨ps1, b1⟩, hren, hq⟩ | ⟨ht, ps0, b0, hl, he⟩
      · exact ⟨ps0, b0, hl, ps1, b1, hren, hq.imp_left fun h => ⟨.inr h.1, h.2⟩⟩
      · exact ⟨ps0, b0, hl, ps0, b0, .inl rfl, .inl ⟨.inl ht, he⟩⟩
    clear hN
    obtain ⟨h0, Ts, U, vs2, hlk0, hT, hwf, hwf', hb, hrel, h⟩ := (hLams c ps0 b0 k hl).2 vs ws hws
    have hvE := Inox.Truth.feval_sound_guarded hO hTW hv
    clear hv
    -- the lambda of the constant, or one of its renamed ones, where no type is bound
    suffices H : LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
          (letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1)) (.FunctionType Ts U) ∧
        ∀ tys, (tys = [] ∨ NoTyParams (letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1))) →
          ∀ n v, eval O R.program true n (.Env tys vs)
            (letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1)) = .Ok v →
          linkCd O R.program (.FunctionType Ts U) v = linkCd O R.program (.FunctionType Ts U)
            (letsFn O R.program ((L.sig R).lamDefs c) ps0 b0 vs2) by
      obtain ⟨hwfE, H⟩ := H
      rcases hq with ⟨hn, rfl⟩ | ⟨-, he, hX, hq⟩
      · exact h _ (lamWf_val hO hTW (PerLink.res (L := L0)) hwfE hb hrel hn hvE).1 (H _ hn _ _ hvE)
      · have hq : Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e =
            letsE ((L.sig R).lamDefs c) (.Lambda ps1 b1) := hq
        obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val_inst hO hTW (PerLink.res (L := L0)) he hX (hq ▸ hwfE) hb
          (envSame_self hrel) hTy hvE
        exact h _ hf (hc.trans (H _ (.inl rfl) _ _ (hq ▸ hv')))
    clear hvE hq hTy v
    rcases hren with hren | hren
    · cases hren
      refine ⟨hwf, fun tys hty n v hvE => ?_⟩
      obtain ⟨-, m, v', hv', hc⟩ := lamWf_val hO hTW (PerLink.res (L := L0)) hwf hb hrel hty hvE
      rw [letsFn_eq hO hv']; exact hc
    -- the closure is that of the lambda of the constant over the same captured values, up to the
    -- names of the variables that they bind
    obtain ⟨q, hqf, he⟩ := List.mem_map.mp hren
    obtain ⟨hq, hqc⟩ := List.mem_filter.mp hqf
    clear hqf
    obtain ⟨c', q⟩ := q
    obtain rfl : c' = c := by simpa using hqc
    obtain rfl : q = (ps1, b1) := he
    obtain ⟨hld, Ts1, U1, hT1, ha, hwf1⟩ := lrCheck_spec (hlrc _ hq) hlk0
    obtain ⟨rfl, rfl⟩ : Ts1 = Ts ∧ U1 = U := by
      have := hT1.symm.trans hT
      simpa using this
    have hds : (L.sig R).lamDefs c' = [] := by simp only [Link.sig, hld, Option.getD_none]
    rw [hds] at hwf ⊢
    simp only [letsE, List.foldr_nil] at hwf ⊢
    refine ⟨hwf1, fun tys hty n v hev => ?_⟩
    obtain rfl : Value.ClosureV ps1 b1 (capture (.Env tys vs) (.Lambda ps1 b1)) = v := by
      simpa only [eval, Result.Ok.injEq] using hev
    have clo : ∀ ps b, eval O R.program true 0 (.Env [] vs) (.Lambda ps b) =
        .Ok (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) := fun ps b => by
      simp only [eval]
    have hf := (lamWf_val hO hTW (PerLink.res (L := L0)) hwf1 hb hrel hty hev).1
    have hf1 := (lamWf_val hO hTW (PerLink.res (L := L0)) hwf1 hb hrel (.inl rfl) (clo ps1 b1)).1
    obtain ⟨hf0, m, v', hv', hc⟩ := lamWf_val hO hTW (PerLink.res (L := L0)) hwf hb hrel (.inl rfl)
      (clo ps0 b0)
    rw [letsFn_eq hO (ds := []) hv']
    refine Eq.trans (chainCodeT_eq (.trans
      (.step ⟨CVal.selfT ⟨hf.1.2, hf.2⟩, CVal.selfT ⟨hf1.1.2, hf1.2⟩, .inr (by
        rcases hty with rfl | hty
        · exact Inox.Equivalent.eqv_refl _
        · exact ev_lam_tys hty tys [] _)⟩)
      (lamAlike_csame hO hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) ha (envSame_vals hb hrel)
        (CVal.selfT ⟨hf1.1.2, hf1.2⟩) (CVal.selfT ⟨hf0.1.2, hf0.2⟩)))) hc
  have hLam' := fun Θ c e k (hN : ((L.sig R).at Θ).NamesLam c e k) env => hLamG Θ c e k env (.inl hN)
  have hLam : LamOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
    intro Θ c e k hl env hTy ws hws fuel v hv
    obtain ⟨h1, v', h2, -⟩ := hLam' Θ c e k hl env hTy ws hws fuel v hv
    exact ⟨h1, v', h2⟩
  have hLamC : ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := ⟨hLam, valKinds_graph hO hTW htys, apptyp_graph hO hTW hgtc hψ htys,
      typs_graph htysA,
      results_link (cd := cd) hO hTW hCC hdm hψ hψr hgtc hwac hnq hC.ctorInj (dataFo_link L R)⟩
  -- the bodies of the predicates of the input after their steps keep their truth
  have hSb : ∀ ps ks b vs bs, Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
      bind_all ps vs = .Ok bs → ∀ tys,
      TruthTo noGraph O R.program (.Env tys bs) b (L.predSb R ps ks b) :=
    fun ps ks b vs bs h hb tys => predSimp_to hO hRsp hTW.toAnswered (fun h => by rw [h]; rfl)
      (K := (L.sig R).tab) hC.kindsIn hLamC.pred R.simps b h hb tys
  have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
    intro n f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact varFacts_hold hO hTW hvsO hbs n f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
      obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
      split at hpf
      · cases hpf
      · next hft =>
        cases hpf
        obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
        refine ⟨v, hv1, ?_⟩
        cases hsk : smKind L.τ (L.ds R) T with
        | some _ => exact typed_of_sm (τ := L.τ) (ds := L.ds R) hv2 (by simp [hsk])
        | none =>
          cases hfk : L.fk R T with
          | some _ => exact typed_of_fk (B := True) (hv2.imp_right fun h => ⟨h, trivial⟩) hfk
          | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk hfk)
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
      obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
      split at hpf
      · next hpT =>
        cases hpf
        obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
        exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun hv2 (by simp [hpT]))⟩
      · cases hpf
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
      obtain ⟨T, hT, -⟩ := R.selfs_spec hx
      obtain ⟨v, hv, h⟩ := hVO x T hT
      exact ⟨v, hv, hself.1 _ x hx T v hT h⟩
  -- the constraints of the input after their steps hold too, which the query may assume
  have hFin : ∀ e ∈ R.final, ∃ m,
      ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
    intro e he
    obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
    obtain ⟨n1, hn1⟩ := hsol e0 he0
    obtain ⟨n2, hn2⟩ := finalOf_refines hO hEC hRsp R hTW InterpsOk.noOpaque InterpsOk.consts (stepGt_sub hO hTW) e0 _ _ _ (hfacts' n1) (ctx_hold hO hTW hvsO hbs) hn1
    rw [← hfe]
    exact inlineCalls_truth hO hRsp hTW _ hn2
  have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ := by
    have ht := htyped
    simp only [typedCheck, typedCheckW, Bool.and_eq_true, List.all_eq_true] at ht
    obtain ⟨⟨⟨hrc, -⟩, -⟩, -⟩ := ht
    rw [hLc, hLrefs, hLμ] at hrc
    exact refCtors_of (K := (L.sig R).cmap) hrc
  -- the variables of the query that witness parameters of sorts have witnesses
  have hAW0adt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW0 := by
    intro y hy
    simp only [adtWitOk, List.any_eq_true] at hy
    obtain ⟨q, hq, e, he, hqy⟩ := hy
    obtain ⟨N, hN⟩ := hFin _ hq
    obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
    obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
    simp only [List.any_eq_true, beq_iff_eq] at hqy
    obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
    obtain ⟨v, hv, -⟩ := witness_of_keys hO hTW (L.wits R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
    refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
    · exact mem_exs hq (conjNegs_topEx he)
    · simp only [witsC, wits, ← List.append_assoc]
      exact List.mem_append_left _ hv
  have hAW0sub : List.Sublist (AW0.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
    flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ω _ e
  have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) := Link.allWits_sub
  have hnd' := of_decide_eq_true hnd
  have hAW0 : ∀ p ∈ AW0, p ∈ AW := fun _ => Link.mem_allWits hAW0sub hnd'
  have hAWadt : ∀ y, witOk R L y = true → ∃ v, (y, v) ∈ AW := fun _ =>
    Link.allWits_ok hO hAW0sub hnd' hAW0adt
  have hwkN : ((L.wkeys R).map Prod.fst).Nodup := hnd'
  have hgkF : ∀ k ∈ L.gkeys R, k.2 = .IntegerType := by
    rintro ⟨y, T⟩ hk
    have := (hgk _ hk).1
    revert this; cases T <;> simp
  have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
  have hAWty := Link.allWits_ty (A := AW0) hO hTW <| by
    intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl
      (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) he h1 h2) p hp
    exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw.toFalse⟩
  have hAW0has : ∀ p ∈ AW0, ∃ e ∈ Link.exs R, ∃ U, (p.1, U) ∈ witKeysC R.funs (L.wits R) L.ω e ∧
      ((∃ ps b, e = .Forall ps b) → ∃ vars, O.has_type R.program (.Env [] vars) p.2 U = true) := by
    intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl
      (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) he h1 h2) p hp
    exact ⟨e, he, T, hT, fun ⟨_, _, h⟩ => awit_has_nil hO hTW (by subst h; intro _ _ _ h; cases h) hw⟩
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  -- the witnesses that the query leaves out
  have hgnd' := of_decide_eq_true hgnd
  rw [List.map_append] at hgnd'
  have hAWgsub : List.Sublist (AWg.map Prod.fst) ((L.gkeys R).map Prod.fst) :=
    flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ωg _ e
  have hAWgnd : (AWg.map Prod.fst).Nodup := hAWgsub.nodup (List.nodup_append.mp hgnd').2.1
  have hAWgty : ∀ p ∈ AWg, ∃ T, (p.1, T) ∈ L.gkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T := by
    intro p hp
    obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ωg _ e rfl
      (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inr rfl) he h1 h2) p hp
    exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw.toFalse⟩
  have hAWgnone : ∀ y, (L.gkeys R).lookup y = none → AWg.lookup y = none := by
    intro y hy
    cases hA : AWg.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.gkeys R).map Prod.fst :=
        hAWgsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  have hwg : ∀ y T, (L.wkeys R).lookup y = some T → (L.gkeys R).lookup y = none := by
    intro y T hy
    cases hG : (L.gkeys R).lookup y with
    | none => rfl
    | some U =>
      exact absurd rfl ((List.nodup_append.mp hgnd').2.2 _
        (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hy, rfl⟩) _
        (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hG, rfl⟩))
  have hgwN : ∀ k ∈ L.gkeys R, (L.wkeys R).lookup k.1 = none := by
    intro k hk
    cases hw : (L.wkeys R).lookup k.1 with
    | none => rfl
    | some U =>
      obtain ⟨b, hb, -⟩ := lookup_of_mem hk
      have := hwg _ _ hw
      rw [hb] at this; cases this
  have hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
      awVal cd R L (AW ++ AWg) y = awVal cd R L AW y := by
    intro y T hy
    simp only [awVal, List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none]
  have hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) →
      L.fnT.lookup h = some ps.length := by
    intro y ps b h hl
    have h' := hlc _ (Inox.Lowered.mem_of_lookup hl)
    simp only [lamCheck, Bool.and_eq_true, beq_iff_eq] at h'
    exact h'.1.2
  have hvs' := noInput_hasV (AW := AW) hO hTW hsrc hlinkL hinst hLap hLμ hLτ hLτs hLed hLfg hLna hlen hg hpd hRCw hnd' hAWty
    hAWadt
  -- the values of the variables of the query are of their types in the program of Logos
  have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
        HasNA O R.program T v ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v) := by
    intro x T y hx hy
    obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
    exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
  -- the refinements of results of calls that the lowering assumes hold, and the functions
  -- whose bodies assume none are lowered without them
  have hRef : Inox.Lowered.RefsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
    have hDc : dataCheck (dataOf r) = true := by
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      exact hsrc2.1.1.1.1
    have hDo := dataOk_of_check hDc
    refine ⟨fun f θ xs y pred hr c g ks k hu hg => ?_, hUnTy⟩
    obtain ⟨m, hm, hfm, hθm⟩ := uref_ur hr
    obtain ⟨n, hn, rfl, rfl, hc, hgψ⟩ := unintAt_key hu
    rcases hLur with h0 | h0
    · rw [h0] at hm; cases hm
    have hm2 := hm
    rw [h0] at hm2
    have hgu : (L.sig R).uguard (L.fn n) (L.unintTargs n) = L.uguardOf R n := by
      simp only [Link.sig, hn, Option.bind_some]
    rw [hgu]
    refine ⟨fun ts hts => uguard_total hts fun t _ g k T hf =>
      ⟨_, _, _, tysGraph_appGraph htys t g k T hf⟩, fun fuel vs v hHas hv => ?_⟩
    obtain ⟨bs, hbs, hp, hof, hgd⟩ := ref_holds (cd := cd) hO hRsp hTW hCC.1 hgtc
      (cloSorts_spec hψ (cloSorts_ok L R)) hit hυ
      hψ hDo (foData_of_check hDc) hdm hC.ctorInj h0
      (fun _ _ _ t _ g k T hf => tysGraph_appGraph htys t g k T hf)
      m xs y pred hm2 n c g ks k hfm.symm hθm.symm hc hgψ hg fuel vs v hHas hv
    refine ⟨bs, hbs, hp, fun t ht => ?_, hgd⟩
    obtain ⟨ps, B, hfd, -⟩ := refsOf_spec hm2
    have hfd' : L.unintTyOf R n = some (.PiType ps (.RefinementType y B pred)) := by
      rw [← hfd, Link.unintTyOf, Link.unintTyOf, hfm, hθm]
    simp only [Link.sig, hn, Option.bind_some] at ht
    rcases rtypSym_some ht with ht | ⟨hng, ht⟩
    · exact rtyp_graph hO hTW htys hfd' hgψ hg ht (hof _ _ hfd')
    · obtain ⟨_, _, _, hft⟩ := restypOf_sym ht
      refine ⟨_, tysGraph_appGraph htys _ _ _ _ hft, fun v' hv' => ?_⟩
      obtain ⟨gt, hgt, hgv⟩ := (restyp_graph hO hTW hCC.1 hit hgtc hψ hυ hDo (foData_of_check hDc)
        hdm hC.ctorInj htys hnq hc hgψ ht hg hHas hv hv').1 hng
      rw [tysGraph_appGraph htys _ _ _ _ hft, Option.some.injEq] at hgt
      exact hgt ▸ hgv
  -- under partial functions, the graph gets stuck where the applications and the calls of
  -- uninterpreted functions of the input do
  have hPS : Inox.Lowered.PartialOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
    intro _ _
    refine ⟨hAppS, fun f c g h => ?_, fun f θ c g h => ?_, ?_⟩
    · simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hp =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hfn, hθ⟩ := plainFn_spec hp
        obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS f c0 g0 [] hc hg (by rw [hθ]; rfl)
        rw [hfn] at hgcv hS
        have hk0 := ukey_plain hp
        refine ⟨gc, _, hgc, hgcv, fun t ht => ?_,
          fun fuel vs hst => hS fuel vs (by rw [unintEval_at]; exact hst)⟩
        simp only [Link.sig, hk0, Option.bind_some] at ht
        obtain ⟨i, hl⟩ := interp_plain hit hυ hc hp
        have := utyp_graph (cd := cd) (D := dataOf r) hO hTW hit htys ht hl
        rwa [(ukey_spec hk0).1, (ukey_spec hk0).2] at this
      · cases h
    · simp only [Link.sig] at h
      split at h
      · next n hn =>
        obtain ⟨rfl, hθ⟩ := ukey_spec hn
        split at h
        · next c0 g0 hc hg =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS n c0 g0 θ hc hg hθ
          refine ⟨gc, _, hgc, hgcv, fun t ht => ?_, hS⟩
          simp only [Link.sig, hn, Option.bind_some] at ht
          exact utyp_bool htys ht _
        · cases h
      · cases h
    · exact gfStuck_link hO hTW hCC hψ hgtc hC.ctorInj hgfnd hgiOk
  have hMerge : Inox.Lowered.MapsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) (L.sig R) := by
    refine ⟨fun g kk h => ?_, fun g h => ?_, fun g o h => ?_⟩
    rotate_right
    · -- a free function that an operation on floating-point numbers is lowered to calls of
      simp only [Link.sig] at h
      cases hq : L.fps.find? (·.1 == g) with
      | none => simp [hq] at h
      | some q =>
        simp [hq] at h
        subst h
        have he0 : q.1 = g := by simpa using List.find?_some hq
        obtain ⟨-, hT, hυc, hmc, hcs0, hlm, -, -⟩ := fpCheck_spec (g := q.1) (o := q.2)
          (hfpc _ (List.mem_of_find?_eq_some hq))
        rw [he0] at hT hυc hmc hcs0 hlm
        exact Inox.Lowered.fpOk_graph (fp_graph hq hT hυc hmc hcs0 hlm)
    swap
    · -- a free function that constant maps are lowered to calls of
      exact constOk_link hcsc h
    simp only [Link.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨m, hm, hg, hkm⟩ := h
    subst hg
    obtain ⟨⟨e, he, hen⟩, ⟨p1, p2, p3, b, hfun, hbo, -, hcs, -⟩, -, -,
      hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
    have hmk := Inox.MergeFn.mergeKeyP_of_match hkm hcs
    have hne := hC.noEq
    rw [hLp0] at hne ⊢
    exact Inox.MergeFn.merge_ok hO hTW hne hfun hbo (hen ▸ hGe e he)
      (merge_graphH hm hTh fun q hq => (hυm q hq).1)
      (merge_graphC hm hTc (fun q hq => (hυm q hq).2) hmc) rfl
      (fun t ht n tys hn => by
        replace ht : R.exact = false ∧ L.mergeTyped R m.c t = true := by simpa [hnq] using ht
        obtain ⟨k, T, hf, htrue⟩ := typing_mergeCode (cd := cd) (D := dataOf r)
          (K := (L.sig R).cmap) (m := L.mngC O cd R t) hO hTW (InterpsOk.noOpaque ht.1) ht.2
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), tysGraph_appGraph htys _ _ _ _ hf]
        exact htrue)
      (fun env w hw => by
        unfold linkProgram programWithR at hw
        exact Inox.MergeFn.keyV_of_has_type_mergeKey hO hmk
          (fun t x h => lookup_sort_noEq h) env w hw)
      (fun env w => by
        unfold linkProgram programWithR
        exact Inox.MergeFn.wf_mergeKey hO hmk (fun t x h => lookup_sort_noEq h) env w)
  -- the lemmas of the input, whose bodies are lowered to those of the query
  have hSrc : Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
    have hValL : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E'
          (linkCT O cd R L) →
        Inox.Lowered.lowersCheck (L.sig R).lemSig 1000 Γ e e' k = true →
        feval noGraph O R.program fuel env e = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
            ∃ B' : Int, ∀ m, B' ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                m E' e' = .Ok v' := by
      intro E' B Γ env e e' k fuel v hEo hlc hev
      obtain ⟨hh, v', rv, B', hm⟩ := Inox.Lowered.lowers_eval0_lemSig hO hTW hC hApp hUn hUnT
        hGF hLamC hInl hUnTy hMerge hPS hSrcL fuel.toNat
        ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc) _ env _ hEo fuel
        (Int.self_le_toNat fuel) _ hev
      exact ⟨hh, v', rv, max fuel B', hm⟩
    refine { hSrcL with uconst := hUc, ans := fun _ _ _ _ _ _ _ h => (by cases h), lem := ?_ }
    intro f g ks hfl vs vs' hHas hvrs tps tps' tenv tenv' n rr h m hm
    have hmem : (f, g, ks) ∈ L.lemPairs R := by
      simp only [Link.sig] at hfl
      split at hfl
      swap
      · cases hfl
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hfl
      obtain ⟨g0, hg0, ⟨ks0, U0⟩, hks, he⟩ := hfl
      cases he
      exact List.mem_filterMap.mpr ⟨(f, g), Inox.Lowered.mem_of_lookup hg0, by simp [hks]⟩
    have hlc := hLlem
    unfold lemsCheck at hlc
    rw [← hFb0] at hlc
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.isEmpty_iff] at hlc
    rcases hlc with hlc | ⟨⟨hlp, -⟩, hpp⟩
    · simp [Link.lemPairs, hlc] at hmem
    have hok := qLow_okU (S := (L.sig R).lemSig) (prs := L.predPairs R)
      (U := unfoldQ (L.sig R).lemSig L.lamCode R.funs (L.pqUfs R)) (Ps := R.funs)
      (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
      (Itop := fun _ _ => True) (leaf := pqLeaf (L.sig R).lemSig) (Gq := fun _ _ => false) hO
      (fun p hp => (hpp p hp).1) hSb (fun _ _ => rfl)
      (fun p hp => by
        obtain ⟨e, he, hen⟩ := (hpp p hp).2
        rw [← beq_iff_eq.mp hen]
        exact hGe e he)
      (fun γ env env' hI b e e' hl f hf => by
        obtain ⟨B, hEo⟩ := hI.2
        have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
        have hSat : ∀ S : Inox.Lowered.LSig, S.at S.tenv = S := fun S => by cases S; rfl
        rw [← hSat (L.sig R).lemSig] at hLw
        exact Inox.Lowered.lowers_truth_lemSig hO hTW hC hApp hUn hUnT hGF hLamC hInl hUnTy hMerge
          hPS hSrcL (Θ := []) hLw hEo (tyOk_nil _ _) hf)
      (fun _ _ _ _ _ h => by simp at h) hValL
      (unfoldQ_ok (fun _ _ => rfl) hValL)
    exact lemmaPairs_sound hO hok (fun p hp => (hlp p hp).1) (fun _ _ => rfl)
      (fun p hp => by
        obtain ⟨e, he, hen⟩ := (hlp p hp).2
        rw [← beq_iff_eq.mp hen]
        exact hGe e he) hmem hHas hvrs tps tps' tenv tenv' h hm
  have hBase : (L.sig R).urefs ≠ [] →
      BaseSound noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
        (codesT O R.program cd) (CodeTy O R L)
        (L.sig R) (linkCT O cd R L) := fun _ =>
    base_sound hO hTW hFb hC (fun f o g ks k h _ => hGf f o g ks k (rfuns_funs h).1) (hSrc.base fun f o x h => (rfuns_funs h).1) hApp hUn hUnT hGF hLamC hInl hUnTy hPS
  -- the functions that the invariants of the sorts of the input are lowered to hold of the
  -- lowerings of their values
  have hIL : InvLow (allCd O R.program cd) O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0) := by
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
    have hFo := foData_of_check hD'
    have hDo := dataOk_of_check hD'
    have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
      fun e he => by
        obtain ⟨he, hp⟩ := List.mem_filter.mp he
        simp only [Bool.not_eq_true'] at hp
        exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
          (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he))
    have hI0 : invLowFn R r L0 = invLowFn R r L := by
      rcases hLL with rfl | rfl <;> rfl
    have := invLow_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) (cd := allCd O R.program cd) hO hTW hBI hIH hF hC
      hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS') hEq
      (fun {T B E v u w'} hv hB hu hw => by
        cases repV_det hu (repV_own v)
        exact lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm (hLrefs ▸ hRCw)
          (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) _ v
          (Nat.lt_succ_self _) _ T B E (Nat.lt_succ_self _) hv hB w' hw)
      (fun _ _ _ _ hd ht hvr => vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
            (fun _ _ h => codeTy_clo h) (dsorts_notRich (tps := []) hd)
        hvr (dsorts_has (tps := []) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd rfl ht)
        (.noClo (dsorts_noCloT (tps := []) hO hTW hd rfl ht)))
      (fun _ _ _ hd ht => dsorts_has (tps := []) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd rfl ht)
    rw [hI0, ← hLrefs]
    exact invLow_of_own (K := (L.sig R).cmap) this
  -- as do those of the lowerings of the values of the sorts lowered along the types of their fields
  have hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0) := by
    intro hkd
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
    have hFo := foData_of_check hD'
    have hDo := dataOk_of_check hD'
    have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
      fun e he => by
        obtain ⟨he, hp⟩ := List.mem_filter.mp he
        simp only [Bool.not_eq_true'] at hp
        exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
          (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he))
    have hI0 : invLowFnA R r L0 = invLowFnA R r L := by
      rcases hLL with rfl | rfl <;> rfl
    rw [hI0, ← hLrefs]
    intro s g hg hd T E w hw hres hof _ E1 y
    obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
    exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
      hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS') hEq
      s g hg _ w _ hw2 (kdom_has_colls hkd hd (fun _ _ _ _ _ _ => trivial) hof
        (hasColls_of_has_type hO hTW.toAnswered hw)) (kdom_vk hC.ctorInj codesT_plain hkd hd (rep_self hof))
      (fun B hB => tyEq_eq _ _ _ hB ▸ kdom_hasV hFo hrm hkd hd (rep_self hof)) E1 y
  have hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R)
      (invLowFnA R r L0) L.kdom := by
    have ht := htyped
    simp only [typedCheck, typedCheckW, Bool.and_eq_true] at ht
    have h := ht.1.1.2.1
    rw [hLc, hLrefs, hLkd] at h
    exact refCtorsA_of (dom := L.kdom) h fun _ _ h => kdom_mem h
  -- and those with function values in their fields
  have hILF : L.kfOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kfdom
      (fun A v => CVal O R.program (erase A) v) R.program (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0) := by
    intro hkd
    have hsrc2 := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc2
    obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
    have hFo := foData_of_check hD'
    have hDo := dataOk_of_check hD'
    have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
      fun e he => by
        obtain ⟨he, hp⟩ := List.mem_filter.mp he
        simp only [Bool.not_eq_true'] at hp
        exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
          (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (.inl (hGe e he))
    have hI0 : invLowFnA R r L0 = invLowFnA R r L := by
      rcases hLL with rfl | rfl <;> rfl
    rw [hI0, ← hLrefs]
    intro s g hg hd T E w hw hres hof hcv E1 y
    obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
    have hw2 := has_type_adt_env hTW hw2 (.Env [] [])
    exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
      hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (sigOk_of_check hDo hFo hS') hEq
      s g hg (.Env [] []) w _ hw2 (fnK_code hO hTW (fnK_kfdom hkd hd) hof hcv
        (.inl ⟨[], .ADTType s [], rfl, ⟨[], rfl, rfl⟩, hw2⟩))
      (fnK_vk hC.ctorInj (fnK_kfdom hkd hd) (fun F g ps b e h => by
        obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g)
          (T := F) (cgFn_dTy h) (.ClosureV ps b e)
        exact vk_code_of hB0 hb0) (rep_self hof))
      (fun B hB => tyEq_eq _ _ _ hB ▸ fnK_hasV hFo hrmF (fnK_kfdom hkd hd)
        (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrmF _ (kfdom_mem hd))).1 (rep_self hof)) E1 y
  have hvsT' := noInput_typed (AW := AW) (fun _ h => h) hO hTW hTQ (typedCheck_W htyped) hlinkL hLc hLrefs hLμ hLτ hLτs hLed hLfg hLkd hLkf hLfnT hLp0
    hFb0 (rep := fun _ _ vs => vs)
    (fun c tps vs w hw => by
      have := List.sizeOf_lt_of_mem (show w ∈ vs from hw)
      simp only [Value.ADTV.sizeOf_spec]
      omega)
    (fun _ _ _ _ _ _ _ _ ht => ht)
    (fun x T y hx hy =>
      let ⟨v, h1, h⟩ := hg2 x T y hx hy
      ⟨v, v, repV_own v, .inl ⟨rfl, fun _ => hKp⟩, h1, h⟩)
    hDH hC hRCw (invLow_of_all hIL)
    (fun s g hs T E w h1 h2 u hu w' hw' =>
      invLow_of_all hIL s g hs T E w h1 h2 w' (repV_det hu (repV_own w) ▸ hw')) hfkT
    (dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) (foData_of_source hsrc) hILA hILF
    (fun h => partsH_val (P := R.program) (kindsF_link h)) (fun _ _ _ h => h) hnd' hAWty hAWadt
    (fun _ => hKp)
  have hbodies := noInput_bodies hsrc hlinkL hLp0 hFb0 hGsome (fun p hp => by
    obtain ⟨c0, ps0, b0, h0⟩ := p
    exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.2.1) hlfc
  -- the functions that are marked so have bodies that can't get stuck, or the graph answers them
  have hSafe : ∀ p ∈ (freeSigs r).zip (freeBodies R r L0), p.1.safe = true →
      (p.1.app = false ∧ p.1.fail = false ∧
        appGraph cd O R L (codesT O R.program cd) (dataOf r) p.1.name = none ∧
        (splitRefs p.2).1 = [] ∧
        Inox.Bridge.HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret ∧
        safeB (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 = true) ∨
        AnswersNS (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1 := by
    intro p hp hs
    have h := (hfree p hp).1
    simp only [hs, Bool.not_true, Bool.false_or, safeFree] at h
    rcases Bool.or_eq_true_iff.mp h with ht | h
    · right
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      have hnd := (sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        hsrc'.1.1.1.2).nodup
      rw [sigsR, List.map_append] at hnd
      exact answersNS_of_total hcsc htysA (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 ht
    left
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hA, hFl⟩, hAn⟩, hr⟩, hk⟩, hi⟩, hsb⟩ := h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    refine ⟨hA, hFl, hAnsL _ hAn, hr, ?_, hsb⟩
    rw [kind_spec hk]
    exact infer_sound (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) _ _ _ k
      (hi.trans hk)
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hfo := hfnT
  simp only [fnTCheck, Bool.and_eq_true, List.isEmpty_iff] at hfo
  -- the functions that apply function values are dispatchers in the typing of the link
  have hDisp : ∀ s ∈ freeSigs r, s.app = true →
      AppSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
    intro s hs hsA
    have hD := dataOk_of_check hsrc'.1.1.1.1
    have hF := foData_of_check hsrc'.1.1.1.1
    obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
    have h : appSigOk r L s = true := by
      have h0 := (hfree _ hp).2
      cases hsF : s.fail
      · simpa [hsF, hsA] using h0
      · simp [hsF, failSigOk, hsA] at h0
    simp only [appSigOk, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hnψ, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
    split at hps
    · next As B As' hps0 =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hps
      obtain ⟨⟨hAA, hB⟩, hAs⟩ := hps
      cases Inox.Lowered.tysEqB_eq hAA
      cases tyEq_eq _ _ _ hB
      have hGs := hGsome
      rw [hinst] at hGs
      rw [hinst]
      let : FunTyping := mkTyping (linkHs R r L0)
      refine appSig_mk hO (by unfold linkProgram programWithR; rfl) hsA hps0 ?_
        (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsA])
          .NoFunctionEquality) ?_ ?_
      · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
        · rfl
        exfalso
        rcases hGs _ (fun h0 => Option.some_ne_none g (hg.symm.trans h0)) (hgfs s hs (.inl hsA)) with
          ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
          ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
        rotate_right
        rotate_right
        rotate_right
        · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).1 (by simp [hsA])
        · rcases List.mem_append.mp hq with hq | hq
          · rcases List.mem_append.mp hq with hq | hq
            · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
          · obtain ⟨c0, ps0, b0, h0⟩ := q
            exact absurd ((lfCheck_spec (hlfc _ hq)).1 _ hs hqe.symm).1 (by simp [hsA])
        · obtain ⟨-, -, -, happ, -⟩ := (tysCheck_spec (htysA _ hty)).1 s hs htye.symm
          exact absurd happ (by simp [hsA])
        · exact hnψ _ hx rfl
        · exact hnψr _ hx rfl
        · exact hnυ _ hf' rfl
        · exact hnmg m hm (by rcases he with he | he <;> simp [he])
        · exact hncs c hc he
        · exact hnfp q' hq' hqe'
      · rintro h ⟨Ts, U, hT, hres⟩
        rw [hLap] at hT
        refine ⟨_, by simp only [appGraph, hT]; rfl, fun j vs v hfr _ hv => ?_⟩
        rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna] at hres
        rcases Bool.or_eq_true_iff.mp hres with hna | hres
        · -- the graph whose results the link doesn't lower is of no dispatcher's type
          exact absurd rfl (naFits_spec hna (List.mem_append_right _ hs) hsA)
        rcases resFits_spec hres with hres | ⟨As1, B1, h1, Ts1, U1, hB1, hU, hT1, hres1⟩
        · rw [fnRes_resOk hres] at hv
          simp only [wrapF] at hv
          exact appFun_ty hdm (foData_of_source hsrc) (dataHasV_link hdm (foData_of_source hsrc) hrm)
            (lowHasV_link (foData_of_source hsrc) hrmF) hres _ v hv
        · obtain ⟨A2, B2, rfl, -, -⟩ := fnRes_spec hU
          rw [hB1] at hfr ⊢
          rw [hU] at hv
          simp only [wrapF] at hv
          split at hv
          · next i hi =>
            cases hv
            exact ⟨hfr, h1, _, rfl, ⟨Ts1, U1, by rw [hLap]; exact hT1, by
                rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres1⟩⟩
          · next hni =>
            obtain ⟨i, rfl⟩ := appFun_fn _ _ hv
            exact absurd hv (hni i)
      · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
        rw [hLap] at hT
        simp only [appGraph, hT, Option.some.injEq] at hg
        subst hg
        obtain ⟨vs1, hs1, hc1⟩ := sameArgs_of_trV (fun v v' A hA h1 h2 he =>
          (trV_canonD hD h1 h2 (foV_qArg hD hSD v A (qArgF_spec hA).1 h1)
            (foV_qArg hD hSD v' A (qArgF_spec hA).1 h2) (noFin_hasV (qArgF_spec hA).2 h1)
            (noFin_hasV (qArgF_spec hA).2 h2)).mp he)
          (fun A hA' => by
            have := hAs A hA'
            revert this
            cases A <;> simp) h1 h2 he
        exact wrapF_congr ((appFun_congr argsRel_argsW hs1).trans (appFun_congr_canonD argsRel_argsW
          (show canonDs (.IntV j :: vs1) = canonDs (.IntV j :: vs') by simp only [canonDs, hc1])))
    · cases hps
  -- the functions that say where applications of function values fail do so in that typing
  have hFailS : ∀ s ∈ freeSigs r, s.fail = true →
      FailSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
    intro s hs hsF
    have hD := dataOk_of_check hsrc'.1.1.1.1
    have hF := foData_of_check hsrc'.1.1.1.1
    obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
    have h : failSigOk r L s = true := by
      simpa [hsF] using (hfree _ hp).2
    simp only [failSigOk, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, hsA⟩, hnψ⟩, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
    split at hps
    · next As B As' hps0 =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hps
      obtain ⟨hAA, hAs⟩ := hps
      cases Inox.Lowered.tysEqB_eq hAA
      have hGs := hGsome
      rw [hinst] at hGs
      rw [hinst]
      let : FunTyping := mkTyping (linkHs R r L0)
      refine failSig_mk (B := B) (by revert hret; cases s.ret <;> simp) ?_
        (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsF])
          .NoFunctionEquality) hsA hps0 ?_ ?_
      · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
        · rfl
        exfalso
        rcases hGs _ (fun h0 => Option.some_ne_none g (hg.symm.trans h0)) (hgfs s hs (.inr hsF)) with
          ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
          ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
        rotate_right
        rotate_right
        rotate_right
        · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).2 (by simp [hsF])
        · rcases List.mem_append.mp hq with hq | hq
          · rcases List.mem_append.mp hq with hq | hq
            · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
          · obtain ⟨c0, ps0, b0, h0⟩ := q
            exact absurd ((lfCheck_spec (hlfc _ hq)).1 _ hs hqe.symm).2.1 (by simp [hsF])
        · obtain ⟨-, -, -, -, hfl⟩ := (tysCheck_spec (htysA _ hty)).1 s hs htye.symm
          exact absurd hfl (by simp [hsF])
        · exact hnψ _ hx rfl
        · exact hnψr _ hx rfl
        · exact hnυ _ hf' rfl
        · exact hnmg m hm (by rcases he with he | he <;> simp [he])
        · exact hncs c hc he
        · exact hnfp q' hq' hqe'
      · rintro h ⟨Ts, U, hT, -⟩
        rw [hLap] at hT
        exact ⟨_, by simp only [appGraph, hT]; rfl⟩
      · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
        rw [hLap] at hT
        simp only [appGraph, hT, Option.some.injEq] at hg
        subst hg
        obtain ⟨vs1, hs1, hc1⟩ := sameArgs_of_trV (fun v v' A hA h1 h2 he =>
          (trV_canonD hD h1 h2 (foV_qArg hD hSD v A (qArgF_spec hA).1 h1)
            (foV_qArg hD hSD v' A (qArgF_spec hA).1 h2) (noFin_hasV (qArgF_spec hA).2 h1)
            (noFin_hasV (qArgF_spec hA).2 h2)).mp he)
          (fun A hA' => by
            have := hAs A hA'
            revert this
            cases A <;> simp) h1 h2 he
        exact wrapF_congr ((appFun_congr argsRel_argsW hs1).trans (appFun_congr_canonD argsRel_argsW
          (show canonDs (.IntV j :: vs1) = canonDs (.IntV j :: vs') by simp only [canonDs, hc1])))
    · cases hps
  -- the witnesses are the values of the variables of the query that witness them
  have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
      WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bs') p (L.wits R) L.ω (linkCT O cd R L)
        (witInst (L.sig R) (exDK (L.witDK R) e)) := by
    intro e he p hp
    have hpA : p ∈ AW := hAW0 _ (List.mem_flatMap.mpr ⟨e, he, hp⟩)
    obtain ⟨T, hT, hwv0⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl
      (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) he h1 h2) p hp
    have hT : (p.1, T) ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hT⟩
    have hwv := hwv0.toFalse
    have hk := hwk _ hT
    simp only [beq_iff_eq, List.any_eq_true] at hk
    obtain ⟨hpre, y1, hy1, hy⟩ := hk
    have hl := hl' p.1 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
    simp only [g, queryVal, hpre, lookup_nodup hAWnd hpA] at hl
    obtain ⟨y, Tq⟩ := y1
    simp only at hy
    subst hy
    have hc := hvars _ hy1
    simp only [hpre, lookup_nodup hnd' hT] at hc
    have hwkT : (linkCT O cd R L).wk.lookup p.1 = some T := lookup_nodup hnd' hT
    have hct : L.witCodeTy R p.1 = T := by simp [Link.witCodeTy, lookup_nodup hnd' hT]
    rw [hct] at hl
    rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k0, hek, -⟩
    rotate_right
    · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hwv
      refine ⟨_, by simpa only [env_vars] using hl, fun T' k hT' hk => ?_,
        .inr fun s tps i hT' hd hcl => ?_, fun hn => ?_⟩
      · rw [hwkT] at hT'; cases hT'
        rw [hek] at hk; cases hk
        exact witEl_vk (cd := cd) hdm hC hek (witEl_ofTy hO hTW hek ht)
      · rw [hwkT] at hT'; cases hT'
        rw [witInst_ek hd hcl] at hek; cases hek
      · rw [hn T hwkT] at hek; cases hek
    rw [witLow_none hek] at hl
    have hvr0 := (awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw
      (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hwv hek hc
      (lowerT_low R.ctors R.sorts cd (L.sig R).ctors T p.2)).1
    refine ⟨_, by simpa only [env_vars] using hl, fun T' k hT' hk => (by
        rw [hwkT] at hT'; cases hT'; rw [hek] at hk; cases hk),
      .inr fun s tps i hT' hd hcl => ?_, fun _ => ⟨hvr0.elim vk_any_of_vr And.left,
      .inr ⟨fun T' g' hT' hg => ?_, fun U k hcv => collV_lowT hcv⟩⟩⟩
    rotate_left
    · have hTe : (L.wkeys R).lookup p.1 = some T' := hT'
      rw [lookup_nodup hnd' hT] at hTe
      cases hTe
      have hvr := hvr0.resolve_right fun ⟨_, _, _, h⟩ => by
        obtain ⟨_, _, _, h'⟩ := awit_clo hO hTW (witFnKind_shape hg).1 hwv
        rw [h'] at h; simp [CollV] at h
      exact vk_of_vr_df codesT_plain
        (Cd := { code := fun _ w => ∃ ps b e, w = .ClosureV ps b e }) (sig_plain L R)
        (fun _ _ h => h) rfl hvr (.code (awit_clo hO hTW (witFnKind_shape hg).1 hwv))
        (by have := df_witFn (K := (L.sig R).ctors) hT' hg (v := p.2); rwa [hct] at this)
    have hTe : (L.wkeys R).lookup p.1 = some (.ADTType s tps) := hT'
    rw [lookup_nodup hnd' hT] at hTe
    cases hTe
    have hvr := hvr0.resolve_right fun ⟨_, _, _, h⟩ => by
      obtain ⟨E, ht⟩ := awit_has hO hTW hwv
      exact collV_not_adt hO hTW h ht
    rcases hwv0 with hw | ⟨s0, tps0, E, hs0, -, ht, hE⟩ | ⟨hs, -⟩ | ⟨_, hk⟩ | ⟨hk, -⟩
    · simp [WitV, WitV.WitV0, keptTy] at hw
    · cases hs0
      refine witInst_vk hO hTW hψ hd hcl (fun hd => ?_) ht hvr
      unfold exDK at hd
      split at hd
      · cases hd
      next hne =>
      obtain ⟨tys, vars⟩ := E
      obtain rfl : tys = [] := hE <| .inl fun f tps es he => by
        cases tps with
        | nil => rfl
        | cons T Ts => exact absurd he (hne f T Ts es)
      exact ⟨hd, vars, rfl⟩
    · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · cases p.2 <;> simp [CollV] at hk
    · rw [hek] at hk; cases hk
  exact ⟨bs', hK, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩

end Inox.Joined
