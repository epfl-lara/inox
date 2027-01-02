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
/-- The part of the proof of `input_link_model_base_core` that proves the facts of the lambdas, the constants and the function values that the query reads. -/
theorem linkModel_keyB {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} :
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
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    LinkModelCtx1 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' →
    LinkModelCtxR O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' := by
  intro cd AW0 AW AWg WD gS g hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := id hK
  have hwpre : ∀ y T, (L.wkeys R).lookup y = some T → L.pre y = none := fun y T h => by
    have hk := hwk _ (Inox.Lowered.mem_of_lookup h)
    simp only [beq_iff_eq] at hk
    exact hk.1
  obtain ⟨hAWv, hAWd⟩ := aw_values (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw
    (codesT_code cd) (ownReps_plain codesT_plain) (V := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (fun p hp T' hT => by
      have hc := hvars _ hp
      simpa only [hwpre _ _ hT, hT] using hc)
    (fun T k v hk hv => witEl_vk (cd := cd) (O := O) hdm hC hk hv) hnd' hAWty hAWadt
  -- the variables that witness parameters have values of the types of these, whether the quantifiers hold or not
  have hInst : ∀ y T, (y, T) ∈ L.wkeys R → L.instKey R y T = true →
      ∃ v, O.has_type R.program (.Env [] []) v T = true ∧ WitL (L.sig R).cmap (codesT O R.program cd) (.Env [] bs')
        (y, v) (L.wits R) L.ω (linkCT O cd R L) (witInst (L.sig R) (L.wits R).dk) := by
    intro y T hyT hky
    obtain ⟨y1, hy1, hye⟩ := List.any_eq_true.mp (hwk _ hyT).2
    have hyV : y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨y1, hy1, by simpa using hye⟩
    exact inst_vals (A := AW0) hO hTW hψ hky hnd' hyT (hwpre _ _ (lookup_nodup hnd' hyT)) hAW0has
      (fun T v hA hT => hAWv y T v hA hT hyV) (hl' _ hyV)
  -- the variables of the query that typing symbols type are lowerings of values of their types
  have hTV : Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
      (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      R.query (R.CallsTyped O L.outer)
      (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r))) := by
    have hV : ∀ q A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some A →
        ∃ w, lookup_var bs' q = .Ok w ∧ HasV (dataOf r) w A := fun q A hA =>
      have hmq := Inox.Lowered.mem_of_lookup hA
      ⟨_, hl' q (List.mem_map.mpr ⟨_, hmq, rfl⟩), forall₂_mapP_mem g hvs' _ hmq⟩
    have hin := Inox.TypedTerms.inputVars_typed hSolIn hbs
    refine ⟨⟨bs, Inox.TypedTerms.qVarsTyped_low hEnv hin hV, ?_, ?_, inputVars_bound hSolIn hbs,
        L.witBs O R bs, fun g g0 k T δ h0 hf => by rw [← hinBs]; exact typingD_graph htysA h0 hf⟩, fun w hw => ?_⟩
    · have h := (hWI bs hbs).2.2.1
      rcases hLL with rfl | rfl <;> exact h
    · obtain ⟨-, bs0, hbs0, hq⟩ := hSolIn
      rw [hbs] at hbs0; cases hbs0
      exact hq
    · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp hw
      have hDK := fun (s : Id) (tps : List Ty) (E : Env) (v : Value) (hd : (L.sig R).dsorts s (erase_all tps) = true)
          (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) =>
        And.intro (dsorts_has (Cd := CodeTy O R L) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht)
          (dsorts_noCloT hO hTW hd hcl ht)
      rcases List.mem_append.mp hps with hps | hps
      swap
      · -- those of a quantifier that may hold
        obtain ⟨e, he, hpe⟩ := List.mem_filterMap.mp hps
        split at hpe
        swap
        · cases hpe
        split at hpe
        swap
        · cases hpe
        next hi =>
        cases hpe
        obtain ⟨vs, hvs, hWs⟩ := params_inst (cg := L.wits R) (ω := L.ω) (W := fun p => WitL (L.sig R).cmap
          (codesT O R.program cd) (.Env [] bs') p (L.wits R) L.ω (linkCT O cd R L) (witInst (L.sig R) (L.wits R).dk))
          hO hTW (instPs_vals (W := fun p => WitL (L.sig R).cmap
          (codesT O R.program cd) (.Env [] bs') p (L.wits R) L.ω (linkCT O cd R L) (witInst (L.sig R) (L.wits R).dk)) hO he hi hInst)
        exact Inox.TypedTerms.witGroup_typed hO hTW hCgW hDK hEnv hin hV (hvs _) hWs
          ((keysIn_link hwkN _ he).mono (instPs_keys he))
      obtain ⟨q, hq, hps⟩ := List.mem_flatMap.mp hps
      obtain ⟨e, he, hpe⟩ := List.mem_filterMap.mp hps
      obtain ⟨N, hN⟩ := hFin q hq
      obtain ⟨ps', body, rfl, hF⟩ := conjNegs_false hN he
      cases hpe
      obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
      have hex := mem_exs hq (conjNegs_topEx he)
      exact Inox.TypedTerms.witGroup_typed hO hTW hCgW hDK hEnv hin hV
        ((Inox.Local.pht_capture_iff hO hTW).mp hp)
        (fun p hp => (hW _ hex p (by
          simp only [witsC, wits, List.mem_append]; exact .inl hp)))
        ((keysIn_link hwkN _ hex).mono fun k hk => by
          simp only [witKeysP, witKeysC, witKeys, List.mem_append]; exact .inl hk)
  -- the application that a call of an uninterpreted function is lowered to is answered only where
  -- the call has a value
  have hUnR : AppRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) →
      UnintRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
        (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
    intro hAR
    have key : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ →
        ∃ gc j, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
          gc [] = .Ok (.IntV j) ∧ ∀ ks k, (L.sig R).apps g = some (ks, k) →
          ∀ vs vs', Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
          VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
            ∀ v, gg (.IntV j :: vs') = .Ok v →
              ∃ n u, unintEvalAt noGraph O R.program n (L.fn f) θ vs = .Ok u := by
      intro f c g θ hc hg hθ
      obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS f c g θ hc hg hθ
      refine ⟨gc, _, hgc, hgcv, fun ks k hk vs vs' hH hV => ?_⟩
      have stuck : unintEvalAt noGraph O R.program 1 (L.fn f) θ vs = .Stuck →
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
            ∀ v, gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: vs') = .Ok v →
              ∃ n u, unintEvalAt noGraph O R.program n (L.fn f) θ vs = .Ok u := fun hst => by
        obtain ⟨gg, hgg, hs⟩ := hS 1 vs hst ks k vs' hk hH hV
        exact ⟨gg, hgg, fun v hv => by rw [hs] at hv; cases hv⟩
      rcases hl : lookup_interpretation R.interps (L.fn f) θ with i | _ | _
      · obtain ⟨f0, tps0, ps, _, _, b⟩ := i
        obtain ⟨T, hw, hcd, B, hB, hb, -⟩ := hUnI f c g θ hc hg hθ hl
        obtain ⟨gg, hgg, h⟩ := hAR g ks k hk _ hcd (.IntV _)
          (fun _ _ _ _ => ⟨_, B, rfl, hB, hb⟩) vs vs' hH hV
        refine ⟨gg, hgg, fun v hv => ?_⟩
        obtain ⟨n, u, hu⟩ := h v hv
        have hpos : ¬ n ≤ 0 := fun hn => by
          simp only [hw, interpClosure] at hu
          rw [fapplyA_closure, dite_eq_left hn] at hu; cases hu
        refine ⟨n, u, ?_⟩
        rw [hw] at hu
        simp only [unintEvalAt_unfolds, hpos, ite_false, InputRead.program, hl]
        rcases hbs : bind_all ps vs with bs | _ | _
        · rw [fapply_interp hpos hbs] at hu; exact hu
        · rw [fapply_interp_stuck hpos hbs] at hu; cases hu
        · exact absurd hbs (bind_all_ne_oof ps vs)
      · exact stuck (by simp [unintEvalAt_unfolds, InputRead.program, hl])
      · exact absurd hl (lookup_interpretation_ne_oof _ _ _)
    rintro f θ c g (⟨rfl, h⟩ | h)
    · simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hp =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hfn, hθ⟩ := plainFn_spec hp
        have := key f c0 g0 [] hc hg (by rw [hθ]; rfl)
        rwa [hfn] at this
      · cases h
    · simp only [Link.sig] at h
      split at h
      · next n hn =>
        obtain ⟨rfl, hθ⟩ := ukey_spec hn
        split at h
        · next c0 g0 hc hg =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact key n c0 g0 θ hc hg hθ
        · cases h
      · cases h
  have hSim : LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
      R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
    refine ⟨fun {Γ e e' k} h {B env env'} hE _ fuel v hv => ?_, hApp, eqK_link hO hKp, hLamC,
      fun h B env env' hE hTy fuel v hv => ?_,
      fun hN _ _ _ _ _ h _ _ _ hE hTy _ hs => lowers_stuckV hO hC hN hSrc hLamC hMerge h hE hTy hs,
      fun hAR f θ c g hf => hUnR hAR f θ c g hf⟩
    swap
    · obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
        hInl hRef hMerge hBase hPS fuel.toNat h B _ _ hE hTy fuel (Int.self_le_toNat fuel) _ hv
      exact ⟨h1, v', h2, max fuel B', h3⟩
    obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
      hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat h B _ _ hE (by assumption) fuel
      (Int.self_le_toNat fuel) _ hv
    exact ⟨h1, v', h2, max fuel B', h3⟩
  have hAWi : ∀ y v, AW.lookup y = some v → (L.wkeys R).lookup y = some .IntegerType →
      ∃ i, v = .IntV i := by
    intro y v hy hT
    obtain ⟨T, hT', hwv⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hy)
    have hTT := lookup_nodup hnd' hT'
    simp only at hTT
    rw [hT] at hTT
    cases hTT
    obtain ⟨-, hw0⟩ := (witV_kept rfl).mp (awit_witV (fun U h hA => ((L.wits R).ek_wit U h hA).1) hwv rfl)
    cases v <;> first | exact ⟨_, rfl⟩ | simp at hw0
  have hLVal := fun {c h : Id} {ps : List Param} {b : Expr} {k : LK} {val : Int → Value} =>
    lamVar_link (c := c) (h := h) (ps := ps) (b := b) (k := k) (val := val) hO hl' hEnv hTW hCC.1
      (fun x y T hx hy hT => by
        obtain ⟨v, hv1, hv2, -⟩ := hg x _ y hx hy
        rcases hv2 with ⟨hv2, -⟩ | ⟨hv2, -⟩
        · exact ⟨v, hv1, hv2⟩
        · exact absurd hv2.1 (by simp [hT]))
      (fun x y k hctx => by
        obtain ⟨z, hz⟩ : ∃ z, L.ρ.lookup x = some z := by
          cases hz : L.ρ.lookup x with
          | none => simp [Link.ctx, hz] at hctx
          | some z => exact ⟨z, rfl⟩
        have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hz)
        simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        exact ⟨hpre, List.mem_map.mpr ⟨y1, hy1, hy⟩⟩)
      hAWv hAWd hAWadt hCgW
      (fun y T hy => by simp only [List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none])
      hLift
  have hLV : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
      LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
        .IntV (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
        ((L.la.lookup c).getD []) := by
    intro c ps b h hlk hfr
    obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, hnd, hld, -⟩ :=
      lcCheck_spec (hlcc _ (Inox.Lowered.mem_of_lookup hlk))
    refine hLVal (c := c) (h := h) (ps := ps) (b := b) (k := .code h) (val := .IntV)
      (by simp [Link.sig, hlmn, hlk]) hld
      (fun v hv => by cases hv; assumption)
      (fun i v hv => ?_) ?_ ?_ hwit hnd hfr
    · obtain ⟨_, _, _, j, B, hc, he, hj, hB⟩ := Inox.Lowered.vk_code_clo hv
      cases he
      rw [← hc] at hB
      exact ⟨B, hj, hB⟩
    · rw [lc_graph hO (ps := ps) (b := b) (h := h) (by simp [hlk]) hTn hυc hmc hcsc' hlmn hfpc hld]
      simp only [Link.lcCode, List.map_map]; rfl
    · refine (hl' c (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)).trans ?_
      show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ c) = _
      simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map,
        swVal_none (hSwF c _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (by simp [hlk]))]; rfl
  have hLVF : ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
      LamVarAll (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
        (mkClo h (Inox.Lowered.fnParams ps.length))
        (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
        ((L.la.lookup c).getD []) := by
    intro c ps b h hlk hfr
    obtain ⟨⟨As, B0, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ :=
      lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hlk))
    refine hLVal (c := c) (h := h) (ps := ps) (b := b) (k := .fn h ps.length)
      (val := mkClo h (Inox.Lowered.fnParams ps.length)) (by simp [Link.sig, hlk])
      (lamTOk_of_lm hwit hnd (hlc _ (Inox.Lowered.mem_of_lookup hlk))).1
      (fun v hv => by cases hv; assumption)
      (fun i v hv => ?_) ?_ ?_ hwit hnd hfr
    · simp only [VK] at hv
      obtain ⟨j, qs, hvr, he, -, -⟩ := hv
      obtain rfl := (mkClo_code he).2
      cases hvr with
      | mk hj hb => exact ⟨_, hj, hb⟩
    · rw [lam_graph hlk hTn hυc hmc hcsc']
      simp only [Link.lcCode, List.map_map]; rfl
    · refine (hl' c (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)).trans ?_
      show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ c) = _
      simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map,
        swVal_none (hSwF c _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (by simp [hlk]))]; rfl
  -- the graph answers the calls of the constants of lambdas with their values
  have hCs : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
        lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) → (∀ y ∈ (varsOf r.tuples (fnVars
            r.tuples r.fns) (sigsR r) r.query).map
      Prod.fst, lookup_var bsX y = .Ok (g y)) →
      Inox.Subst.ConstsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (L.lmArgsW all)
          bsX := by
    intro all bs' hga hl' c hc
    obtain ⟨⟨c', ps', b', h'⟩, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hp, hng⟩ := List.mem_filter.mp hp
    simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hng
    have hF : ∀ (fv : Id × Id → Value) (l : List (Id × Id)),
        (∀ q ∈ l, lookup_var bs' q.2 = .Ok (fv q)) →
        List.Forall₂ (fun a u => lookup_var bs' a = .Ok u) (l.map Prod.snd) (l.map fv) := by
      intro fv l hl
      induction l with
      | nil => exact .nil
      | cons q l ih => exact .cons (hl q (.head _)) (ih fun q' h => hl q' (.tail _ h))
    -- the witnesses and the variables of the input that the closures capture have their
    -- values in the query
    have hgv : ∀ {c : Id} {as : List (Id × Id)}, (∀ q ∈ as, LaOk R r L c q) →
        (all = true ∨ ∀ q ∈ as, ∀ q' ∈ L.ωg, ¬ q'.2 = q.2) →
        ∀ q ∈ as, lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
      intro c as hwit hng q hq
      rcases hwit q hq with ⟨hψq, -, ⟨hpn, ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, hgq⟩⟩ |
          ⟨hpq, hTk, T, hTq⟩⟩ |
        ⟨g0, -, -, hψq, -, -, -, -, hpq, hwq, -, -, T, hTq⟩ |
        ⟨g0, -, -, hψq, -, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        rw [hl]
        exact congrArg _ (queryVal_laVal_wit (Link.capG_none hψq) hpq hwq (by
          rw [List.lookup_append, hAWgnone q.2 (hwg q.2 _ hwq), Option.or_none]))
      · rcases hng with hall | hng
        · rw [laVal_none (Link.capG_none hψq) hpn fun T hT => by rw [hwg _ _ hT] at hgq; cases hgq]
          exact hga hall _ _ hgq
        · exact absurd hqe (hng q hq q' hq')
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        rw [hl]
        exact congrArg _ (queryVal_laVal_pre (Link.capG_none hψq) hpq)
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        rw [hl]
        exact congrArg _ (queryVal_laVal_wit hψq hpq hwq (by
          rw [List.lookup_append, hAWgnone q.2 (hwg q.2 _ hwq), Option.or_none]))
      · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
        obtain ⟨v, hv1, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs q.1 T hT
        rw [hl]
        simp only [g, queryVal, hpq, hT, hv1, hfT, ite_true, hψq, laVal, Option.isSome_some]
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
      simp only at hlk
      obtain ⟨⟨As, B, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, -⟩ :=
        lamFree_spec (hlmc _ hp)
      refine ⟨_, _, _, lam_graph hlk hTn hυc hmc hcsc',
        hF (laVal cd R r L bs (AW ++ AWg)) _ (hgv hwit hng), rfl, ?_⟩
      have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
      simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk,
        swVal_none (hSwF c' _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (by simp [hlk]))] at hl
      exact hl
    · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
      simp only at hlk
      obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, -, hld, -⟩ :=
        lcCheck_spec (hlcc _ hp)
      refine ⟨_, _, _, lc_graph hO (show (L.lc.lookup c' <|> L.lf.lookup c') = some (ps, b, h) by
          rw [hlk]; rfl) hTn hυc hmc hcsc' hlmn hfpc hld,
        hF (laVal cd R r L bs (AW ++ AWg)) _ (hgv hwit hng), rfl, ?_⟩
      have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
      simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk,
        swVal_none (hSwF c' _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (by simp [hlk]))] at hl
      exact hl
  -- an expression of the query whose substitution of the lambdas holds, holds
  have hσX : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
        lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) → (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
      Prod.fst, lookup_var bsX y = .Ok (g y)) → ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) m (Env.Env [] bsX) (lamSubW L all e') = .Ok v →
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok v := by
    intro all bs' hga hl' e' m v hm1 h1
    unfold lamSubW at h1
    split at h1
    · next hsc =>
      exact (Inox.Subst.feval_substC_eq hO (by omega : 0 < m) hsc (hCs all bs' hga hl')).trans h1
    · exact h1
  have hσ : ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) m (Env.Env [] bs') (lamSub L e') = .Ok v →
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok v := hσX false bs' (fun h => by cases h) hl'
  -- the closures that name function values in the query have the parameters `fnParams`
  have hCanX : ∀ bsX : List Binding, (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst, lookup_var bsX y = .Ok (g y)) →
      ∀ y v, fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true → lookup_var bsX y = .Ok v →
      ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length := by
    intro bsX hlX y v hy hv h ps j he
    simp only [fnVarOk, Bool.and_eq_true] at hy
    obtain ⟨hyt, hy⟩ := hy
    obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyt
    rw [hlX y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩)] at hv
    have hv : g y = v := by injection hv
    subst hv
    have hmk : ∀ h' n j', mkClo h' (fnParams n) j' = mkClo h ps j → ps = fnParams ps.length := by
      intro h' n j' he
      have : fnParams n = ps := by
        simp only [mkClo, Value.ClosureV.injEq] at he; exact he.1
      subst this
      rw [← Inox.Simplified.param_ids_length, fnParams_length]
    split at hy
    · next x hpre =>
      obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hy
      obtain ⟨w, hw, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs x Tx hTx
      simp only [g, queryVal, hpre, hTx, hw, hft, ite_true] at he
      unfold Link.fnVal at he
      split at he
      · split at he
        · exact hmk _ _ _ he
        · simp [mkClo] at he
      · simp [mkClo] at he
    · next hpre =>
      cases hlm : L.lm.lookup y with
      | some q =>
        obtain ⟨ps0, b0, h0⟩ := q
        obtain ⟨⟨As, B, hΓ⟩, -, hnw, -⟩ := lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hlm))
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hlm,
          swVal_none (hSwF y _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (by simp [hlm]))] at he
        exact hmk _ _ _ he
      | none =>
        -- the code of a lambda is no closure
        rw [hlm, Option.isSome_none, Bool.false_or] at hy
        obtain ⟨⟨ps0, b0, h0⟩, hlk⟩ := Option.isSome_iff_exists.mp hy
        obtain ⟨hΓ, -, hnw, -⟩ := lcCheck_spec (hlcc _ (Inox.Lowered.mem_of_lookup hlk))
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hlk,
          swVal_none (hSwF y _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (by simp [hlk]))] at he
        simp [mkClo] at he
  -- the variables of the query that expressions of function values of the input are lowered to
  have hSide : SideRead cd O R r L (linkProgram R r L0) bs bs' :=
    ⟨@fun e y h k hk hlc hsc hyo fuel v hv => by
      obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat
        ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hEnv rfl fuel (Int.self_le_toNat fuel) _ hv
      have h4 := hσ _ _ _ (le_max_right (max fuel B') 1) (h3 _ (le_max_left _ _))
      simp only [fevalA, env_vars] at h4
      refine ⟨v', h4, h1, h2, fun hqf => ?_⟩
      unfold sideCode at hsc
      rw [show L.jfTy (erase ((L.appTy R h).getD .UnitType)) = true from hqf] at hsc
      simp only [Bool.not_true, Bool.false_or] at hsc
      split at hsc
      · next x =>
        -- the variable of the query for a variable of the input
        simp only [Bool.and_eq_true, beq_iff_eq] at hsc
        obtain ⟨⟨hpre, hψx⟩, hTx⟩ := hsc
        obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hTx
        simp only [fevalA, env_vars] at hv
        simp only [fnVarOk, Bool.and_eq_true] at hyo
        obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyo.1
        have hl := h4.symm.trans
          (hl' y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩))
        replace hl : v' = g y := by injection hl
        simp only [g, queryVal, hpre, hTx, hv, hft, ite_true] at hl
        rcases hk with rfl | ⟨n, rfl⟩
        · obtain ⟨_, _, _, j, _, -, he, -⟩ := Inox.Lowered.vk_code_clo h2
          rw [he] at hl ⊢
          unfold Link.fnVal at hl
          simp only [hψx, Link.xCodeTy] at hl
          split at hl
          · simp [mkClo] at hl
          · exact hl
        obtain ⟨j, qs, -, he, -⟩ := h2
        rw [he] at hl ⊢
        unfold Link.fnVal at hl
        simp only [hψx, Link.xCodeTy] at hl
        split at hl
        · exact ⟨_, hl⟩
        · simp [mkClo] at hl
      · next c args _ _ =>
        -- the call of the constant of a lambda
        have hls : lamSub L (.Variable y) = .FunctionInvocation c [] args := by assumption
        simp only [Bool.and_eq_true] at hsc
        obtain ⟨hlo, hca⟩ := hsc
        have hnl := sideLam_spec hlo
        obtain ⟨ws, hws, hwe⟩ := capArgs_eval hEnv (Inox.Lowered.capsEq_spec hca)
        obtain ⟨-, v'', ⟨-, gc, hgc, hgv⟩, hq⟩ := hLam' (L.sig R).tenv c _ _ hnl _ (L.sig_tyOk0 R hO _ rfl) ws hws _ _ hv
        have h5 := hσ (.Variable y) 1 v'' (by omega) (by
          rw [hls]
          simp only [fevalA, hwe 1 (by omega)]
          rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
          exact hgv)
        simp only [fevalA, env_vars] at h5
        rw [h4] at h5
        cases h5
        exact hq h hk
      · exact absurd hsc Bool.false_ne_true, fun hy hv => hCanX bs' hl' _ _ hy hv,
      @fun y T v hy hv => by
        simp only [codeLeaf, Bool.and_eq_true] at hy
        obtain ⟨hyt, hy⟩ := hy
        obtain ⟨T0, hyt⟩ := Option.isSome_iff_exists.mp hyt
        have hl := hv.symm.trans
          (hl' y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩))
        replace hl : v = g y := by injection hl
        split at hy
        · next x hpre =>
          -- the variable of the query for a variable of the input
          simp only [Bool.and_eq_true] at hy
          obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hy.1
          simp only [Bool.and_eq_true] at hft
          obtain ⟨w, hw, hwt⟩ := bind_lookup_typed R.vars vs bs hbs hvs x Tx hTx
          obtain ⟨hft, hfk⟩ := hft
          simp only [g, queryVal, hpre, hTx, hw, hft.1, ite_true] at hl
          have ht := (hwt.resolve_left fun h => by
            have h1 := h.2
            have h2 := hft.1
            cases Tx <;> simp [isFunArrow] at h2
            simp [isFnTy] at h1).2
          rw [Inox.Lowered.tyEq_eq _ _ _ hft.2] at ht
          refine ⟨L.xCodeTy R x, w, Inox.Lowered.tyEq_eq _ _ _ hy.2, ⟨ht, fun on => by
            rw [PerLink.qtOn (O := O) (R := R) (L := L) on, Bool.not_true, Bool.false_or] at hfk
            obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hfk
            exact Inox.Lowered.tyEq_eq _ _ _ hft.2 ▸ (hfkT x Tx k w hTx hk hw).1.2 on⟩, ?_⟩
          rw [hl]
          unfold Link.fnVal
          split
          · split
            · exact .inr ⟨_, _, rfl⟩
            · exact .inl rfl
          · exact .inl rfl
        · replace hy := (Bool.or_eq_true _ _).mp hy
          rcases hy with hy | hy
          · -- a witness of a quantifier
            obtain ⟨T1, k1, hT1, hk1, he1, hd1, hq1⟩ := witCodeOk_spec hy
            have hwl := lookup_nodup hnd' hT1
            simp only [g, queryVal, ‹L.pre y = none›, hwl] at hl
            cases hA : AW.lookup y with
            | some w =>
              rw [hA] at hl
              obtain ⟨T2, hT2, hw⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hA)
              have h2 : T1 = T2 := Option.some.inj (hwl.symm.trans (lookup_nodup hnd' hT2))
              replace hw : AWitV O R.program (L.wits R).ek w T1 := h2 ▸ hw
              obtain ⟨ps, b, e, rfl⟩ := awit_clo hO hTW (witFnKind_shape hk1).1 hw
              refine ⟨T1, _, he1, he1 ▸ awit_fnTcv hO hTW (PerLink.res (L := L)) (witFnKind_shape hk1).1
                (fun on => ⟨(hq1 (PerLink.qtOn (O := O) (R := R) on)).1, by
                  rw [PerLink.looses (O := O) (R := R) (L := L) on]
                  exact he1 ▸ (hq1 (PerLink.qtOn (O := O) (R := R) on)).2.1⟩)
                hw, .inl ?_⟩
              rw [hl]
              simp only [Link.witCodeTy, hwl, Option.getD_some]
              exact witLow_clo (witFnKind_shape hk1).1 ..
            | none =>
              rw [hA] at hl
              obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd1
              have hw1 : dfltV R.ctors R.sorts (erase T1) = some w := by rw [he1]; exact hw
              refine ⟨T1, w, he1, ⟨by
                simpa only [erase_erase] using dfltV_tcv (O := O) (P := R.program) hO hw, fun on =>
                  dfltPer_of hO hTW.consistentC T w (hq1 (PerLink.qtOn (O := O) (R := R) on)).2.2 hw⟩, .inl ?_⟩
              rw [hl]
              obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk1 <;>
                simp only [hk1, Option.isSome_some, ite_true, dfltCode, hw1]
          -- the constant of a lambda
          split at hy
          swap
          · cases hy
          next c args hls =>
          split at hy
          swap
          · cases hy
          next ps b k hlk =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hy
          obtain ⟨⟨⟨⟨hfk, hkT⟩, hld⟩, hca⟩, hty⟩ := hy
          have hev : feval noGraph O R.program 0 (.Env [] bs) (.Lambda ps b) =
              .Ok (.ClosureV ps b (capture (.Env [] bs) (.Lambda ps b))) := by simp only [fevalA]
          have ht := opTyped_tcv hO hTW (PerLink.res (L := L0)) hEnv (declV_input hO hTW.toAnswered hSolIn hbs) hty hev
          obtain ⟨ws, hws, hwe⟩ := capArgs_eval hEnv (Inox.Lowered.capsEq_spec hca)
          obtain ⟨-, v'', ⟨-, gc, hgc, hgv⟩, hq⟩ := hLamG [] c (letsE ((L.sig R).lamDefs c) (.Lambda ps b)) k
            (.Env [] bs) (.inr ⟨rfl, _, _, hlk, rfl⟩) (Inox.Lowered.tyOk_nil _ _) ws hws 0 _
            (by rw [hld]; exact hev)
          have h5 := hσ (.Variable y) 1 v'' (by omega) (by
            rw [hls]
            simp only [fevalA, hwe 1 (by omega)]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
            exact hgv)
          simp only [fevalA, env_vars] at h5
          rw [hv] at h5
          cases h5
          replace hkT := Inox.Lowered.tyEq_eq _ _ _ hkT
          cases k <;> simp only [fnKind, Bool.false_eq_true] at hfk
          case fn h n =>
            obtain ⟨ps', hq⟩ := hq h (.inr ⟨n, rfl⟩)
            exact ⟨_, _, hkT, ht, .inr ⟨_, _, hq⟩⟩
          case code h => exact ⟨_, _, hkT, ht, .inl (hq h (.inl rfl))⟩,
      @fun e e' k hlc fuel v hv => by
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hEnv rfl fuel (Int.self_le_toNat fuel) _ hv
        exact ⟨_, v', hσ _ _ _ (le_max_right (max fuel B') 1) (h3 _ (le_max_left _ _)), h1, h2⟩⟩
  exact ⟨hK, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the facts of the lowerings of the constraints and the witnesses of a proposition of the query. -/
theorem linkModel_keyC {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} :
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
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    LinkModelCtxR O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' →
    ∀ q' ∈ queryOf r.tuples (appIds r) r.query,
    ∃ Nt0 Np0, LinkModelCtx3 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q' Nt0 Np0 (fun rfm =>   ∀ (Γ : Semantics.Id → Option (Expr × LK)) (B : ℤ) (env env' : Env),     env_types env = [] →       EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)           (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env'           (linkCT O cd R L) →         RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env           (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env') (fun gs cs =>   (∀ c ∈ cs.head?,       ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e) ∧     (∀ c ∈ cs.head?,         ∃ fuel,           ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) c =             Result.Ok true) ∧       ∀ p ∈ gs ++ cs.tail,         ∃ fuel,           fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) p =             Result.Ok (Value.BoolV true)) := by
  intro cd AW0 AW AWg WD gS g hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtx1.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hK.toLinkModelCtx1
  obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := id hK
  intro q' hq'
  obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI0)
  obtain ⟨Np0, hNp0⟩ := fuel_all _ (pathTypings_hold hO hTW (refsHeld hO hD) hVO)
  have hNt : ∀ e ∈ R.heldFacts, ∃ m,
      ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
    intro e he
    simp only [InputRead.heldFacts, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
    · exact ⟨Np0, Inox.FMono.ftruth_of_bool (hNp0 e he Np0 (Int.le_refl _))⟩
    · exact hFin e he
  have hLS : ∀ e', (∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) f (Env.Env [] bs') (lamSub L e') = .Ok (.BoolV true)) →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
    intro e' ⟨B', hB'⟩
    exact ⟨max B' 1, fun m hm => hσ e' m _ (le_trans (le_max_right _ _) hm)
      (hB' m (le_trans (le_max_left _ _) hm))⟩
  -- the conjunct that the constraints of the input are lowered to, under the typings
  have hLow : Inox.Lowered.LowSound noGraph (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
    intro e e' h fuel b hv
    obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
      hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat h _ _ _ hEnv rfl fuel
      (Int.self_le_toNat fuel) _ hv
    rw [show v' = .BoolV b from any_prim hvk rfl] at hev
    exact ⟨max fuel B', hev⟩
  have hCS := Inox.Lowered.truthSound_of_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
    hMerge hBase hPS hEnv (L.sig_tyOk0 R hO _ rfl)
  have hBxR : BoolsOk (boolExpr R.funs) noGraph O R.program := fun _ he _ _ _ hv =>
    boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
  have hbl : ∀ e, boolExpr R.funs e = true → ∀ fuel,
      ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true →
      feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok (.BoolV true) :=
    fun e he fuel hf0 => Inox.FMono.ftruth_bool hf0 fun v hv => hBxR e he fuel _ v hv
  have hFS := falseSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
    hPS (L.sig_tyOk0 R hO) hCgW
    (fun s tps i vars v hd hcl ht =>
      has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1)
    (X := Link.exs R) rfl hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_inst h)
    (keysIn_link hwkN)
  have hX : ∀ c ∈ (lowerInputs R).head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
      Inox.Lowered.NegIn (Link.exs R) e := by
    intro c hc e he
    rw [lowerInputs_head] at hc
    have hcR := List.mem_of_mem_head? hc
    refine ⟨fun qs b h => ?_, fun f tps es h => ?_⟩ <;>
    · subst h
      refine mem_exs hcR ?_
      rcases he with rfl | ⟨es, rfl, he⟩
      · simp [topEx]
      · simp only [topEx, List.mem_flatMap]
        exact ⟨_, he, by simp [topEx]⟩
  have hDS := dataTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
    hPS (L.sig_tyOk0 R hO) (upOk_sub hUp (M' := lowM R r L) fun m hm => by
      unfold lowM at hm
      rw [← hLp0] at hm
      exact (List.mem_filter.mp hm).1)
    (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
      simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
      (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
    (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl)
    rfl hEnv
  -- the lowerings of quantifiers that `lowerHolds` leaves to `rfm`
  let RfOk (rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) : Prop :=
    ∀ (Γ : Id → Option (Expr × LK)) (B : Int) (env env' : Env), env_types env = [] →
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env' (linkCT O cd R L) →
      Inox.Lowered.RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
  have hRfR : ∀ qbs, RfOk (fun S => lowerForallR S L.lamCode qbs 1000) := fun _ Γ B env env' h1 h2 =>
    refTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      hPS hTr h1 h2
  have hIn : ∀ rfm, RfOk rfm → ∀ f tps es ps qs b tparams fuel, (L.sig R).inl f = some (ps, .Forall qs b) →
      (L.sig R).inlT f = some tparams → TysAt (L.sig R).tenv tps tps →
      ftruth noGraph O R.program fuel (Env.Env [] bs) (.FunctionInvocation f tps es) = .Ok true →
      ∃ E m, ftruth noGraph O R.program m E (.Forall qs b) = .Ok true ∧
        Inox.Lowered.TruthSound noGraph ((L.sig R).scope (some tps) tparams) (inlineCtx (L.ctx R) ps es) O
          R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
        (((L.sig R).scope (some tps) tparams).baseTy = true →
          Inox.Lowered.DataTruthSound noGraph ((L.sig R).scope (some tps) tparams) (lowM R r L)
            (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          Inox.Lowered.RefTruthSound noGraph (rfm ((L.sig R).scope (some tps) tparams))
            (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')) ∧
        Inox.Lowered.LowSound noGraph ((L.sig R).scope (some tps) tparams) (inlineCtx (L.ctx R) ps es) O
          R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
    intro rfm hrfm f tps es ps qs b tparams fuel hf ht hθ he
    obtain ⟨bs2, m, hE2, hTy2, hb⟩ := Inox.Lowered.inline_env hInl (fun _ _ _ _ => rfl) hO hf ht hθ
      (by simp [Inox.FMono.propForm]) hEnv (L.sig_tyOk0 R hO _ rfl) he
    refine ⟨_, m, hb, ?_, ?_, ?_⟩
    · exact Inox.Lowered.truthSound_at hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
        hInl hRef hMerge hBase hPS hE2 hTy2
    · intro hz
      have hz' : tparams.zip tps = [] := baseTy_scope hz
      have hbt : bind_types tparams tps (env_types (Env.Env [] bs)) = [] := by
        cases tparams with
        | nil => simp [bind_types]
        | cons _ _ => cases tps with
          | nil => simp [bind_types]
          | cons _ _ => simp at hz'
      rw [hbt] at hE2 ⊢
      rw [show (L.sig R).scope (some tps) tparams = L.sig R by
        simp only [LSig.scope, hz', List.nil_append]; rfl]
      refine ⟨?_, ?_⟩
      · have hUp' := (upOk_sub hUp (M' := lowM R r L) fun m hm => by
            unfold lowM at hm
            rw [← hLp0] at hm
            exact (List.mem_filter.mp hm).1)
        have hQd : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
            O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])) := (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
            (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
        exact dataTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
          hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) hUp' hQd
          (wraps_wf (R := R) hO (progData_programWithR _ _ _ _ _) hwl) rfl hE2
      · exact hrfm _ _ _ _ rfl hE2
    · intro e e' h fuel b0 hv
      obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn
        hUnT hGF hLamC hInl hRef hMerge hBase hPS fuel.toNat h _ _ _ hE2 hTy2
        fuel (Int.self_le_toNat fuel) _ hv
      rw [show v' = .BoolV b0 from any_prim hvk rfl] at hev
      exact ⟨max fuel B', hev⟩
  -- constraints whose first one holds, with the negated quantifiers in it witnessed, and whose
  -- typings and other ones are true
  let ConsOk (gs cs : List Expr) : Prop :=
    (∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
      Inox.Lowered.NegIn (Link.exs R) e) ∧
    (∀ c ∈ cs.head?, ∃ fuel, ftruth noGraph O R.program fuel (Env.Env [] bs) c = .Ok true) ∧
    ∀ p ∈ gs ++ cs.tail, ∃ fuel,
      feval noGraph O R.program fuel (Env.Env [] bs) p = .Ok (.BoolV true)
  have hInC : ConsOk (typings R) (lowerInputs R) := by
    refine ⟨hX, fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp)),
      fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
    · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
      obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
      exact ⟨f0, hbl p hpb f0 hf0⟩
  have hLowC : ∀ rf rc bn gs cs c', RefTruthSound noGraph rf (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
      Inox.Lowered.CallRefSound noGraph rc (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
      ConsOk gs cs →
      Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) rf rc bn (boolExpr R.funs)
        (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) gs cs = some c' →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') c' = .Ok (.BoolV true) :=
    fun rf rc bn gs cs c' hRT hRC hcs hc' =>
      Inox.Lowered.lowerC_eval hO hLow hCS hDS hRT hRC hbl hFS hcs.1 hc' hcs.2.1 hcs.2.2
  have hLowF : ∀ q', lowerOk R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
        .Ok (.BoolV true) := by
    intro q' hlowC
    simp only [lowerOk] at hlowC
    split at hlowC
    · next c' hc' =>
      cases Inox.Lowered.exprEq_eq _ _ _ hlowC
      exact hLS q' (hLowC _ _ _ _ _ _ (Inox.Lowered.splitRf_sound hO hC.totalP hCS (fun _ => hDS)
        (hRfR _ _ _ _ _ rfl hEnv) hLow hTW hBxR)
        (Inox.Lowered.callRc_sound hO hC.totalP hTW (hIn _ (hRfR _)) hBxR) hInC hc')
    · cases hlowC
  have hLowQ : ∀ gs cs q', ConsOk gs cs → lowerConsW R r L (lowM R r L) gs cs q' = true → ∃ N : Int, ∀ m, N ≤ m →
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
        .Ok (.BoolV true) := by
    intro gs cs q' hcs hlowW
    have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
    have hBy : ∀ rft rfm, RfOk rfm →
        Inox.Lowered.RefTruthSound noGraph (rft (L.sig R)) (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        lowerConsWBy rft rfm R L (lowM R r L) gs cs q' = true →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
      intro rft rfm hrfm hrft hlowC
      simp only [lowerConsWBy] at hlowC
      split at hlowC
      · next c' hc' =>
        refine hLS q' (weakOk_true hO (fun g hs => ?_) 4 c' _ hlowC
          (hLowC _ _ _ _ _ _ (Inox.Lowered.splitRf_sound hO hC.totalP hCS (fun _ => hDS)
            hrft hLow hTW hBxR)
            (Inox.Lowered.callRc_sound hO hC.totalP hTW (hIn _ hrfm) hBxR) hcs hc'))
        obtain ⟨⟨g0, k, T⟩, hf⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨_, hTG g g0 k T hf, fun v => ⟨_, rfl⟩⟩
      · cases hlowC
    simp only [lowerConsW, Bool.or_eq_true] at hlowW
    rcases hlowW with h | h
    · exact hBy _ _ (hRfR _) (hRfR _ _ _ _ _ rfl hEnv) h
    · refine hBy _ _ (fun Γ B env env' h1 h2 => refTruthSound_or ?_ (hRfR _ Γ B env env' h1 h2))
        (refTruthSound_or ?_ (hRfR _ _ _ _ _ rfl hEnv)) h
      · exact refTruthSoundG_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
            hPS
            (guardUp_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
              (upOk_sub hUp (M' := lowM R r L) fun m hm => by
                unfold lowM at hm
                rw [← hLp0] at hm
                exact (List.mem_filter.mp hm).1)
              (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
                (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
              (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
            h1 h2
      · exact refTruthSoundGD_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
            hPS
            (fun bad => guardUpD_link hO hnq hTW hCC.1 hTQ (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
              (upOk_sub hUp (M' := lowM R r L) fun m hm => by
                unfold lowM at hm
                rw [← hLp0] at hm
                exact (List.mem_filter.mp hm).1)
              (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
                (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
              (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl
              (E0 := bs) (W := L.witBs O R bs)
              (fun g g0 k T δ h0 hf => by rw [← hinBs]; exact typingD_graph htysA h0 hf)
              (fun z hz => by
                obtain ⟨⟨z', T0⟩, hm, rfl⟩ := List.mem_map.mp hz
                obtain ⟨T1, hT1, -⟩ := lookup_of_mem hm
                obtain ⟨v, hv, -⟩ := hVO _ _ hT1
                rw [lookup_app_ok hv, hv]) bad)
            rfl rfl hEnv
  have hLowW : ∀ q', lowerOkW R r L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
        .Ok (.BoolV true) := fun q' h => hLowQ _ _ q' hInC h
  -- a quantifier that holds, anywhere in a proposition of the input
  have hLowE : ∀ e q', lowerQuant R r L (lowM R r L) e q' = true →
      (∃ fuel, ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true) →
      ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
    intro e q' h he
    simp only [lowerQuant, Bool.and_eq_true] at h
    obtain ⟨hs, h⟩ := h
    refine hLowQ [] [e] q' ⟨?_, ?_, ?_⟩ h
    · intro c hc e' he'
      simp only [List.head?_cons, Option.mem_some_iff] at hc
      subst hc
      rcases he' with rfl | ⟨es, rfl, -⟩
      · exact ⟨fun _ _ h => (by subst h; simp at hs), fun _ _ _ h => (by subst h; simp at hs)⟩
      · simp at hs
    · intro c hc
      simp only [List.head?_cons, Option.mem_some_iff] at hc
      exact hc ▸ he
    · simp
  -- a witness of a parameter of closed type of a negated quantifier is a value of that type, and is
  -- lowered to the variable of the query that witnesses it
  have hWit : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
        (.Env [] bsX) (linkCT O cd R L) →
      (∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
        WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω (linkCT O cd R L)
          (witInst (L.sig R) (exDK (L.witDK R) e))) → ∀ y T, (y, T) ∈ L.wkeys R → adtWitOk R L y = true → closedIn 100 [] T = true →
      ∃ v, (y, v) ∈ AW0 ∧ O.has_type R.program (.Env [] []) v T = true ∧
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.witCtx R y T)
          (.Env [] (append_env [.Binding y v] bs)) (.Env [] bsX) (linkCT O cd R L) := by
    intro bsX hEnvX hWX y T hyw hadt hcl
    simp only [adtWitOk, List.any_eq_true] at hadt
    obtain ⟨q1, hq1, e1, he1, hqy⟩ := hadt
    obtain ⟨N1, hN1⟩ := hFin _ hq1
    obtain ⟨ps, body, rfl, hF1⟩ := conjNegs_false hN1 he1
    obtain ⟨hp1, -⟩ := witness_spec hO (forall_false hO hF1)
    simp only [List.any_eq_true, beq_iff_eq] at hqy
    obtain ⟨⟨y', Tk⟩, hm, hy'⟩ := hqy
    simp only at hy'
    subst hy'
    obtain ⟨v, hv, T0, E0, hk, -⟩ :=
      witness_of_keys hO hTW (L.wits R) L.ω hp1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
    have hex1 : Expr.Forall ps body ∈ Link.exs R :=
      mem_exs hq1 (conjNegs_topEx he1)
    have hpw : (y', v) ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) (.Forall ps body) := by
      simp only [witsC, wits, ← List.append_assoc]
      exact List.mem_append_left _ hv
    have hTe : ∀ U, (y', U) ∈ L.wkeys R → U = T := fun U hU => by
      have h1 := lookup_nodup hnd' hU
      rw [lookup_nodup hnd' hyw] at h1
      exact (Option.some.inj h1).symm
    have hTb : T = witKeyTy (baseTy T0) := by
      refine (hTe _ (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, ?_⟩)).symm
      simp only [witKeysC, witKeys, ← List.append_assoc]
      exact List.mem_append_left _ hk
    obtain ⟨U, hU, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ _ rfl
      (fun _ _ _ h1 h2 _ _ _ => wits_ek_poly (.inl rfl) hex1 h1 h2) _ hpw
    obtain rfl := hTe U (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, hU⟩)
    have hvT : O.has_type R.program (.Env [] []) v U = true := by
      rcases hw with h | ⟨s, tps, E, -, -, ht, hE⟩ | ⟨-, vars, ht⟩ | ⟨_, hk⟩ | ⟨-, vars, ht⟩
      · exact witV_has_type hO hTW h
      · obtain ⟨tys, vars⟩ := E
        obtain rfl : tys = [] := hE (.inl fun _ _ _ h => by cases h)
        exact has_type_closed hO hTW hcl ht
      · exact has_type_closed hO hTW hcl ht
      · exact collV_has_type hO hTW hk
      · exact has_type_closed hO hTW hcl ht
    have hTT : baseTy U = U := by
      rw [hTb]; unfold witKeyTy
      split
      · exact baseTy_witTy _
      · exact baseTy_baseTy _
    refine ⟨v, List.mem_flatMap.mpr ⟨_, hex1, hpw⟩, hvT, envOk_wctxK hO hTW hCgW
      (fun s tps i vars v hd hcl ht =>
      has_cd_mono CodeTyE.codeTy (fun _ h => h) (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1)
      (ps := [.Param y' U]) (vs := [v]) (bs := [.Binding y' v]) (E := .Env [] []) rfl hEnvX
      (params_have_types_single hTW hvT) (by simp [param_ids, bind_all])
      (fun p1 hp1' => by rw [named_single hp1']; exact (hWX _ hex1 _ hpw).mono fun _ _ _ h => witDK_inst (e := .Forall _ _) h)
      fun x V z k hx hwv => ?_⟩
    simp only [List.mem_singleton, Param.Param.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain rfl : x = z := by simpa [List.lookup] using (witVar_cases hwv).1
    rw [hTT]
    have hlk := lookup_nodup hnd' hyw
    exact ⟨fun _ => hlk, .of hlk⟩
  -- and so the typing symbols of the types of the paths of witnesses hold of these, which the graph
  -- reads where the types mention them
  have hWA : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
        (.Env [] bsX) (linkCT O cd R L) →
      (∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
        WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω (linkCT O cd R L)
          (witInst (L.sig R) (exDK (L.witDK R) e))) →
      ∀ g e, witTypedAsm R L g e = true → ∃ N : Int, ∀ m, N ≤ m →
        feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX)
          (.FunctionInvocation g [] [e]) = .Ok true := by
    intro bsX hEnvX hWX g e hwa
    have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
    obtain ⟨y, T1, hyw, hadt, hcl1, hpa⟩ := witTypedAsm_spec hwa
    obtain ⟨v, hvA, hv1, hEnvW⟩ := hWit bsX hEnvX hWX y T1 hyw hadt hcl1
    have hVW : ∀ E : List Binding, lookup_var E y = .Ok v →
        ∀ x T0, (R.only y T1).vars.lookup x = some T0 → ∃ v, lookup_var E x = .Ok v ∧
          O.has_type R.program (.Env [] E) v ((R.only y T1).tyOf x T0) = true := by
      intro E hE x T0 hxT
      obtain ⟨rfl, rfl⟩ : x = y ∧ T0 = T1 := by
        simp only [InputRead.only, List.lookup] at hxT
        split at hxT
        · next h => exact ⟨by simpa using h, by simpa using hxT.symm⟩
        · cases hxT
      exact ⟨v, hE, has_type_open (E := E) hTW hcl1 hv1⟩
    rcases hpa with hpa | ⟨hyv, hpa⟩
    · obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
      obtain ⟨-, u, hu, hut⟩ := pathTy_eval (R := R.only y T1)
        (bs := append_env [.Binding y v] bs) hO hTW (hVW _ (lookup_single_append _ _ _)) 1000 p T hpT
      obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
        (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
      exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
        (hev m (by omega)) ((vk_of_symKind hkk
          ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
    · obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT⟩ := depTypedIn_spec hpa
      have hyE : lookup_var (bs ++ L.witBs O R bs) y = .Ok v := by
        rw [lookup_bound_append hbs fun h => ?_]
        · exact lookup_witBs (hAW0sub.nodup hnd') hvA
        · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp h
          obtain ⟨_, hb, -⟩ := lookup_of_mem hm
          rw [hb] at hyv; cases hyv
      obtain ⟨u, hu, hut⟩ := depTy_eval (R := R.only y T1) (bs := append_env [.Binding y v] bs) hO hTW
        (hVW _ (lookup_single_append _ _ _)) 1000 p T δ hpT
      obtain ⟨u2, hu2, hut2⟩ := depTy_eval (R := R.only y T1) (bs := bs ++ L.witBs O R bs) hO hTW
        (hVW _ hyE) 1000 p T δ hpT
      obtain rfl : u = u2 := by
        have h1 := hu ⟨fun _ _ _ => none, fun _ _ => none⟩ noGraph inferInstance 0
        have h2 := hu2 ⟨fun _ _ _ => none, fun _ _ => none⟩ noGraph inferInstance 0
        rw [pathOn_eval (xs := [y]) (bs := bs ++ L.witBs O R bs) (fun x hx => by
          cases List.mem_singleton.mp hx
          rw [hyE]; exact lookup_single_append _ _ _) p (depTy_pathOn 1000 p T δ hpT)] at h1
        exact Result.Ok.inj (h1.symm.trans h2)
      obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
        (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
      have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
      rw [hinBs, ← typingGB_open] at hG
      exact ⟨max (max 0 B') 1, fun m hm => typingGB_call hG (by omega)
        (hev m (by omega)) ((vk_of_symKind hkk
          ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut2, vk_all h.2⟩)⟩
  -- the assumptions of the typings of the variables hold
  exact ⟨Nt0, Np0, hK, hq', hNt0, hNp0, hNt, hLS, hLow, hCS, hBxR, hbl, hFS, hX, hDS, hRfR, hIn, hInC, hLowC, hLowF, hLowQ, hLowW, hLowE, hWit, hWA⟩

set_option maxHeartbeats 8000000 in
/-- The part of the proof of `input_link_model_base_core` that proves the assumptions of the typings and the guards of a proposition of the query. -/
theorem linkModel_keyD {O : Oracle} {r : TermSteps} {R : InputRead} {L0 : Link} {vs : List Value} {bs : List Binding} {L : Link} {bs' : List Binding} {q' : Expr} {Nt0 : ℤ} {Np0 : ℤ} :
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
    let g : Semantics.Id → Value :=
      queryVal O cd R r L bs AW AWg WD
    let RfOk : (LSig → (Semantics.Id → Option (Expr × LK)) → List Param → Expr → List Semantics.Id → Option Expr) →   Prop :=
      fun rfm =>
        ∀ (Γ : Semantics.Id → Option (Expr × LK)) (B : ℤ) (env env' : Env),
          env_types env = [] →
            EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env'
                (linkCT O cd R L) →
              RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    let ConsOk : List Expr → List Expr → Prop :=
      fun gs cs =>
        (∀ c ∈ cs.head?,
            ∀ (e : Expr), (e = c ∨ ∃ es, c = Expr.PropAnd es ∧ e ∈ es) → NegIn (Link.exs R) e) ∧
          (∀ c ∈ cs.head?,
              ∃ fuel,
                ftruthA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) c =
                  Result.Ok true) ∧
            ∀ p ∈ gs ++ cs.tail,
              ∃ fuel,
                fevalA (asmC noGraph O R.program) noGraph O R.program fuel (Env.Env [] bs) p =
                  Result.Ok (Value.BoolV true)
    LinkModelCtx3 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q' Nt0 Np0 RfOk ConsOk →
    LinkModelCtx4 O r R L0 vs bs cd L AW0 AW AWg WD gS g bs' q' Nt0 Np0 RfOk ConsOk := by
  intro cd AW0 AW AWg WD gS g RfOk ConsOk hK
  obtain ⟨hO, hEC, hRsp, hty, hsrc, _, hplain, hlink, htyped, hft, hself, hfnT, hinst, hit, _, _, hTW, hTQ, hWI, hSolIn, hq0, hbs, hsol, hvsO, hff, hCC, hvsE, hvsC, hvsT, hvsI0, hvsI, hvs, hvsN, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLρ, hLfnT, hLap, hLlm, hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem, hinBs, hnq, this, hLdw, hLkd, hLkf, hVO, hlinkL, hwac, hgtc, hlmc, hfpc, hcsc, hmgc, hwl, hwk, hnd, hυ, hψr, hψ, hdm, hfk, hσ, hκ, hctors, hρ, hvars, hfuns, hq, hprim, hdl, hfree, hrm, hrmF, htyp, htdc, hgnd, hgk, hSwF, hBI, hD, hIH0, hIH, hRH, hTr, hF, hFb, hC, hAB, hEqS, hKp, hU, hlc, hlcc, hlfc, hGsome, hAnsL, hAnsN, htysA, htys, hgfnd, hnfnd, huknd, hownF, hgfφ, hgfe, hgfs, hGf, hGn, hGe, hApp, hAppS, hAppsT, hAnsT, hGfsT, hArgsT, hCodesT, hConstsT, hCgW, htf, htfe, hinvs, hGtyp, hTFt, hUp, hQty, hUc, hSrcL, hInl0, hInl⟩ := hK.toLinkModelCtxR.toLinkModelCtx1.toLinkModelCtx0
  obtain ⟨-, hg, hDH, hpd, hbs', hl', hfkT, hvC, hEnv, hEnvO, hUnI, hUnG, hUnGS, hDc0, hUn, hUnT, hUnTy, hGF, hGFs0, hAppSem, hGFs, hTI, hlrc, hLams, hLift, hLamG, hLam', hLam, hLamC, hSb, hfacts', hFin, hRCw, hAW0adt, hAW0sub, hAWsub, hnd', hAW0, hAWadt, hwkN, hgkF, hAWnd, hAWty, hAW0has, hAWnone, hgnd', hAWgsub, hAWgnd, hAWgty, hAWgnone, hwg, hgwN, hAWw, hlen, hvs', hg2, hRef, hPS, hMerge, hSrc, hBase, hIL, hILA, hRCA, hILF, hvsT', hbodies, hSafe, hsrc', hfo, hDisp, hFailS, hW⟩ := hK.toLinkModelCtxR.toLinkModelCtx1
  obtain ⟨-, hwpre, hAWv, hAWd, hInst, hTV, hUnR, hSim, hAWi, hLVal, hLV, hLVF, hCs, hσX, hσ, hCanX, hSide⟩ := hK.toLinkModelCtxR
  obtain ⟨-, hq', hNt0, hNp0, hNt, hLS, hLow, hCS, hBxR, hbl, hFS, hX, hDS, hRfR, hIn, hInC, hLowC, hLowF, hLowQ, hLowW, hLowE, hWit, hWA⟩ := id hK
  have hAsm : ∀ a, typedAsm R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) a = true → ∃ N : Int, ∀ m, N ≤ m →
      feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') a =
        .Ok true := by
    intro a ha
    have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
    -- the values of the variables of the input, of their types
    have hTy : ∀ x T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
        (closedIn 100 [] (R.tyOf x T) = true →
          O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true) := by
      intro x T hxT
      obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
          O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
          isFnTy T = false) ∨
            (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
              isFnTy T = true))
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsC) x (R.tyOf x T)
        (by rw [lookup_map_snd, hxT]; rfl)
      refine ⟨w, hw1, fun hcl => ?_⟩
      rcases hw2 with ⟨-, h, -⟩ | ⟨h, -⟩ <;>
        (unfold tyEnv at h; rw [ite_eq_left hcl] at h; exact h)
    rcases typedAsm_spec ha with ⟨g, q, rfl, hqg⟩ | ⟨g, e, rfl, hpa | hwa | hda⟩ |
      ⟨x, T, hxT, hcl, hun⟩ | hset
    · -- the typing symbol of a variable, called at its lowering
      obtain ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, hty⟩ : ∃ x T T' k k' g0,
          R.vars.lookup x = some T ∧ L.ctx R x = some (.Variable q, k) ∧
          L.tys.find? (·.1 == g) = some (g0, k', T') ∧ symKind k' k = true ∧
          L.fnKindOk R T' k = true ∧ ∀ w, lookup_var bs x = .Ok w →
            O.has_type R.program (Env.Env [] []) w T' = true := by
        have hTa : ∀ {x T T'}, R.vars.lookup x = some T →
            (tyAlpha T' (R.tyOf x T) = true ∨ widerFnTy R T' (R.tyOf x T) = true) →
            closedIn 100 [] (R.tyOf x T) = true → ∀ w, lookup_var bs x = .Ok w →
            O.has_type R.program (Env.Env [] []) w T' = true := fun hxT hal hcl w hw => by
          obtain ⟨w', hw', hty⟩ := hTy _ _ hxT
          cases hw.symm.trans hw'
          rcases hal with hal | hw
          · exact (tyAlpha_has_type hTW hal [] w).trans (hty hcl)
          · exact typed_of_widerFn hO hTW hw (hty hcl)
        rcases hqg with hqg | hfa
        · rcases hqg.imp_left typedVars_spec with
            (⟨x, T, T', k, k', g0, hxT, -, hcl, hctx, hkk, hf, hal, hkT⟩ | hfa) | hfa
          · exact ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, hTa hxT (.inl hal) hcl⟩
          all_goals
            obtain ⟨x, T, T', k, k', g0, hxT, -, hcl, hctx, hkk, hf, hal, hkT⟩ := fnTypedAsm_spec hfa
            exact ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, hTa hxT hal hcl⟩
        · -- the refinements of the type are constraints of the input, which hold
          obtain ⟨x, T, T', T1, k, k', g0, hxT, hcl, hctx, hkk, hf, hr, hcl1, hkT⟩ :=
            refTypedAsm_spec hfa
          refine ⟨x, T, T', k, k', g0, hxT, hctx, hf, hkk, hkT, fun w hw => ?_⟩
          obtain ⟨w', hw', hty⟩ := hTy _ _ hxT
          cases hw.symm.trans hw'
          have h0 : O.has_type R.program (Env.Env [] bs) w (R.tyOf x T) = true := by
            have := hTW.respecting _ _ (sq_has_type_closed (P := R.program) (v := w) (tys := [])
              (E := []) (E' := bs) hcl)
            simp only [Oracle.answer] at this
            rw [← this]; exact hty hcl
          have h1 := refinedTy_has_type hO hTW (fun c hc => by
            obtain ⟨e0, he0, hc⟩ := List.mem_flatMap.mp hc
            obtain ⟨n1, hn1⟩ := hsol e0 he0
            obtain ⟨m, -, hm⟩ := conjs_holds hO hTW 1000 e0 hn1 c hc
            exact ⟨m, hm⟩) hw h0 hr
          exact (tyAlpha_has_type hTW (refinedTy_alpha hr) [] w).trans
            (has_type_closedC hTW hcl1 h1)
      obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
      have hty0 : O.has_type R.program (Env.Env [] []) v0 T' = true := hty v0 hv0
      refine ⟨1, fun m hm => typingSym_call hTG hf (by omega) (hfe m (by omega))
        ((vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hty0 hvk)).imp fun _ h => ⟨h.1, v0, hty0, h.2⟩)⟩
    · -- the typing symbol of the type of a path of the input, called at its lowering
      obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
      obtain ⟨-, u, hu, hut⟩ := pathTy_eval hO hTW hVO 1000 p T hpT
      obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
        (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
      exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
        (hev m (by omega)) ((vk_of_symKind hkk
          ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
    · -- the typing symbol of the type of a path of a witness, called at its lowering
      exact hWA bs' hEnv hW g e hwa
    · -- the typing symbol of the type of a path of the input that mentions variables, which the
      -- graph reads at their values
      obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT, hsc⟩ := depTypedAsm_spec hda
      obtain ⟨u, hu, hut⟩ := depTy_eval hO hTW hVO 1000 p T δ hpT
      obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) 0
        (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv rfl 0 (le_refl _) _ (hu _ _ inferInstance 0)
      have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
      rw [hinBs, ← typingGB_open] at hG
      have hut' : O.has_type R.program (.Env [] (depEnv O R (bs ++ L.witBs O R bs) δ)) u T = true := by
        rw [Inox.TypedTerms.has_type_agree hTW (depEnv_append hsc fun x hx => ?_)]
        · exact hut
        · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hx
          obtain ⟨T0, hb, -⟩ := lookup_of_mem hm
          obtain ⟨v, hv, -⟩ := hVO _ _ hb
          exact ⟨v, hv⟩
      exact ⟨max (max 0 B') 1, fun m hm => typingGB_call hG (by omega)
        (hev m (by omega)) ((vk_of_symKind hkk
          ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut', vk_all h.2⟩)⟩
    · -- the unfolded typing of a variable
      obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
      have hty1 : O.has_type R.program (Env.Env [] []) v0 (R.tyOf x T) = true := hty hcl
      refine unfTypingOk_holds hO hTW (codesAtTy_link hO hTW) (fun _ => rfl) hTG hRH hBI hIH0 hEnv (fun hl B bs env' hE fuel v hv => ?_) codesT_plain hC.noEq (fun hS => hTFt hS _) (tv := fun _ => false) (fun _ h => by cases h)
        (by rw [show L.parts = L0.parts by rcases hLL with rfl | rfl <;> rfl]
            exact fun d hd => ⟨(hWI bs hbs).2.1 d hd, ⟨hC.ctorInj, hC.noEq, LSig.keysInfIn_cmap hC.wrapInf, codesT_plain, oneCode_link hCC⟩,
              _, oneCode_own hCC, hEnvO⟩)
        40 _ _ none a hun v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) hty1
        (fun _ _ h => by cases h)
      obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat hl _ _ _ hE rfl
        fuel (Int.self_le_toNat fuel) _ hv
      exact ⟨h1, v', h2, B', h3⟩
    · -- the unfolded typing of a variable of a set of integers
      obtain ⟨q, B0, B1, e, rest, b, x, T, U, rfl, hne, hΓe, hΓr, hpe, hpr, hwe, hwr, hlce, -,
        ⟨e0, hfe0⟩, ⟨e1, r1, hfr⟩, hxT, hU, hUi, hctx, hcs⟩ := setTypingAsm_spec hset
      obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
      have hty1 : O.has_type R.program (Env.Env [] []) v0 (.SetType U) = true := by
        rw [← hU]
        exact hty (closed_tyOf hft hxT (by rw [hU]; rfl) (by rw [hU]; simp))
      obtain ⟨Bv, xs, rfl, hBv, hxs, fd, hfd⟩ := (Inox.Lowered.has_type_set hO hTW).mp hty1
      obtain ⟨v1, hv1, -, v', hvk, hfq⟩ := hEnv x _ _ hctx
      simp only [env_vars] at hv1
      rw [hv0] at hv1
      cases hv1
      have hvk' := Inox.Lowered.vk_all hvk
      cases v'
      case SetV Bq xs' =>
        obtain ⟨is0, isq, rfl, rfl, hisq⟩ := pm_int hvk'
        have hnd : is0.Nodup := by
          rw [distinct_ints hO fd is0] at hfd
          simpa using hfd
        have hsd : sdInts bs x = is0 := sdInts_eq hv0 hnd
        have hVar : ∀ m y, fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs')
            (.Variable y) = lookup_var bs' y := fun _ _ => by rw [fevalA]; rfl
        have hq : lookup_var bs' q = .Ok (.SetV Bq (isq.map .IntV)) := by
          rw [← hVar 0 q]; exact hfq 0 (le_refl _)
        by_cases h0 : is0 = []
        · refine ⟨0, fun m _ => setAsm_eval hO hq (fun h => absurd ?_ h)⟩
          exact List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
            have := (hisq k).mpr hk; simp [h0] at this
        obtain ⟨i0, is, rfl⟩ : ∃ i0 is, is0 = i0 :: is := by
          cases is0 with
          | nil => exact absurd rfl h0
          | cons i0 is => exact ⟨i0, is, rfl⟩
        have hle : lookup_var bs' e = .Ok (.IntV i0) := by
          rw [hl' e (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓe, rfl⟩)]
          simp [g, queryVal, hpe, hAWnone e hwe, hwe, hΓe, hlce, sdElem_some hfe0 hsd,
            swVal_none (hSwF e _ (Inox.Lowered.mem_of_lookup hΓe) hpe hwe (.inr (.inr (.inr
              (sd_any_of_find hfe0 fun h => by
                simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢; exact .inl h)))))]
        have hlr : lookup_var bs' rest = .Ok (.SetV .IntegerType (is.map .IntV)) := by
          rw [hl' rest (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓr, rfl⟩)]
          simp [g, queryVal, hpr, hAWnone rest hwr, hwr, hΓr, sdRest_some hfr hsd,
            swVal_none (hSwF rest _ (Inox.Lowered.mem_of_lookup hΓr) hpr hwr (.inr (.inr (.inr
              (sd_any_of_find hfr fun h => by
                simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢; exact .inr h)))))]
        -- the conjuncts of the body hold
        have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
            feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
              (Env.Env [] bs') c = .Ok true := by
          intro c hc
          rcases hcs c hc with hrt | ⟨g', g0, rfl, hfg⟩
          · -- the predicate of a refinement of the type of the elements, at the element
            have htu : O.has_type R.program (Env.Env [] []) (.IntV i0) U = true :=
              hxs _ List.mem_cons_self
            unfold refTypingAt at hrt
            obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
            obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH (ok := fun _ => true) 100 U htu
              (fun _ _ => rfl) r0 hr0
            obtain ⟨hh, w', rw', B'', -, hm⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
              hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) f0.toNat
              ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _
              (envOk_letIn (B := 0) (Γ := fun _ => none) (env := Env.Env [] []) (x := r0.1)
                (fun _ _ _ h => by cases h) (.int i0) ⟨⟨_, rfl⟩, rfl⟩
                (fun f _ => by rw [hVar]; exact hle)) rfl f0
              (Int.self_le_toNat f0) _ hf0
            have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
              subst h
              cases Inox.Lowered.has_primLike rfl hh
            rw [holds_true hnp hw] at rw'
            rw [vk_primLike_eq rfl rw'] at hm
            exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
          · -- the typing symbol of the type of the set, at the rest
            have hmemis : ∀ i ∈ is, Value.IntV i ∈ (i0 :: is).map Value.IntV := fun i hi => by
              simp [hi]
            have hdis : distinct_values O R.program 0 (is.map .IntV) = .Ok true := by
              rw [distinct_ints hO 0 is]
              simpa using (List.nodup_cons.mp hnd).2
            have hrt : O.has_type R.program (Env.Env [] []) (.SetV Bv (is.map .IntV)) (.SetType U) = true := by
              refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl, hBv, fun w hw => ?_, 0, hdis⟩
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
              exact hxs _ (hmemis i hi)
            refine ⟨1, fun m hm => typingSym_call hTG hfg (by omega) (by rw [hVar]; exact hlr)
              ⟨_, Inox.Lowered.like_refl _, _, hrt, show VK (L.sig R).cmap _ (.mset (some .IntegerType) .int)
                (.SetV Bv (is.map .IntV)) (.SetV .IntegerType (is.map .IntV)) (linkCT O cd R L) from
                  pm_int_refl is⟩⟩
        obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => feval_boolA
          (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') c = .Ok true) (conjsOf b) hconj
        refine ⟨max N 0, fun m hm => setAsm_eval hO hq fun _ => ⟨i0, is, fun k => by rw [← hisq]; simp, hle, hlr, ?_⟩⟩
        by_cases hA : ∃ cs, b = .And cs
        · obtain ⟨cs, rfl⟩ := hA
          rw [fevalA]
          exact feval_andA_true fun c hc => hN c hc m (by omega)
        · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
            m (by omega))
      all_goals exact (hvk' : False).elim
  -- an expression of the query that a constraint entails
  -- the guards of quantifiers that are the typings of their parameters
  -- the Booleans of the query that the link makes true
  have hTV : ∀ y, trueVar R r L y = true → lookup_var bs' y = .Ok (.BoolV true) := by
    intro y hy
    simp only [trueVar, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at hy
    obtain ⟨⟨⟨⟨⟨hΓ, hpre⟩, hwk⟩, htv⟩, hsw⟩, hneg⟩ := hy
    replace hΓ : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y =
        some .BooleanType := by
      revert hΓ
      generalize (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = o
      intro h; split at h <;> first | rfl | cases h
    have hmem : y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩
    have hAW : AW.lookup y = none := by
      cases h : AW.lookup y with
      | none => rfl
      | some v =>
        obtain ⟨T, hT, -⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup h)
        exact absurd hwk (lookup_ne_none_of_mem hT)
    have hWD : WD y = none := by simp [WD, truthVal, Link.truth, htv]
    rw [hl' y hmem]
    simp only [g, queryVal, hpre, hAW, hwk, hΓ, hWD, Option.getD_none, hneg, Bool.not_false,
      swVal_none hsw]
  -- the parts of the sets of witnesses that `L.sw` names: the first element and the set itself
  have hSWX : ∀ bsX, (∀ y v, lookup_var bs' y = .Ok v → lookup_var bsX y = .Ok v) →
      SwAt (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) L (L.wkeys R)
        (fun z => (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z))
        (.Env [] bsX) := by
    intro bsX hX
    have hlk : ∀ z, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) = true →
        ∃ Tz, (z, Tz) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query ∧
          lookup_var bsX z = .Ok (g z) := by
      intro z hz
      obtain ⟨⟨z', Tz⟩, hm, hz'⟩ := List.any_eq_true.mp hz
      simp only [beq_iff_eq] at hz'
      subst hz'
      exact ⟨Tz, hm, hX _ _ (hl' _ (List.mem_map.mpr ⟨_, hm, rfl⟩))⟩
    refine ⟨?_, ?_⟩
    · intro y U e rest hmem hqy hqe hqr hne hpe hpr hwe hwr B xs hyv
      -- what the link says of a part
      have hpart : ∀ z Tz, (z, Tz) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query →
          L.pre z = none → (L.wkeys R).lookup z = none → (z = e ∨ z = rest) →
          L.swVarOk (dataOf r) (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) z Tz
            = true := by
        intro z Tz hm hp hw hz
        have hc := hvars _ hm
        simp only [hp, hw] at hc
        have hsp : L.swPart z = true := List.any_eq_true.mpr ⟨_, hmem, by rcases hz with rfl | rfl <;> simp⟩
        simp only [hsp, ↓reduceIte] at hc
        exact hc
      obtain ⟨Te, hme, hle⟩ := hlk e hqe
      obtain ⟨Tr, hmr, hlr⟩ := hlk rest hqr
      obtain ⟨Ty', hmy, hly⟩ := hlk y hqy
      obtain ⟨hfe, hpy, hwy, -, A, hyA, hA, -⟩ := swVarOk_spec (hpart e Te hme hpe hwe (.inl rfl)) hmem (.inl rfl)
      obtain ⟨hfr, -⟩ := swVarOk_spec (hpart rest Tr hmr hpr hwr (.inr rfl)) hmem (.inr rfl)
      obtain ⟨-, -, hEq, -⟩ := hA rfl
      have hgy : g y = witQ cd R r L AW y := queryVal_witQ hpy hwy
      have hge : g e = _ :=
        queryVal_swVal hpe (hAWnone e hwe) hwe (by simp [swVal, hfe, hwy]; rfl)
      have hgr : g rest = witQ cd R r L AW y :=
        queryVal_swVal hpr (hAWnone rest hwr) hwr (by simp [swVal, hfr, hwy, Ne.symm hne])
      simp only [env_vars] at hyv ⊢
      have hgyv : g y = .SetV B xs := by
        rw [hly] at hyv; exact Result.Ok.inj hyv
      refine ⟨by rw [hlr, hgr, ← hgy, hgyv], fun x xs' hxs => by rw [hle, hge, ← hgy, hgyv, hxs], ?_⟩
      intro B0 B1 b hb
      have hHy : HasV (dataOf r) (g y) (.SetType A) := forall₂_mapP_mem g hvs' _ (Inox.Lowered.mem_of_lookup hyA)
      rw [hgyv] at hHy
      obtain ⟨B', xs'', hEqv, -, -, hxsH⟩ := hasV_set hHy
      cases hEqv
      have hDo : DataOk (dataOf r) := by
        have hsrc2 := hsrc
        simp only [sourceCheck, Bool.and_eq_true] at hsrc2
        exact dataOk_of_check hsrc2.1.1.1.1
      have hK := fun m => keyEq_hasV (O := O) (P := linkProgram R r L0) hO hDo (progData_programWithR _ _ _ _ _)
        (eqTy_of_check hDo hEq) m
      have hq : ∀ m, fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (.Env [] bsX)
          (.Variable y) = .Ok (.SetV B xs) := fun m => by rw [fevalA]; exact hyv
      by_cases h0 : xs = []
      · exact ⟨0, fun m _ => setUnfold_eval_self hO (hK m) (hq m) hxsH (fun h => absurd h0 h)⟩
      · obtain ⟨N, hN⟩ := hb h0
        obtain ⟨x0, xs0, rfl⟩ := List.exists_cons_of_ne_nil h0
        refine ⟨N, fun m hm => setUnfold_eval_self hO (hK m) (hq m) hxsH fun _ =>
          ⟨x0, B, .head _, ?_, ?_, hN m hm⟩⟩
        · rw [hle, hge, ← hgy, hgyv]
        · rw [hlr, hgr, ← hgy, hgyv]
    · intro y U e rest hmem hqy hqr hne hpr hwr B xs hyv
      -- what the link says of a part
      have hpart : ∀ z Tz, (z, Tz) ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query →
          L.pre z = none → (L.wkeys R).lookup z = none → (z = e ∨ z = rest) →
          L.swVarOk (dataOf r) (L.wkeys R) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) z Tz
            = true := by
        intro z Tz hm hp hw hz
        have hc := hvars _ hm
        simp only [hp, hw] at hc
        have hsp : L.swPart z = true := List.any_eq_true.mpr ⟨_, hmem, by rcases hz with rfl | rfl <;> simp⟩
        simp only [hsp, ↓reduceIte] at hc
        exact hc
      obtain ⟨Tr, hmr, hlr⟩ := hlk rest hqr
      obtain ⟨Ty', hmy, hly⟩ := hlk y hqy
      obtain ⟨hfr, hpy, hwy, -, A, hyA, -, hA⟩ := swVarOk_spec (hpart rest Tr hmr hpr hwr (.inr rfl)) hmem (.inr rfl)
      obtain ⟨-, -, hEq⟩ := hA (Ne.symm hne)
      have hgy : g y = witQ cd R r L AW y := queryVal_witQ hpy hwy
      have hgr : g rest = witQ cd R r L AW y :=
        queryVal_swVal hpr (hAWnone rest hwr) hwr (by simp [swVal, hfr, hwy, Ne.symm hne])
      simp only [env_vars] at hyv ⊢
      have hgyv : g y = .SetV B xs := by
        rw [hly] at hyv; exact Result.Ok.inj hyv
      refine ⟨by rw [hlr, hgr, ← hgy, hgyv], ?_⟩
      intro B0 b hb
      have hHy : HasV (dataOf r) (g y) (.SetType A) := forall₂_mapP_mem g hvs' _ (Inox.Lowered.mem_of_lookup hyA)
      rw [hgyv] at hHy
      obtain ⟨B', xs'', hEqv, -, -, hxsH⟩ := hasV_set hHy
      cases hEqv
      have hDo : DataOk (dataOf r) := by
        have hsrc2 := hsrc
        simp only [sourceCheck, Bool.and_eq_true] at hsrc2
        exact dataOk_of_check hsrc2.1.1.1.1
      have hK := fun m => keyEq_hasV (O := O) (P := linkProgram R r L0) hO hDo (progData_programWithR _ _ _ _ _)
        (eqTy_of_check hDo hEq) m
      have hq : ∀ m, fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (.Env [] bsX)
          (.Variable y) = .Ok (.SetV B xs) := fun m => by rw [fevalA]; exact hyv
      by_cases h0 : xs = []
      · exact ⟨0, fun m _ => setUnfold_eval_plain hO (hK m) (hq m) hxsH (fun h => absurd h0 h)⟩
      · obtain ⟨N, hN⟩ := hb h0
        exact ⟨N, fun m hm => setUnfold_eval_plain hO (hK m) (hq m) hxsH fun _ => hN m hm⟩
  have hTk : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
        (.Env [] bsX) (linkCT O cd R L) → (∀ y v, lookup_var bs' y = .Ok v → lookup_var bsX y = .Ok v) → TypGuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
      R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) 0 (.Env [] bsX) (typGuards R r L) :=
    fun bsX hEnvX hX => typGuards_ok hO hTW (codesAtTy_link hO hTW) (fun _ => rfl)
      (tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys) hRH hBI hIH0
      (fun hl B bs env' hE fuel v hv => by
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) fuel.toNat hl _ _ _ hE rfl
          fuel (Int.self_le_toNat fuel) _ hv
        exact ⟨h1, v', h2, B', h3⟩) codesT_plain hC.noEq (fun hS => hTFt hS _)
      (hWA bsX hEnvX fun e he p hp => by
        obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
        exact ⟨v', hX _ _ h1, h2, h3⟩) (fun y hy => hX _ _ (hTV y hy)) (hSWX bsX hX)
  -- the operands of extensional equalities, memberships and inclusions
  have hOpX : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
        lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) →
      (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
        lookup_var bsX y = .Ok (g y)) → ∀ neg B (Γ : Id → Option (Expr × LK)) Δ vars a a' k f v, 0 ≤ f →
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (Env.Env [] vars) (Env.Env [] bsX)
        (linkCT O cd R L) → DeclV O R.program Δ vars →
      fkE (L.sig R) R L all neg (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Γ Δ a a' k = true →
      feval noGraph O R.program f (Env.Env [] vars) a = .Ok v →
      ∃ v', RelO O R.program (kindTy R L) (relQ (L.qVal R) neg) (XRel O R L neg) k v v' ∧ ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bsX) a' = .Ok v' := by
    intro all bsX hga hlX neg B Γ Δ vars a a' k f v h0 hE hΔ hk hv
    exact fkE_rel hO hTW (PerLink.res (L := L)) (hCanX bsX hlX)
      (fun h hv => hSide.codeLeaf hO hTW (fun y hy => (hlX y hy).trans (hl' y hy).symm) h hv) (hσX all bsX hga hlX)
      (fun v hv hlc => by
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS (L.sig_tyOk0 R hO) f.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE rfl f (Int.self_le_toNat f) _ hv
        exact ⟨h1, v', h2, max f B', h3⟩) hE hΔ hk hv
  have hDecl : DeclV O R.program R.declTys bs := declV_input hO hTW hSolIn hbs
  have hNsQ : NoStuckAt (nsQ R) noGraph O R.program (Env.Env [] bs) := nsQ_ok hO hRsp hTW InterpsOk.noOpaque hself.2 hSolIn hbs
  have hFins := finals_hold hO hFin
  have hHoldF : ∀ q', (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
      (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
      R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L q')) = true →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
    intro q' hq'
    obtain ⟨q, hqf, hqq⟩ := List.any_eq_true.mp hq'
    obtain ⟨n', hn⟩ := hFins q hqf
    have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
    obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
      hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩
      (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
        (qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
          1000 q (lamSub L q')
      (max n' 0)
      (le_max_right _ _) hNt
      hqq hqN
    exact hLS q' ⟨_, hB'⟩
  -- the variables for the truth of quantifiers have the values of `truthVal`
  have hTv : ∀ y e c, L.truth R r y = some e → truthVal O R r L (Env.Env [] bs) y = some c →
      ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
        (Env.Env [] bs') (.Variable y) = .Ok (.BoolV c) := by
    intro y e c he hc m
    obtain ⟨hpre, hnw, hΓ, -⟩ := truth_spec he
    have hl := hl' y (List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
    have hsw := hSwF y _ (Inox.Lowered.mem_of_lookup hΓ) hpre hnw (.inr (.inr (.inl (by
      cases h : L.tv.lookup y with
      | none => simp [Link.truth, h] at he
      | some _ => rfl))))
    simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, WD, hc,
      Option.getD_some, swVal_none hsw] at hl
    rw [fevalA]
    simpa only [env_vars] using hl
  -- a Boolean variable that nothing gives a value is true
  have hFree : ∀ e, freeTrue R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true →
      ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
        (Env.Env [] bs') e = .Ok (.BoolV true) := by
    intro e h m
    unfold freeTrue at h
    split at h
    swap
    · cases h
    next y =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hpre, hnw⟩, hsw⟩, hyb⟩, htr⟩, hn⟩ := h
    have hΓ : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
      revert hyb
      cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
      | none => simp
      | some T => cases T <;> simp
    have hWy : WD y = none := by simp only [WD, truthVal, htr, Option.map_none]
    have hl := hl' y (List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
    simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hWy, Option.getD_none, hn,
      Bool.not_false, swVal_none hsw] at hl
    rw [fevalA]
    simpa only [env_vars] using hl
  -- a variable for the truth of a quantifier that holds or fails is true or false
  have hTvOf : ∀ e e' c, truthVarOf R r L e e' = true →
      (∃ n, ftruth noGraph O R.program n (Env.Env [] bs) e = .Ok c) →
      ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
        (Env.Env [] bs') e' = .Ok (.BoolV c) := by
    intro e e' c h he m
    unfold truthVarOf at h
    split at h
    · next y =>
      obtain ⟨e0, he0, hee⟩ := (Option.any_eq_true _ _).mp h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
      cases c
      · exact hTv y e _ he0 (truthVal_false hO he0 he) m
      · exact hTv y e _ he0 (truthVal_true hO he0 he) m
    · cases h
  -- a proposition lowered by the lowering of propositions that unfolds calls (`callLow`) holds
  -- or fails as the Boolean expression of the query that it is lowered to
  have hCallLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env b e e' (f : Int),
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
      callLow R r L Γ b e e' = true →
      ftruth noGraph O R.program f env e = .Ok b →
      ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m E' e' = .Ok (.BoolV b) := by
    intro E' B Γ env b e e' f hEo hc hf
    simp only [callLow, Link.predsOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hc
    obtain ⟨⟨hbh, hprs⟩, hl⟩ := hc
    replace hbh := boolLow_boolQ hbh
    rw [← hFb0] at hprs hbh
    have hValP : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
          (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
        Inox.Lowered.lowersCheck ((L.sig R).at []) 1000 Γ e e' k = true →
        feval noGraph O R.program fuel env e = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
      intro E' B Γ env e e' k fuel v hEo hlc hev
      obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
        hLamC hInl hRef hMerge hBase hPS fuel.toNat (Θ := []) ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
        _ env _ hEo (Inox.Lowered.tyOk_nil _ _) fuel (Int.self_le_toNat fuel) _ hev
      exact ⟨hh, v', rv, max fuel B', hm⟩
    have hok0 := qLow_okU (U := L.pqU R) (Ps := R.funs)
      (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
      (Itop := fun _ _ => True) (leaf := pqLeaf ((L.sig R).at [])) (Gq := fun _ _ => false) hO
      (fun p hp => (hprs p hp).1) hSb (fun _ _ => rfl)
      (fun p hp => by
        obtain ⟨e, he, hen⟩ := (hprs p hp).2
        rw [← beq_iff_eq.mp hen]
        exact hGe e he)
      (fun γ env env' hI b e e' hl f hf => by
        obtain ⟨B, hEo⟩ := hI.2
        have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
        exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS (Θ := []) hLw hEo (Inox.Lowered.tyOk_nil _ _) hf)
      (fun _ _ _ _ _ h => by simp at h) hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
    have hl0 := (low_inv_eq (L.pqLow0 R) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
      (linkCT O cd R L) fun _ _ => True) 1000 (false, Γ) b e e').trans hl
    obtain ⟨N, hN⟩ := PolLow.sound hO hok0 (γ := (false, Γ)) ⟨fun _ => trivial, B, hEo⟩ hl0 hf
    exact ⟨N, fun m hm => Inox.FMono.ftruth_bool (hN m hm) fun v hv => boolQ_bool hGe hbh hv⟩
  -- a constraint, or the negation of a quantifier, that holds entails an expression of the query
  have hHB : ∀ f0 : Int, ∀ e e', holdsCheck (L.sig R) (boolExpr R.funs) (nsQ R) R.sorted (qdOf R r L) (typGuards R r L)
        (keptPairs R L (linkProgram R r L0) L.sortPairs)
        (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') = true →
      ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
        .Ok true →
      ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') e' = .Ok (.BoolV true) := by
    intro f0 e e' hH he
    exact hLS e' (holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
      hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩
      (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
      (qdOf_wf hO (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
      1000 e (lamSub L e') (max f0 0) (le_max_right _ _) hNt hH he)
  -- the conditions that hold where the input does
  have hGuard : ∀ g', guardOk R r L g' = true → ∃ N : Int, ∀ m, N ≤ m →
      feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') g' = .Ok (.BoolV true) := by
    intro g' hg
    -- a guard that a typing or a final constraint entails
    unfold guardOk at hg
    rw [← hLp0] at hg
    simp only [Bool.or_eq_true, List.any_eq_true] at hg
    rcases hg with (hg | ⟨e, he, hH⟩) | hg
    · -- an assumption of the typings of the variables
      obtain ⟨Na, hNa⟩ := hAsm g' hg
      exact ⟨Na, fun m hm => feval_boolA_true (hNa m hm)⟩
    rotate_left
    · -- the equality of a variable of the query with itself
      exact ⟨0, fun m _ => reflGuard_true hO hTQ hl' hvsT' hg m⟩
    obtain ⟨m0, hm0⟩ := hNt e he
    exact hLS g' (holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS (L.sig_tyOk0 R hO) (Pc := R.sorted) ⟨rfl, rfl, rfl, fun _ => gtOk_sorted_program R, link_partial L R⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hNsQ hCgW hEnv hW (keysIn_link hwkN)
        (qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
        1000 e (lamSub L g') (max m0 0) (le_max_right _ _) hNt hH
        ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m0 0) e _).ok hm0))
  -- what the query says of the variable for the truth of a quantifier
  -- an expression of the query that a proposition of the input is lowered to
  exact ⟨hK, hAsm, hTV, hSWX, hTk, hOpX, hDecl, hNsQ, hFins, hHoldF, hTv, hFree, hTvOf, hCallLow, hHB, hGuard⟩

end Inox.Joined
