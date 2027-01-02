/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.InterpLamsEnc
public import Inox.BagInput.InterpLamListedOf
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The quantified interpretations, from the checks

What `no_solution_of_admCheckQ` asks of the interpretations of the input whose bodies aren't pure, from the checks
of the certificate and facts about these interpretations alone: their encodings type check generically in the
encoded input (`nonPureGeneric_of`), and the closures of their lambdas have encodings (`interpLamsEnc_of_checkVars`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **The interpretations of the encoded input whose bodies aren't pure are the encodings** of those that the input
looks up, of functions of the coverage, whose bodies aren't pure: at the instances `interpInsts`, over the encodings
of the types of the parameters of the function. -/
theorem nonPure_allInterps_spec (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hm : Interpretation.Interpretation f us qs pts r body ∈ pIs Re.program) (hp : pure_expr (pSs Re.program) body = false) :
    ∃ T us0 pts0 r0 b0, lookup_interpretation R0.interps f [] = .Ok (.Interpretation f us0 qs pts0 r0 b0) ∧
      unintTyOf R0 f = some T ∧ (∃ e ∈ C.sig.unint, e.1 = f) ∧ pure_expr R0.sorts b0 = false ∧
      pts = encTys C.names (erase_all (paramTysOf T)) ∧
      body = encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b0) [] (zip_params qs (erase_all (paramTysOf T))) b0 := by
  have hF := progFit_of hb hpf hef
  change _ ∈ Re.interps at hm
  rw [hi, allInterps] at hm
  rcases List.mem_append.1 hm with hm | hm
  · have hd : declared_types (pSs Re.program) us = true := by
      have := List.all_eq_true.1 (mergeSigs_all hmc) _ hm
      simp only [Bool.and_eq_true] at this
      exact this.1.1.2
    have h := pure_addedInterps hm hd (P := Re.program)
    rw [h.1] at hp; cases hp
  rcases List.mem_append.1 hm with hm | hm
  on_goal 2 => rw [genInterps_nil_of hud] at hm; cases hm
  obtain ⟨⟨f0, is, ks, k0⟩, hu, he⟩ := List.mem_filterMap.1 hm
  obtain ⟨_, _, _, _, _, b1, hen, hei⟩ := guardedInterp_spec he
  simp only [Interpretation.Interpretation.injEq] at hei
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hei
  obtain ⟨rfl, rfl, T, k, us0, pts0, r0, b, hT, hl, rfl, rfl, rfl⟩ := encInterp_spec hen
  obtain ⟨hA, hd, -⟩ := unintDeclCheckP_spec h (unintTyOf_mem hT)
  rw [arrow_erase hA] at hd
  obtain ⟨ps', pts', r', b', gt, hl', hids, hEn⟩ := hE _ is ks k0 hu _ hT
  rw [hl] at hl'
  cases hl'
  obtain ⟨hgt, -, -, -, -⟩ := interpInsts_spec hEn
  have hgtd := instances_declared_gen hUD (declCheck_funs hdc) hgt
  have hds : declared_types R0.sorts (erase_all (paramTysOf T)) = true := by
    simp only [declared_type, Bool.and_eq_true] at hd; exact hd.1
  have hin : inBody R0 f = b := by simp only [inBody, hl]
  cases hpb : pure_expr R0.sorts b
  · have hgc : guardCheck C R0 Re f = false := by
      cases hg : guardCheck C R0 Re f
      · rfl
      · have := hGP f hg
        rw [hin, hpb] at this
        cases this
    have hgb : guardedBody C R0 Re f qs (inBody R0 f) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) []
        (interpCtx T qs) b) = encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) [] (interpCtx T qs) b := by
      rcases guardedBody_cases C R0 Re f qs (inBody R0 f) (encLamBody C.names (K_of C) R0.program (interpInsts C R0 T qs b) []
          (interpCtx T qs) b) with e | ⟨-, -, -, -, -, -, -, hc, -⟩
      · exact e
      · rw [hgc] at hc; cases hc
    exact ⟨T, _, _, _, b, hl, hT, ⟨_, hu, rfl⟩, hpb, rfl, by rw [hgb]; rfl⟩
  · exfalso
    exact Bool.false_ne_true (hp.symm.trans (pure_guardedBody (pure_encLamBody hF.declEnc (fun t ht => declared_erase _ _ ht)
        (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
          (fun x u h => by simp [ctx_type] at h) hc he hT) (ctxDeclared_zip hds) hpb
        (pure_enc (sub := []) hF.declEnc (fun t ht => declared_erase _ _ ht)
          (fun x u h => by simp [ctx_type] at h)
          (fun ctx e T hc he hT => type_of_declared' (declCheck_ctors hdc) hgtd
            (fun x u h => by simp [ctx_type] at h) hc he hT) _ _
          (ctxDeclared_zip hds) hpb))))

/-- A closed lambda whose body type checks in the context of its parameters type checks. -/
theorem type_of_lambda_closed {P : Program} {gt : List Inst} {ps : List Param} {b : Expr} {u : Ty}
    (hf : ∀ z, occurs_free z (.Lambda ps b) = false) (hb : type_of P gt [] (lamBodyCtx [] ps []) b = some u) :
    ∃ T, type_of P gt [] [] (.Lambda ps b) = some T := by
  obtain ⟨fs, cs, ss, is, eqv, ft⟩ := P
  have hv : ctx_vars [] (.Lambda ps b) = true := by simp [ctx_vars, hf]
  have hd : free_ctx (.Lambda ps b) [] [] = [] := by simp [free_ctx]
  simp only [lamBodyCtx, entryCtxS] at hb
  change type_of _ gt [] (append_params _ []) b = some u at hb
  simp only [type_of]
  rw [dite_eq_left ⟨hv, by rw [hd]; rfl⟩, hb]
  exact ⟨_, rfl⟩

/-- **The encodings of the interpretations of the input whose bodies aren't pure type check generically** in the
encoded input (`Generic`), at every signature of its uninterpreted functions with which its instances type check
(`SigsOk`): the encoded lambda type checks at some instances (`interpLamListed_at`), whose table `tcE` reads. -/
theorem nonPureGeneric_of (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDeclGen C R0) (hE : InterpsEncodable C R0)
    (h : unintDeclCheckP C R0 = true) (hud : unintDeclCheck C R0 = true) (hmc : mergeSigsCheck C Re = true)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hid : InterpsDeclared R0) (hW0 : InterpsWf R0.program)
    (hQS : InterpsQSkel R0) (hit : InputRead.InterpsTyped O R0)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (hQ : InterpsQuantOk C R0) (hCQ : InterpsClosedQ R0)
    (hcl : TypeOfSubst.closedCheck R0.program = true) (hg : InterpsNoTPs R0.interps)
    {S : USig} (hS : SigsOk Re.program S)
    {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hm : Interpretation.Interpretation f us qs pts r body ∈ pIs Re.program)
    (hp : pure_expr (pSs Re.program) body = false) :
    Generic Re.program S [] (.Lambda (zip_params qs (erase_all pts)) body) := by
  obtain ⟨T, us0, pts0, r0, b0, hl, hT, hu, hpb, rfl, rfl⟩ :=
    nonPure_allInterps_spec hi hb hpf hef hdc hUD hE h hud hmc hGP hm hp
  obtain ⟨-, hus⟩ := lookup_interpretation_eq hl
  subst hus
  obtain ⟨hmi, -⟩ := Inox.Joined.lookup_interpretation_mem hl
  have hbT := (hQ _ _ _ _ _ _ hmi hpb).2.2.2.2.1
  obtain ⟨-, ⟨U, hU⟩, -, hfree, -, hty⟩ :=
    interpLamListed_at hO hi hb hpf hef hdc hUD hE h hud hIF hid hW0 hQS hit hGP [] hpb hl hT hu hcl hg hbT
  obtain ⟨ge, hge, hte⟩ := hty U hU
  have hpts := interp_pts_of hid hud hT hmi
  have hlen : qs.length = (erase_all (paramTysOf T)).length := by
    rw [← hpts, length_erase_all]; exact (hCQ _ _ _ _ _ _ hmi hpb).1
  have hbc : lamBodyCtx [] (zip_params qs (erase_all pts0)) [] = zip_params qs (erase_all (paramTysOf T)) := by
    rw [hpts]; exact lamBodyCtx_zip hlen (erase_all_erase_all _)
  have hps : encParams C.names (zip_params qs (erase_all pts0)) =
      zip_params qs (erase_all (encTys C.names (erase_all (paramTysOf T)))) := by
    rw [hpts, encParams_zip, erase_all_enc, erase_all_erase_all]
  rw [hbc, hps] at hte hfree
  obtain ⟨T', hT'⟩ := type_of_lambda_closed hfree hte
  exact ⟨_, _, GTOk.sig hS (gtOk_of_instances_ok hge), tcE_of_type_of hT'⟩

/-- What `checkVars` gives of the encoder of the interpretations: the checks and facts that `interpLamListed_of` and
`interpLamsEnc_closed` take. -/
theorem interpFacts_of_checkVars (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    {es : List LamEntry} {G0 : List Inst} {LC : LamsCert}
    (h : checkVars L C es G0 LC R0 Re = true) (hid : InterpsDeclared R0)
    (hit : InputRead.InterpsTyped O R0) (hQ : InterpsQuantOk C R0) (hQS : InterpsQSkel R0) :
    bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true ∧
      progFitCheck C.names L.inv L.bi R0.program Re.program = true ∧
      eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true ∧ declCheck R0 = true ∧ UnintDeclGen C R0 ∧
      InterpsEncodable C R0 ∧ unintDeclCheckP C R0 = true ∧ unintDeclCheck C R0 = true ∧
      mergeSigsCheck C Re = true ∧ InstsFit C.names (K_of C) R0.program Re.program ∧
      elemsOk C.plain = true ∧ FitAll C R0 ∧ sortArityCheck C R0 = true ∧
      (∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a) := by
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h, hc, hfit, hbg, hvl, hfc, hfd, hpl, har, hdc, hb, hef, hpf, hud, hif, hli, hle, how, hel, hfw, has, htot, hlen, hm, -, hsc,
    hvc, hvs, hls, hlq, hlt, hxl⟩ := h
  have hat : unintsAtCheck C R0 = true := by
    have h := hm
    simp only [unintInterpsCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.2.1
  have hUD : UnintDeclGen C R0 := (unintDecl_of hat hud hid).gen
  have hudP : unintDeclCheckP C R0 = true := unintDeclCheckP_of hud
  have hEG0 : InterpsEncodableG C R0 := fun f _ _ _ _ _ _ _ hx hT => by
    exact absurd (unintDeclCheck_spec hud (unintTyAt_mem hT)).1 (unintTParams_ne_nil hx)
  have hfa : FitAll C R0 ∧ fitBase C R0 = true := ⟨fitAll_polyQ (by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2) hfit hUD (baggedOk_of_Q hfit hbg) har, fitBase_of_Q hfit⟩
  have hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true := fun hne =>
    callOk_of_vals hvl (.inr hne)
  have hEn := interpsEncodable_of hO h hfa hpl har hdc hUD hm hit hQ hco
  have hIF := instsFit_of hO.toSoundRest hi hb hpf hef hdc hUD hEn hudP hat hEG0 hid (plainCheck_sort hpl) (by simp only [coverCheck, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2) hQS
    (within_of_rel (interped_in hud hid hEn) hli) hif
  have hmc : mergeSigsCheck C Re = true := by
    have h := hif
    simp only [instsFitCheck, Bool.and_eq_true] at h
    exact h.1.2
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  exact ⟨hb, hpf, hef, hdc, hUD, hEn, hudP, hud, hmc, hIF, hel0, hfa.1, har, plainCheck_sort hpl⟩

/-- **The closures of the lambdas of the interpretations of the input whose bodies aren't pure have encodings**
admitted in the encoded input with the lambdas of the certificate and the encoded interpretations that aren't pure
(`InterpLamsEnc`), where `checkVars` accepts the certificate, in a closed input whose interpretations mention no type
parameters: `interpLamsEnc_closed` with `interpLamListed_of`. -/
theorem interpLamsEnc_of_checkVars (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    {es : List LamEntry} {G0 : List Inst} {LC : LamsCert}
    (h : checkVars L C es G0 LC R0 Re = true) (hid : InterpsDeclared R0)
    (hit : InputRead.InterpsTyped O R0) (hQ : InterpsQuantOk C R0) (hQS : InterpsQSkel R0)
    (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (hCQ : InterpsClosedQ R0) (hIC : InterpsCovered C R0)
    (hcl : TypeOfSubst.closedCheck R0.program = true) (hg : InterpsNoTPs R0.interps) :
    InterpLamsEnc O C R0 Re.program (LC.entries ++ nonPureEntries Re.program) := by
  obtain ⟨hb, hpf, hef, hdc, hUD, hEn, hudP, hud, -, hIF, hel, hFA, har, hwb⟩ :=
    interpFacts_of_checkVars hO hi h hid hit hQ hQS
  have hF := progFit_of hb hpf hef
  exact interpLamsEnc_closed hO hel hFA har hwb hQ hCQ hIC hcl hg hF.declEnc
    fun f us qs pts r b hm hp hl hT hu => interpLamListed_of hO hi hb hpf hef hdc hUD hEn hudP hud hIF hid hW0 hQS
      hit hGP LC.entries hp hl hT hu hcl hg (hQ _ _ _ _ _ _ hm hp).2.2.2.2.1

/-- **The encoded interpretations that aren't pure type check generically** (`nonPureGeneric_of`), where `checkVars`
accepts the certificate: the premise `hNG` of `no_solution_of_admCheckQ`. -/
theorem nonPureGeneric_of_checkVars (hO : O.Sound) (hi : Re.interps = allInterps C R0 Re)
    {es : List LamEntry} {G0 : List Inst} {LC : LamsCert}
    (h : checkVars L C es G0 LC R0 Re = true) (hid : InterpsDeclared R0)
    (hit : InputRead.InterpsTyped O R0) (hQ : InterpsQuantOk C R0) (hQS : InterpsQSkel R0)
    (hW0 : InterpsWf R0.program)
    (hGP : ∀ f, guardCheck C R0 Re f = true → pure_expr R0.sorts (inBody R0 f) = true)
    (hCQ : InterpsClosedQ R0)
    (hcl : TypeOfSubst.closedCheck R0.program = true) (hg : InterpsNoTPs R0.interps) :
    ∀ S, Re.SigAgree S → GenericWith Re.program S →
      ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs Re.program →
        pure_expr (pSs Re.program) body = false →
        (∃ us0 pts0 r0 b0, Interpretation.Interpretation f us0 qs pts0 r0 b0 ∈ R0.interps ∧ pure_expr R0.sorts b0 = false) →
          Generic Re.program S [] (.Lambda (zip_params qs (erase_all pts)) body) := by
  obtain ⟨hb, hpf, hef, hdc, hUD, hEn, hudP, hud, hmc, hIF, -⟩ := interpFacts_of_checkVars hO hi h hid hit hQ hQS
  intro S _ hGw f us qs pts r body hm hp _
  exact nonPureGeneric_of hO hi hb hpf hef hdc hUD hEn hudP hud hmc hIF hid hW0 hQS hit hGP hQ hCQ hcl hg hGw.1 hm hp

end

/-- **The two premises of `no_solution_of_admCheckQ` on the interpretations whose bodies aren't pure**, where
`varsOf` accepts the certificate, from facts about the interpretations `is` alone, in a closed input whose
interpretations mention no type parameters: the closures of their lambdas have encodings admitted in the encoded
input with the lambdas of the certificate and the encoded interpretations that aren't pure (`hLi`), and the encoded
interpretations that aren't pure type check generically (`hNG`). -/
theorem quantInterps_of_varsOf {O : Oracle} (hO : O.Sound) {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink}
    {C : Coverage} (h : varsOf certificate R0 Re = some (L, C)) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is })
    (hW : InterpsWf ({ R0 with interps := is } : InputRead).program)
    (hQ : InterpsQuantOk C { R0 with interps := is })
    (hQS : InterpsQSkel { R0 with interps := is })
    (hCQ : InterpsClosedQ { R0 with interps := is }) (hIC : InterpsCovered C { R0 with interps := is })
    (hGP : ∀ f, guardCheck C { R0 with interps := is } (withInterps C { R0 with interps := is } Re) f = true →
      pure_expr R0.sorts (inBody { R0 with interps := is } f) = true)
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hcl : TypeOfSubst.closedCheck ({ R0 with interps := is } : InputRead).program = true)
    (hg : InterpsNoTPs is) :
    InterpLamsEnc O C { R0 with interps := is } (withInterps C { R0 with interps := is } Re).program
      ((lamsCertOf C R0 (withMerges C Re)).entries ++ nonPureEntries (withInterps C { R0 with interps := is } Re).program) ∧
    (∀ S, (withInterps C { R0 with interps := is } Re).SigAgree S →
      GenericWith (withInterps C { R0 with interps := is } Re).program S →
      ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈
        pIs (withInterps C { R0 with interps := is } Re).program →
        pure_expr (pSs (withInterps C { R0 with interps := is } Re).program) body = false →
        (∃ us0 pts0 r0 b0, Interpretation.Interpretation f us0 qs pts0 r0 b0 ∈ is ∧ pure_expr R0.sorts b0 = false) →
          Generic (withInterps C { R0 with interps := is } Re).program S [] (.Lambda (zip_params qs (erase_all pts)) body)) := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  rw [← checkVars_interps _ _ _ _ _ _ _ is, withMerges, checkVars_interps_enc,
    ← checkVars_interps_enc _ _ _ _ _ _ _ (allInterps C { R0 with interps := is } Re)] at hv
  exact ⟨interpLamsEnc_of_checkVars hO (allInterps_interps_r _ _ _ _).symm hv hid hit hQ hQS hW hGP hCQ hIC hcl hg,
    nonPureGeneric_of_checkVars hO (allInterps_interps_r _ _ _ _).symm hv hid hit hQ hQS hW hGP hCQ hcl hg⟩

end Inox.BagInput
