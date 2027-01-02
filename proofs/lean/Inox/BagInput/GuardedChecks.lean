/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedLinked
public import Inox.BagInput.GuardedCaptured
public import Inox.BagInput.GuardQuery
public import Inox.Joined.NoAsmAlike
public import Inox.BagInput.GuardedInterpsHyps
public import Inox.BagInput.GuardedProgram
public import Inox.BagInput.GuardHoldsNA
public import Inox.BagInput.GuardedClasses
public import Inox.BagInput.GuardRefined
public import Inox.BagInput.GuardedQuantPremises
public import Inox.BagInput.GuardedQuant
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
# What the checks of `varsOf` and `admCheck` give `guardTransfer_parts`

The uninterpreted functions of the input have the types that it declares (`hU`), which are declared (`hd`), the
input is total where the encoded input is (`htot`), the oracles that admit every closure admit those that check
(`hTWF`), and where some function is guarded, the bodies of the lambdas that the oracle lists for the input come to
no assumption (`hL`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

section
variable {C : Coverage} {R0 Re : InputRead}

/-- `hU` of `guardTransfer_parts`. -/
theorem unintTyOf_of_decl (h : unintDeclCheck C R0 = true) :
    ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T :=
  fun _ _ hm => (unintDeclCheck_spec h hm).2.2.1

/-- `hd` of `guardTransfer_parts`. -/
theorem declared_of_decl (h : unintDeclCheck C R0 = true) :
    ∀ f T, (f, [], T) ∈ R0.unintTys → declared_type R0.sorts (erase T) = true := fun _ _ hm => by
  obtain ⟨-, -, -, ts, u, he, -, -, -, -, hd, -⟩ := unintDeclCheck_spec h hm
  rw [he]; exact hd

/-- Where some uninterpreted function of the input is guarded, the signature of the coverage has uninterpreted
functions. -/
theorem unint_ne_of_guarded (h : unintDeclCheck C R0 = true) (hu : guardsUnused C R0 Re = false) :
    C.sig.unint ≠ [] := by
  intro he
  simp only [guardsUnused, List.all_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hu
  obtain ⟨⟨f, tparams, T⟩, hm, -⟩ := hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := unintDeclCheck_spec h hm
  rw [he] at hs
  simp [entryAt] at hs

end

/-- `hTWF` of `guardTransfer_parts`: an oracle that admits every closure admits those that check. -/
theorem admitsChecked_of_all {O : Oracle} {P : Program} (h : O.AdmitsAll P) : AdmitsChecked O P :=
  fun T ps b e ha => admitted_of_checked h.checked T ps b e ha

/-- **What `varsOf` and `admCheck` say of the input, at any interpretations**: the uninterpreted functions are of
the types of functions of the coverage, the input is total where the encoded input is, and the bodies of the lambdas
that an oracle lists for the input come to no assumption where the coverage has uninterpreted functions: those of
the functions are pure by the certificate, and those of the interpretations come to none by `hok`. -/
theorem guardFacts_of_checks {O : Oracle} (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is })
    (hok : GuardedInterpsOk C R0 Re is)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) :
    unintDeclCheck C R0 = true ∧ (Re.total = true → R0.total = true) ∧
      (C.sig.unint ≠ [] → O.LamsNA { R0 with interps := is }) ∧
      GenericBodies ({ R0 with interps := is } : InputRead).program ∧
      closedTC ({ R0 with interps := is } : InputRead).program = true := by
  obtain ⟨-, hv⟩ := varsOf_sound h
  rw [← checkVars_interps _ _ _ _ _ _ _ is] at hv
  rw [← admCheck_interps _ _ _ _ is] at hK
  simp only [admCheck, admChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hK
  obtain ⟨-, -, hg0, -, hb0, -⟩ := hK
  obtain ⟨hGB, hcl⟩ := genericB_ok hg0 hfit hok.wf
  have hGw0 := genSig_spec hGB
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hud, -, -, -, -, -, -, -, htot, -, -, hlp, -⟩ := hv
  have hAg := sigAgree_of_declared hud hid hit hGw0.1
  refine ⟨hud, fun he => by rw [htot]; exact he, fun hu ps b ctx hm => ?_, hGB, hcl⟩
  obtain ⟨Δ, hΔ, hl⟩ := (hLL _ ps b ctx).1 hm
  rcases List.mem_append.1 hl with hl | hl
  · have hL : LambdaEntry.LambdaEntry ps b ctx ∈ funLamsC R0 := by
      subst hΔ
      rw [← progLamsC_eq hAg hb0] at hl
      exact List.mem_map.2 ⟨_, hl, rfl⟩
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at hlp
    exact asmsOk_of_pure _ b (Nat.lt_succ_self _) (hlp.resolve_left hu _ (lamsCertOf_lams C R0 (withMerges C Re) hL))
  · refine asmsOk_of_not_assumed _ b (Nat.lt_succ_self _) fun p hp => ?_
    obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 hl
    obtain ⟨f, us, qs, pts, r, body⟩ := d
    dsimp only at hm
    split at hm
    · cases hm
    · cases lamsOf_assumed (mem_genLams.1 hm).2 hp with
      | kid ha => simp [valKids] at ha
      | lam h => exact not_assumed_of_asmsOk h (hok.noAsm _ _ _ _ _ _ hd)

/-! ## The parameters of the contracts, back from the guarded program -/

/-- An input without its contracts has typed interpretations where the input does: the other parts of
`InputRead.InterpsTyped` don't read the contracts. -/
theorem interpsTyped_noContracts {O : Oracle} {R : InputRead} (h : InputRead.InterpsTyped O R) :
    InputRead.InterpsTyped O { R with contracts := [] } :=
  ⟨fun _ hc => absurd hc List.not_mem_nil, h.2.1, h.2.2⟩

/-- The program of the guarded interpretations assumes nothing, where the functions and the interpretations don't. -/
theorem asmsAlike_guarded {O : Oracle} {C : Coverage} {R0 Re : InputRead} {is : List Interpretation} (hf : funsNoAsm R0 = true)
    (hok : GuardedInterpsOk C R0 Re is) :
    AsmsAlike O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program :=
  asmsAlike_of_none fun p hp => by
    rcases hp with ⟨_, _, _, _, _, _, hm, ha⟩ | ⟨_, _, _, _, _, _, hm, ha⟩
    · exact not_assumed_of_asmsOk ha (funsNoAsm_spec hf hm)
    · exact not_assumed_of_asmsOk ha (interpsNoAsm_guardInterps hok _ _ _ _ _ _ hm)

/-- **The values that the guarded program types at the parameters of a contract, the program of the interpretations
types too**, from the checks of `guardTransfer_of_checks` where some function is guarded,
the class of the types of the uninterpreted functions (`hcl`) and of the contracts (`contractsClassOk`) at tables
that the program of the stand-ins accepts (`hGTs`). Evaluation agrees back from the guarded interpretations
(`interpHyps_guard_back`), which asks the guarded interpretations to be typed: that holds of the input without its
contracts (`interpsTyped_guardInterps` without `hC'`), which has the same programs. -/
theorem guardParams_of_checks {O : Oracle} (hO : O.Sound) (hTA : O.Answered) (hAA : ∀ Q, O.AdmitsAll Q)
    (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    [hk : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hid : InterpsDeclared { R0 with interps := is })
    (hok : GuardedInterpsOk C R0 Re is)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hu : guardsUnused C R0 Re = false)
    (hchk : queryGuardOk R0 = true ∧ fieldsClassCheck R0.ctors R0.sorts = true)
    (hcl : ∀ f tparams T tps qs pts r c, (f, tparams, T) ∈ R0.unintTys →
      Interpretation.Interpretation f tps qs pts r c ∈ is → tparams.length = tps.length →
        TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
          (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Env [] []) (tyAt (tparams.zip tps) T) ∧
        ∀ xs, List.Forall₂ (ArgOf O { R0 with interps := is }) xs (paramTys (tyAt (tparams.zip tps) T)) →
          ∀ vars, ResVars (tyAt (tparams.zip tps) T) xs vars →
          TyC O ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
            (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Env [] vars) (fnResultTy (tyAt (tparams.zip tps) T)) ∧
          tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts)
            (erase (Intended.resolveT [] (fnResultTy (tyAt (tparams.zip tps) T)))) = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGTs : GTOk (standInProgram { R0 with interps := is }) GT)
    (hck : contractsClassOk R0 GT = true) :
    ∀ c ∈ R0.contracts, ∀ vs,
      Inox.Lowered.ParamsTyped O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (.Env [] []) vs c.ps →
        Inox.Lowered.ParamsTyped O ({ R0 with interps := is } : InputRead).program (.Env [] []) vs c.ps := by
  obtain ⟨hud, htot, hLP, hGB, hclP⟩ := guardFacts_of_checks hLL h hK is hid hok hfit hit
  have htot := guardsRefined_of (C := C) hO hTA (hAA _) hit (unintTyOf_of_decl hud) htot
  have hL := hLP (unint_ne_of_guarded hud hu)
  have hsne : sortsNoEq R0 = true := by
    simp only [guardsUnused, List.all_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hu
    obtain ⟨⟨f, tparams, T⟩, -, hg⟩ := hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs⟩ := guardCheck_noFn (Bool.not_eq_false _ ▸ hg)
    exact hs
  have hkG := keepsAdmitted_guarded (C := C) (Re := Re) hO hTA hAA hLL hGB hclP hok (asmsAlike_guarded (queryGuardOk_noAsm hchk.1) hok)
  have hGT' := fun GT => gtOk_of_guarded (C := C) (Re := Re) (GT := GT) hO.toSoundRest hok
  have hA' := Ask.admitted_of_guarded_noEq (C := C) (Re := Re) hO.toSoundRest hAA hLL hsne hok
  have hLG := lamsNA_guarded (C := C) (Re := Re) hLL hok hL
  have hadm := admitted_guarded_eq (C := C) (Re := Re) hO.toSoundRest hAA hLL hok hid (unintTyOf_of_decl hud)
    (fun n xs => (distinct_values_of_alike hO.toSoundRest
      (eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
        (pCs_program { R0 with interps := guardInterps C R0 Re is })
        (pSs_program { R0 with interps := guardInterps C R0 Re is }) (pCs_program _) (pSs_program _)) n xs).symm)
  obtain ⟨hqk, hfc⟩ := hchk
  have hfna := queryGuardOk_noAsm hqk
  have hH := interpsHyps_guard_input hO hTA hfna hsne hid hit hL hok.noAsm (unintTyOf_of_decl hud) htot hLG hGT' hadm hfc
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is }))
      O ({ R0 with interps := is } : InputRead).program :=
    admitsCaptured_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is }))
      O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program :=
    admitsCaptured_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have hmono := collsNA_of_admitted_input hO.toSoundRest (R' := { R0 with interps := is }) rfl rfl hL hsne
  have hAg : ∀ f T, unintTyOf R0 f = some T → guardCheck C R0 Re f = true → ∀ {vs},
      TCVLA (Ask.collsNA O (standInProgram { R0 with interps := is })) ({ R0 with interps := is } : InputRead).program
        (erase_all (paramTys T)) vs →
      TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
        (erase_all (paramTys T)) vs :=
    fun f T hT hg _ hx => tcvl_guarded_admitted_input hO.toSoundRest hT hg hx
  -- the guarded interpretations of the input without its contracts are typed
  have hitc : InputRead.InterpsTyped O { { R0 with contracts := [] } with interps := is } := interpsTyped_noContracts hit
  have hgd := guarded_of_check hO hTA hH hAg (admitsChecked_of_all (hAA _)) hok.guardedPure hit (unintTyOf_of_decl hud) htot
    (declared_of_decl hud)
  have hitGc : InputRead.InterpsTyped O { { R0 with contracts := [] } with interps := guardInterps C R0 Re is } :=
    @interpsTyped_guardInterps O hO hTA C { R0 with contracts := [] } Re is _ hkG ‹_› ‹_› hmono hH hGT' hA' hitc
      (fun _ hc => absurd hc List.not_mem_nil) (unintTyOf_of_decl hud) hcl hgd
  have hNAG : InterpsNoAsm ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := interpsNoAsm_guardInterps hok
  have Hb : InterpHyps (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is })
      (standInNil R0) ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      ({ R0 with interps := is } : InputRead).program GT :=
    interpHyps_guard_back (R0 := { R0 with contracts := [] }) hO hTA hfna hsne hid hitc hok.noAsm
      (unintTyOf_of_decl hud) htot (interpsDeclared_guardInterps hid) hitGc hNAG hGTs
  have Hb0 : InterpHyps (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is })
      (standInNil R0) ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      ({ R0 with interps := is } : InputRead).program [] :=
    interpHyps_guard_back (R0 := { R0 with contracts := [] }) hO hTA hfna hsne hid hitc hok.noAsm
      (unintTyOf_of_decl hud) htot (interpsDeclared_guardInterps hid) hitGc hNAG gtOk_nil
  have : AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) := admitsBags_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    admitsBags_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) := admitsCaptured_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    admitsCaptured_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := guardInterps C R0 Re is }) hfna) hNAG.na
  have hGTb := gtOk_guarded_agree (C := C) (Re := Re) hO.toSoundRest hok hid (unintTyOf_of_decl hud)
  have hHb : InterpsHyps O R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) is
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) (Ask.collsNA O (standInProgram { R0 with interps := is })) :=
    InterpsHyps.ofSteps (A' := Ask.collsNA O (standInProgram { R0 with interps := is })) (fs := R0.funs) (cs := R0.ctors)
      (ss := R0.sorts) (is := guardInterps C R0 Re is) (is' := is)
      (eq := if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (ft := if R0.total then .TotalFunctions else .PartialFunctions) Hb0
      (collsOk_guard_of (is := is) hO hsne (guardInterps C R0 Re is)) hTA hGTb (fun _ _ h => h)
      (fun t v => (hadm t v).symm) (fields_of_check hfc)
  exact hpt_of_back (A' := Ask.collsNA O (standInProgram { R0 with interps := is })) hO hTA Hb hHb hGTb
    (fun _ _ h => h) hck

/-! ## The guarded transfer from the checks -/

/-- **The guarded interpretations keep the conditions of the theorem of inputs whose variables may hold functions**,
under total functions, from the checks of `varsOf` and `admCheck`, and, where some function is guarded, those of
the queries, of the fields of the constructors and of the classes of the types of the uninterpreted functions, of
the variables and of the contracts (`hchk`), with the same oracle: where no function is guarded, the interpretations are their own guarded ones
(`guardTransfer_of_unused`); otherwise the checks give the rest of `guardTransfer_parts` at `Ask.collsNA` of the
program of the stand-ins, which the semantics admits closures as, since the bodies of the lambdas of the oracle come
to no assumption. Only the interpretations of the guarded functions need be pure (`hok`); `hIP` gives that the guarded
interpretations are pure, or as `QuantInterpsOk` asks, as `GuardTransfer` states. -/
theorem guardTransfer_of_checks {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hAA : ∀ Q, O.AdmitsAll Q) (hLL : ∀ P, LamsListed O P (genSig P))
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    [hk : KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hid : InterpsDeclared { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program ∨ QuantInterpsOk C R0 Re is)
    (hok : GuardedInterpsOk C R0 Re is)
    (hfit : InputRead.SigsFit { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hchk : guardsUnused C R0 Re = false → queryGuardOk R0 = true ∧ fieldsClassCheck R0.ctors R0.sorts = true ∧
      unintClassOk R0 (queryGT R0) = true ∧ varsClassOk R0 (queryGT R0) = true ∧
      contractsClassOk R0 (queryGT R0) = true) :
    GuardTransfer O C R0 Re is := by
  cases hu : guardsUnused C R0 Re
  case true => exact guardTransfer_of_unused hO hR hE hTA hAA hLL hu hid hIP hfit hit
  case false =>
  obtain ⟨hud, htot, hLP, hGB, hclP⟩ := guardFacts_of_checks hLL h hK is hid hok hfit hit
  have htot := guardsRefined_of (C := C) hO hTA (hAA _) hit (unintTyOf_of_decl hud) htot
  have hL := hLP (unint_ne_of_guarded hud hu)
  have hsne : sortsNoEq R0 = true := by
    simp only [guardsUnused, List.all_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hu
    obtain ⟨⟨f, tparams, T⟩, -, hg⟩ := hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs⟩ := guardCheck_noFn (Bool.not_eq_false _ ▸ hg)
    exact hs
  have hkG := keepsAdmitted_guarded (C := C) (Re := Re) hO hTA hAA hLL hGB hclP hok (asmsAlike_guarded (queryGuardOk_noAsm (hchk hu).1) hok)
  have hGT' := fun GT => gtOk_of_guarded (C := C) (Re := Re) (GT := GT) hO.toSoundRest hok
  have hA' := Ask.admitted_of_guarded_noEq (C := C) (Re := Re) hO.toSoundRest hAA hLL hsne hok
  have hLG := lamsNA_guarded (C := C) (Re := Re) hLL hok hL
  have hadm := admitted_guarded_eq (C := C) (Re := Re) hO.toSoundRest hAA hLL hok hid (unintTyOf_of_decl hud)
    (fun n xs => (distinct_values_of_alike hO.toSoundRest
      (eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
        (pCs_program { R0 with interps := guardInterps C R0 Re is })
        (pSs_program { R0 with interps := guardInterps C R0 Re is }) (pCs_program _) (pSs_program _)) n xs).symm)
  obtain ⟨hqk, hfc, hcu, hcv, hcc⟩ := hchk hu
  have hfna := queryGuardOk_noAsm hqk
  have hH := interpsHyps_guard_input hO hTA hfna hsne hid hit hL hok.noAsm (unintTyOf_of_decl hud) htot hLG hGT' hadm hfc
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is }))
      O ({ R0 with interps := is } : InputRead).program :=
    admitsCaptured_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is }))
      O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program :=
    admitsCaptured_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have hmono := collsNA_of_admitted_input hO.toSoundRest (R' := { R0 with interps := is }) rfl rfl hL hsne
  have hAg : ∀ f T, unintTyOf R0 f = some T → guardCheck C R0 Re f = true → ∀ {vs},
      TCVLA (Ask.collsNA O (standInProgram { R0 with interps := is })) ({ R0 with interps := is } : InputRead).program
        (erase_all (paramTys T)) vs →
      TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program) ({ R0 with interps := is } : InputRead).program
        (erase_all (paramTys T)) vs :=
    fun f T hT hg _ hx => tcvl_guarded_admitted_input hO.toSoundRest hT hg hx
  have hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program :=
    ((hAA _).typingFull hTA).toTypingWF
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have hGTs := gtOk_gtOfU hO.toSoundRest hid hit (unintTyOf_of_decl hud) (.PropAnd R0.query)
  have H := interpHyps_guard (C := C) (Re := Re) hO hTA hfna hsne hid hit hok.noAsm (unintTyOf_of_decl hud) htot hGTs
  have hcl := hcl_of_check H hmono hud hcu
  have hty := hty_of_check hO H hTWF (queryGuardOk_hok hqk is) (fun _ _ _ h => tcva_mono hmono h) hcv
  have hpt := guardParams_of_checks hO hTA hAA hLL h hK is hid hok hfit hit hu ⟨hqk, hfc⟩ hcl hGTs hcc
  have hC' := contractsHold_guard_of_check hO hTA H hH hGT' hcc hpt hit.1
  have hitG := interpsTyped_guardInterps hO hTA hmono hH hGT' hA' hit hC' (unintTyOf_of_decl hud) hcl
    (guarded_of_check hO hTA hH hAg (admitsChecked_of_all (hAA _)) hok.guardedPure hit (unintTyOf_of_decl hud) htot
      (declared_of_decl hud))
  have hq := hq_guarded_steps hO hTA hqk hsne hid hit hL hok.noAsm (unintTyOf_of_decl hud) htot hTWF (paramsAgree_guard_input hO hTA hfna hsne hid hit hL hok (unintTyOf_of_decl hud) htot hitG hLG
      (gtOk_guarded_agree hO.toSoundRest hok hid (unintTyOf_of_decl hud)) hGT' hadm hfc)
  obtain ⟨hdG, hfG, htG, hsG⟩ := guardTransfer_parts hO hTA hid hok hfit hit hmono hH hAg hGT' hA' hC'
    (unintTyOf_of_decl hud) hcl (admitsChecked_of_all (hAA _)) htot (declared_of_decl hud) hty hq
  exact ⟨O, hO, hR, hE, hTA, hAA, hLL, hdG, hIP.imp interpsPure_guardInterps (fun hq => hq.guardInterps hok), hfG, htG, hsG⟩

end Inox.BagInput
