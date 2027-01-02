/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.CheckVars
public import Inox.BagInput.LamsRead
public import Inox.BagInput.UnintVars
public import Inox.TypeCheck
public import Inox.Intended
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
# The check of the inputs of certificates whose variables hold functions next to bags

`varsOf` computes, from a certificate, what `checkVars` takes: the names of the encoder of bags, the
coverage of the input without quantifiers over functions (`varsCover`), the instances of its functions
and the encodings of its lambdas (`lamsCertOf`). Where it accepts the certificate, the input has no
solution where the encoded input has none (`no_solution_of_varsOf`), whatever the interpretations of the
input. What is left is about the oracle and evaluation: the oracle lists the lambdas of the input
(`certLams`), and evaluation keeps closures admissible in the encoded program (`VarKeeps`,
`KeepsAdmitted`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- The functions of the program of an input are partial where the input says so. -/
theorem progPartial_program (R : InputRead) : progPartial R.program = !R.total := by
  unfold InputRead.program progPartial
  cases R.total <;> rfl

/-! ## The checks don't read the interpretations of the input -/

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is js : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Inst} {sub : List Param}

/-- `guardTyped` doesn't read the interpretations of the input. -/
theorem guardTyped_interps (R : InputRead) (is : List Interpretation) (y : Id) (U : Ty) (xs : List Id)
    (ts : List Ty) (p : Expr) : guardTyped { R with interps := is } y U xs ts p = guardTyped R y U xs ts p := by
  unfold guardTyped
  have hg : guardInsts { R with interps := is } p = guardInsts R p := rfl
  rw [hg]
  cases h : (guardInsts R p).all isInstance with
  | false => simp
  | true =>
    simp only [InputRead.program]
    rw [TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance h), TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance h),
      instances_ok_interps (is := is) (js := R.interps) _ h, type_of_interps (is := is) (js := R.interps)]

/-- `guardCheck` doesn't read the interpretations of the inputs. -/
theorem guardCheck_interps_l (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) (f : Id) :
    guardCheck C { R0 with interps := is } Re f = guardCheck C R0 Re f := by
  unfold guardCheck guardParamsOk guardCheckAt guardCheckCore guardNoFn fnFreeOf eqPlain eqFieldsPlain plainSortsOf eqTables sortsNoEq
  simp only [guardTyped_interps]
  rfl

theorem guardCheck_interps_r (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) (f : Id) :
    guardCheck C R0 { Re with interps := js } f = guardCheck C R0 Re f := by
  unfold guardCheck guardParamsOk guardCheckAt guardCheckCore guardNoFn fnFreeOf eqPlain eqFieldsPlain plainSortsOf eqTables sortsNoEq
  simp only [guardTyped_interps]
  rfl

/-- `GuardsOk` doesn't read the interpretations of the encoded input. -/
theorem guardsOk_interps_r {C : Coverage} {R0 Re : InputRead} (js : List Interpretation) (h : GuardsOk C R0 Re) :
    GuardsOk C R0 { Re with interps := js } := fun f hg =>
  h f (by rwa [guardCheck_interps_r] at hg)

theorem guardedBody_interps_r (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) (f : Id) (qs : List Id)
    (c b' : Expr) : guardedBody C R0 { Re with interps := js } f qs c b' = guardedBody C R0 Re f qs c b' := by
  have e := guardCheck_interps_r C R0 Re js f
  unfold guardedBody
  rw [e]
  rfl

/-- The interpretations of the encoded input don't depend on its own interpretations. -/
theorem allInterps_interps_r (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) :
    allInterps C R0 { Re with interps := js } = allInterps C R0 Re := by
  unfold allInterps guardedInterps guardedInterp
  simp only [guardedBody_interps_r]
  rfl

/-- `relInstsOk` doesn't read the interpretations of the program. -/
theorem relInstsOk_interps (U : InterpSigs) (G : List Inst) :
    relInstsOk (.Program fs cs ss is eqv ft) U G = relInstsOk (.Program fs cs ss js eqv ft) U G := by
  rw [relInstsOk_def, relInstsOk_def]
  cases h : G.all isInstance with
  | false => simp
  | true => simp only [Bool.true_and]; exact instances_ok_interps G h

/-- `keepContract` doesn't read the interpretations of the encoded input. -/
theorem keepContract_interps (C : Coverage) (R0 Re : InputRead) (js : List Interpretation)
    (rb : Option (Ty → Ty → Kind → Bool)) (c : Contract) :
    keepContract C R0 { Re with interps := js } rb c = keepContract C R0 Re rb c := by
  simp only [keepContract, keepsCheck, InputRead.program, type_of_interps (is := js) (js := Re.interps)]
  rfl

/-- `lamCmpCheck` doesn't read the interpretations of the input. -/
theorem lamCmpCheck_interps {N : Bags.Names} {Gi Ge : List Inst} {Pe : Program} {ps : List Param} {b : Expr}
    {ctx : List Param} {xs : List Id} {c : LamCert} :
    lamCmpCheck N (.Program fs cs ss is eqv ft) Gi Pe Ge ps b ctx xs c =
      lamCmpCheck N (.Program fs cs ss js eqv ft) Gi Pe Ge ps b ctx xs c := by
  simp only [lamCmpCheck, checkedTps_interps (is := is) (js := js)]

/-- `lamCmpCheck` doesn't read the interpretations of the encoded program. -/
theorem lamCmpCheck_interps_enc {N : Bags.Names} {Gi Ge : List Inst} {Pi : Program} {ps : List Param} {b : Expr}
    {ctx : List Param} {xs : List Id} {c : LamCert} :
    lamCmpCheck N Pi Gi (.Program fs cs ss is eqv ft) Ge ps b ctx xs c =
      lamCmpCheck N Pi Gi (.Program fs cs ss js eqv ft) Ge ps b ctx xs c := by
  simp only [lamCmpCheck, TypeOfSubst.gcmpE, TypeOfSubst.gBodies,
    cmpF_interps (is := is) (js := js), bodiesF_interps (is := is) (js := js)]

end

/-- `checkVars` doesn't read the interpretations of the input. -/
theorem checkVars_interps (L : BagLink) (C : Coverage) (es : List LamEntry) (G0 : List Inst) (LC : LamsCert)
    (R0 Re : InputRead) (is : List Interpretation) :
    checkVars L C es G0 LC { R0 with interps := is } Re = checkVars L C es G0 LC R0 Re := by
  have h : ∀ {N S refs T0 F P}, rangesCheck N S refs T0 F ({ R0 with interps := is } : InputRead).program P =
      rangesCheck N S refs T0 F R0.program P := rangesCheck_same
  have h' : ∀ C T0, programsCheck C T0 { R0 with interps := is } Re = programsCheck C T0 R0 Re :=
    fun _ _ => rfl
  have t : ∀ gt sub ctx e, type_of ({ R0 with interps := is } : InputRead).program gt sub ctx e =
      type_of R0.program gt sub ctx e := fun _ _ _ _ => type_of_interps _ _
  have i : ∀ U G, relInstsOk ({ R0 with interps := is } : InputRead).program U G =
      relInstsOk R0.program U G := fun _ _ => relInstsOk_interps _ _
  have hc : coverCheck L C { R0 with interps := is } Re = coverCheck L C R0 Re := by
    simp only [coverCheck, typedVars_interps, h, h']
  have hl : ∀ g Gi Ge Le Cc, lamsEncCheck C g { R0 with interps := is } Re Gi Ge Le Cc =
      lamsEncCheck C g R0 Re Gi Ge Le Cc := fun _ _ _ _ _ => by
    simp only [lamsEncCheck, lamsCheckC, lamCheckC, lamTypedCheck, lamDropCheck, t]
  have hp : ∀ g Gi Ge Le Cp, lamsPolyCheck C g { R0 with interps := is } Re Gi Ge Le Cp =
      lamsPolyCheck C g R0 Re Gi Ge Le Cp := fun _ _ _ _ _ => by
    simp only [lamsPolyCheck, lamPolyCheck, lamCheckC, lamTypedCheck, t]
  have hs : lamsSubstCheck C { R0 with interps := is } Re LC = lamsSubstCheck C R0 Re LC := by
    simp only [lamsSubstCheck, InputRead.program, lamCmpCheck_interps (is := is) (js := R0.interps)]
    rfl
  have ha : argSortsCheck C ({ R0 with interps := is } : InputRead).program Re.program = argSortsCheck C R0.program Re.program := by
    unfold argSortsCheck argInsts argLayers refInsts InstRead.of; rfl
  have hr : detInsts C ({ R0 with interps := is } : InputRead).program Re.program =
      detInsts C R0.program Re.program := by unfold detInsts refInsts InstRead.of; rfl
  have he : ∀ F J, encInsts C F J ({ R0 with interps := is } : InputRead).program Re.program =
      encInsts C F J R0.program Re.program := fun F J => by unfold encInsts refInsts InstRead.of; rfl
  have hw : fnsWayCheck C { R0 with interps := is } Re = fnsWayCheck C R0 Re := by
    unfold fnsWayCheck
    rw [hr]
  have hx : ∀ g Gi Ge Cc, exactLamsCheck C g { R0 with interps := is } Re Gi Ge Cc es =
      exactLamsCheck C g R0 Re Gi Ge Cc es := fun _ _ _ _ => rfl
  have hv : varSortsCheck C ({ R0 with interps := is } : InputRead).program Re.program =
      varSortsCheck C R0.program Re.program := by unfold varSortsCheck; rfl
  have h1 : fitCheckQ C { R0 with interps := is } = fitCheckQ C R0 := rfl
  have h2 : fnKindsDeclaredCheck C { R0 with interps := is } = fnKindsDeclaredCheck C R0 := rfl
  have h3 : plainCheck C.names { R0 with interps := is } = plainCheck C.names R0 := rfl
  have h4 : sortArityCheck C { R0 with interps := is } = sortArityCheck C R0 := rfl
  have h5 : declCheck { R0 with interps := is } = declCheck R0 := rfl
  have h6 : progFitCheck C.names L.inv L.bi ({ R0 with interps := is } : InputRead).program Re.program =
      progFitCheck C.names L.inv L.bi R0.program Re.program := by unfold progFitCheck; rfl
  have u1 : unintDeclCheck C { R0 with interps := is } = unintDeclCheck C R0 := rfl
  have u2 : instsFitCheck C { R0 with interps := is } Re (LC.insts C R0) G0 =
      instsFitCheck C R0 Re (LC.insts C R0) G0 := by
    unfold instsFitCheck
    simp only [InputRead.program, genCopyCheck_interps (is := is) (js := R0.interps)]
    rfl
  have u3 : inSigs C { R0 with interps := is } = inSigs C R0 := rfl
  have u4 : encSigs C { R0 with interps := is } Re = encSigs C R0 Re := rfl
  have u5 : LC.insts C { R0 with interps := is } = LC.insts C R0 := rfl
  have u6 : LC.instsE C { R0 with interps := is } Re = LC.instsE C R0 Re := rfl
  have h0 : ∀ n, checkedRanges C { R0 with interps := is } Re n = checkedRanges C R0 Re n := fun n => by
    have : ∀ m G, checkedSorts C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges
        ({ R0 with interps := is } : InputRead).program Re.program n m G =
        checkedSorts C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges
          R0.program Re.program n m G := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro G
        have hd : ∀ G, checkedSortCheck C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j)
            C.ranges G ({ R0 with interps := is } : InputRead).program Re.program n =
            checkedSortCheck C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges G
              R0.program Re.program n := fun _ => rfl
        simp only [checkedSorts, hd, ih]
    exact this _ _
  have h7 : ∀ n, ownCheck C { R0 with interps := is } Re n = ownCheck C R0 Re n := fun _ => by
    simp only [ownCheck, h0]
  have h8 : ∀ n, elemsCheck C { R0 with interps := is } Re n = elemsCheck C R0 Re n := fun n => by
    have hr : pairRanges C { R0 with interps := is } Re n = pairRanges C R0 Re n := by
      simp only [pairRanges, h0]
      exact congrArg (fun p => keepAll p _ _) rfl
    have hp : pairElem C { R0 with interps := is } Re n = pairElem C R0 Re n := by
      funext i
      simp only [pairElem, pairAt, h0, hr]
    simp only [elemsCheck, hp]
  have h9 : varSigCheck C ({ R0 with interps := is } : InputRead).program = varSigCheck C R0.program := by
    unfold varSigCheck InputRead.program
    cases R0.total <;> rfl
  have h11 : dataSorts C ({ R0 with interps := is } : InputRead).program Re.program =
      dataSorts C R0.program Re.program := by
    have a : fnRefs C ({ R0 with interps := is } : InputRead).program Re.program = fnRefs C R0.program Re.program := by unfold fnRefs; rfl
    unfold dataSorts
    rw [a]
    exact congrArg (fun p => keepAll p _ _) rfl
  have hty : ∀ F, interpTyCheck C F { R0 with interps := is } Re = interpTyCheck C F R0 Re := fun F => by
    unfold interpTyCheck
    rw [hr, he]
  have huc : ∀ F, unintCallOk C F { R0 with interps := is } Re = unintCallOk C F R0 Re := fun F => by
    unfold unintCallOk resultsRefCheck
    simp only [guardCheck_interps_l]
    rw [hty]
    rfl
  have hgi : ∀ F T T', genInstOk C F { R0 with interps := is } Re T T' = genInstOk C F R0 Re T T' := fun F T T' => by
    unfold genInstOk resultsRefCheck
    rw [hty]
  have hgb : ∀ F, genBelowCheck C F { R0 with interps := is } Re = genBelowCheck C F R0 Re := fun F => by
    unfold genBelowCheck genInstAt
    simp only [hgi]
    rfl
  have h10 : ∀ F, unintInterpsCheck C F { R0 with interps := is } Re = unintInterpsCheck C F R0 Re := fun F => by
    unfold unintInterpsCheck
    rw [huc, hgb]
    rfl
  have hve : varsEncCheck C ({ R0 with interps := is } : InputRead).program Re.program = varsEncCheck C R0.program Re.program := by
    dsimp only [varsEncCheck]
    rw [h11, hr, he]
  have hbg : baggedCheck C { R0 with interps := is } = baggedCheck C R0 := baggedCheck_interps C R0 is
  unfold checkVars varsChecks
  rw [hc, hve, u5, u6, hl, hp, hs, hw, ha, hx, hv, h11, h1, h2, h3, h4, h5, h6, u1, u2, i, u3, u4, h7, h8, h9, h10, hbg]

/-- `constsCheck` doesn't read the interpretations of the input. -/
theorem constsCheck_interps (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) (is : List Interpretation) :
    constsCheck C { R0 with interps := is } Re LC = constsCheck C R0 Re LC := by
  have t : ∀ gt sub ctx e, type_of ({ R0 with interps := is } : InputRead).program gt sub ctx e =
      type_of R0.program gt sub ctx e := fun _ _ _ _ => type_of_interps _ _
  simp only [constsCheck, constCerts, lamCertOf, lamCheckC, t]
  rfl

/-- `constsCheck` doesn't read the interpretations of the encoded input. -/
theorem constsCheck_interps_enc (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) (js : List Interpretation) :
    constsCheck C R0 { Re with interps := js } LC = constsCheck C R0 Re LC := by
  unfold constsCheck exactLamsCheck otherLamsCheck
  rw [fnFree_congr (P := ({ Re with interps := js } : InputRead).program) (Q := Re.program) rfl rfl]
  rfl

/-- `checkVars` doesn't read the interpretations of the encoded input. -/
theorem checkVars_interps_enc (L : BagLink) (C : Coverage) (es : List LamEntry) (G0 : List Inst) (LC : LamsCert)
    (R0 Re : InputRead) (js : List Interpretation) :
    checkVars L C es G0 LC R0 { Re with interps := js } = checkVars L C es G0 LC R0 Re := by
  have h : ∀ {N S refs T0 F P}, rangesCheck N S refs T0 F P ({ Re with interps := js } : InputRead).program =
      rangesCheck N S refs T0 F P Re.program := rangesCheck_same'
  have h' : ∀ C T0, programsCheck C T0 R0 { Re with interps := js } = programsCheck C T0 R0 Re :=
    fun _ _ => rfl
  have t : ∀ gt sub ctx e, type_of ({ Re with interps := js } : InputRead).program gt sub ctx e =
      type_of Re.program gt sub ctx e := fun _ _ _ _ => type_of_interps _ _
  have i : ∀ U G, relInstsOk ({ Re with interps := js } : InputRead).program U G =
      relInstsOk Re.program U G := fun _ _ => relInstsOk_interps _ _
  have hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 ({ Re with interps := js } : InputRead).program =
      bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program := rfl
  have hb' : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 ({ Re with interps := js } : InputRead).program =
      bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program := rfl
  have hc : coverCheck L C R0 { Re with interps := js } = coverCheck L C R0 Re := by
    simp only [coverCheck, typedVars_interps, h, h', hb', unintsOk]
  have hl : ∀ g Gi Ge Le Cc, lamsEncCheck C g R0 { Re with interps := js } Gi Ge Le Cc =
      lamsEncCheck C g R0 Re Gi Ge Le Cc := fun _ _ _ _ _ => by
    simp only [lamsEncCheck, lamsCheckC, lamCheckC, lamTypedCheck, lamDropCheck, t]
  have hp : ∀ g Gi Ge Le Cp, lamsPolyCheck C g R0 { Re with interps := js } Gi Ge Le Cp =
      lamsPolyCheck C g R0 Re Gi Ge Le Cp := fun _ _ _ _ _ => by
    simp only [lamsPolyCheck, lamPolyCheck, lamCheckC, lamTypedCheck, t]
  have hs : lamsSubstCheck C R0 { Re with interps := js } LC = lamsSubstCheck C R0 Re LC := by
    simp only [lamsSubstCheck, InputRead.program, lamCmpCheck_interps_enc (is := js) (js := Re.interps)]
    rfl
  have ha : argSortsCheck C R0.program ({ Re with interps := js } : InputRead).program = argSortsCheck C R0.program Re.program := by
    unfold argSortsCheck argInsts argLayers refInsts InstRead.of; rfl
  have hr : detInsts C R0.program ({ Re with interps := js } : InputRead).program =
      detInsts C R0.program Re.program := by unfold detInsts refInsts InstRead.of; rfl
  have he : ∀ F J, encInsts C F J R0.program ({ Re with interps := js } : InputRead).program =
      encInsts C F J R0.program Re.program := fun F J => by unfold encInsts refInsts InstRead.of; rfl
  have hw : fnsWayCheck C R0 { Re with interps := js } = fnsWayCheck C R0 Re := by
    unfold fnsWayCheck
    rw [hr]
  have hx : ∀ g Gi Ge Cc, exactLamsCheck C g R0 { Re with interps := js } Gi Ge Cc es =
      exactLamsCheck C g R0 Re Gi Ge Cc es := fun _ _ _ _ => by
    unfold exactLamsCheck otherLamsCheck
    rw [fnFree_congr (P := ({ Re with interps := js } : InputRead).program) (Q := Re.program) rfl rfl]
    rfl
  have hv : varSortsCheck C R0.program ({ Re with interps := js } : InputRead).program =
      varSortsCheck C R0.program Re.program := by unfold varSortsCheck; rfl
  have h6 : progFitCheck C.names L.inv L.bi R0.program ({ Re with interps := js } : InputRead).program =
      progFitCheck C.names L.inv L.bi R0.program Re.program := by unfold progFitCheck; rfl
  have u4 : encSigs C R0 { Re with interps := js } = encSigs C R0 Re := rfl
  have u2 : instsFitCheck C R0 { Re with interps := js } (LC.insts C R0) G0 =
      instsFitCheck C R0 Re (LC.insts C R0) G0 := by
    have hm : mergeSigsCheck C { Re with interps := js } = mergeSigsCheck C Re := by
      unfold mergeSigsCheck
      have hd : ∀ R : InputRead, (dropFunInsts C R).all isInstance = true := fun R => by
        unfold dropFunInsts; split
        · rfl
        · simp [List.all_filter]
      have e1 : ∀ gt, TypeCheck.instancesOkC ({ Re with interps := js } : InputRead).program gt (dropFunInsts C Re) =
          TypeCheck.instancesOkC Re.program gt (dropFunInsts C Re) := fun _ => by
        rw [TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance (hd Re)),
          TypeCheck.instancesOkC_eq _ _ (noAsm_of_isInstance (hd Re))]
        simp only [InputRead.program]; exact instances_ok_interps _ (hd Re)
      unfold mergeSigsAll
      simp only [t]
      exact congrArg (_ && ·) (e1 _)
    unfold instsFitCheck
    simp only [hm, i, u4]
    simp only [InputRead.program, ownInsts_interps, genCopyCheck_interps_enc (is := js) (js := Re.interps)]
    rfl
  have u6 : LC.instsE C R0 { Re with interps := js } = LC.instsE C R0 Re := rfl
  have h0 : ∀ n, checkedRanges C R0 { Re with interps := js } n = checkedRanges C R0 Re n := fun n => by
    have : ∀ m G, checkedSorts C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges
        R0.program ({ Re with interps := js } : InputRead).program n m G =
        checkedSorts C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges
          R0.program Re.program n m G := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro G
        have hd : ∀ G, checkedSortCheck C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j)
            C.ranges G R0.program ({ Re with interps := js } : InputRead).program n =
            checkedSortCheck C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges G
              R0.program Re.program n := fun _ => rfl
        simp only [checkedSorts, hd, ih]
    exact this _ _
  have h7 : ∀ n, ownCheck C R0 { Re with interps := js } n = ownCheck C R0 Re n := fun _ => by
    simp only [ownCheck, h0]
  have h8 : ∀ n, elemsCheck C R0 { Re with interps := js } n = elemsCheck C R0 Re n := fun n => by
    have hr : pairRanges C R0 { Re with interps := js } n = pairRanges C R0 Re n := by
      simp only [pairRanges, h0]
      exact congrArg (fun p => keepAll p _ _) rfl
    have hp : pairElem C R0 { Re with interps := js } n = pairElem C R0 Re n := by
      funext i
      simp only [pairElem, pairAt, h0, hr]
    simp only [elemsCheck, hp]
  have h11 : dataSorts C R0.program ({ Re with interps := js } : InputRead).program =
      dataSorts C R0.program Re.program := by
    have a : fnRefs C R0.program ({ Re with interps := js } : InputRead).program = fnRefs C R0.program Re.program := by unfold fnRefs; rfl
    unfold dataSorts
    rw [a]
    exact congrArg (fun p => keepAll p _ _) rfl
  have hty : ∀ F, interpTyCheck C F R0 { Re with interps := js } = interpTyCheck C F R0 Re := fun F => by
    unfold interpTyCheck
    rw [hr, he]
  have huc : ∀ F, unintCallOk C F R0 { Re with interps := js } = unintCallOk C F R0 Re := fun F => by
    unfold unintCallOk resultsRefCheck
    simp only [guardCheck_interps_r]
    rw [hty]
  have h9 : ∀ F, unintInterpsCheck C F R0 { Re with interps := js } = unintInterpsCheck C F R0 Re :=
    fun F => by
      simp only [unintInterpsCheck, funext (keepContract_interps C R0 Re js (some (resultBaseCheck C F))), huc]; rfl
  have hve : varsEncCheck C R0.program ({ Re with interps := js } : InputRead).program = varsEncCheck C R0.program Re.program := by
    dsimp only [varsEncCheck]
    rw [h11, hr, he]
  unfold checkVars varsChecks
  rw [hc, hve, u6, hl, hp, hs, hw, ha, hx, hv, h11, h6, u2, i, u4, h7, h8, h9, hb]

/-! ## Inputs without functions -/

/-- `contractsCheck` doesn't read the interpretations of the input. -/
theorem contractsCheck_interps (certificate : Logos.Sexp) (R0 Re : InputRead) (is : List Interpretation) :
    contractsCheck certificate { R0 with interps := is } Re = contractsCheck certificate R0 Re := by
  unfold contractsCheck
  rw [show Re = { Re with interps := Re.interps } from rfl, coverageOf_interps]
  rfl

/-- The coverage of a certificate has what its sorts with an equality need of the input: its check holds
(`Coverage.QuotOk.ofCheck`). -/
theorem quotOk_of_coverageOf {O : Oracle} (hO : O.Sound) {certificate : Logos.Sexp} {R0 Re : InputRead}
    {L : BagLink} {C : Coverage} (hC : coverageOf certificate R0 Re = some (L, C)) :
    ∃ V, C.QuotOk O R0 { Re with interps := encodedInterps certificate R0 Re } V := by
  obtain ⟨-, h⟩ := coverageOf_sound hC
  rw [← checkAt_interps' L C R0 Re (encodedInterps certificate R0 Re)] at h
  simp only [checkAt, Bool.and_eq_true] at h
  exact ⟨_, .ofCheck hO h.2⟩

/-- **The contracts of the encoded input hold** where `check` and `contractsCheck` accept it and those
of the input hold, with the interpretations `encodedInterps`. -/
theorem contractsHold_encoded {O : Oracle} (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    {certificate : Logos.Sexp}
    {R0 Re : InputRead} (hcc : contractsCheck certificate R0 Re = true) (hC0 : R0.ContractsHold O) :
    InputRead.ContractsHold O { Re with interps := encodedInterps certificate R0 Re } := by
  unfold contractsCheck at hcc
  split at hcc
  · next L C hC =>
    have hi : ({ Re with interps := encodedInterps certificate R0 Re } : InputRead).interps =
        addedInterps C.names C.plain.sig { Re with interps := encodedInterps certificate R0 Re } := by
      simp only [encodedInterps, hC]
      rfl
    obtain ⟨hok, h⟩ := coverageOf_sound hC
    rw [← checkAt_interps' L C R0 Re (encodedInterps certificate R0 Re)] at h
    simp only [checkAt, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨-, -⟩, hun⟩, hsc⟩, h⟩ := h
    obtain ⟨hFs0, hT, hB⟩ := coverCheck_base hO hTW hok h (.of_eq hi) (.ofCheck hO h)
    have hFs : C.FunsIn O R0.program ({ Re with interps := encodedInterps certificate R0 Re } : InputRead).program
        (elemTy C.elems) :=
      ⟨hFs0.1, fun f is _ _ hl => by simp [CSig.sig, hun, entryAt] at hl, hFs0.2⟩
    exact contractsHold_of_keep (Sig.Extends.refl _) hB (sigOk_sound hok.1) (Coverage.funs hok hsc hFs) hR hTW
      (hT _) (rb := none) (fun _ h => by cases h) hC0
      (by simpa only [funext (keepContract_interps C R0 Re (encodedInterps certificate R0 Re) none)] using hcc)
  · cases hcc

/-- **The input of a certificate that `check` accepts has no solution, where the encoded input has
none** with typed interpretations of merges of maps, at interpretations of the input under which its
contracts hold. -/
theorem no_solution_of_encoded {O : Oracle} (hO : O.Sound) (hR : O.Respects) {certificate : Logos.Sexp}
    {R0 Re : InputRead}
    (hTA : O.Answered) (hTW : O.AdmitsAll { Re with interps := encodedInterps certificate R0 Re }.program)
    (h : check certificate R0 Re = true) (hcc : contractsCheck certificate R0 Re = true)
    (ht : mergesOnlyCheck (fun _ => true) Re (encodedInterps certificate R0 Re) = true) (is : List Interpretation)
    (hC0 : InputRead.ContractsHold O { R0 with interps := is })
    (hno : InputRead.InterpsTyped O { Re with interps := encodedInterps certificate R0 Re } →
      ∀ vs, ¬ InputSolution O { Re with interps := encodedInterps certificate R0 Re } vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  intro vs hs
  rw [← check_interps _ _ _ is] at h
  rw [← contractsCheck_interps _ _ _ is] at hcc
  obtain ⟨vs', hs'⟩ := solution_encoded hO hTA h
    (fun _ _ hC => quotOk_of_coverageOf hO hC) hs
  have hC := contractsHold_encoded hO hTA hR hcc hC0
  rw [encodedInterps_interps_input] at hs' hC
  exact hno (interpsTyped_of_merges hO (fun K V _ _ _ _ _ _ _ _ => hTW _ _) ht hC) vs' hs'

/-! ## The check of a certificate -/

/-- The types of functions in those of the uninterpreted functions of the coverage: of those with type
parameters, at the elements of the coverage that hold no bags, where `genBelowCheck` checks them. -/
def unintKinds (C : Coverage) (R0 : InputRead) : List (Ty × Kind) :=
  let kindsAt (t : Ty) : List (Ty × Kind) := match pkind C [] (erase t) with
    | some k => fnKindsIn (elemTy C.elems) C.elems (erase t) k
    | none => []
  C.sig.unint.flatMap fun u => match unintTyOf R0 u.1 with
    | some t => kindsAt t
    | none => match unintTParams C u.1, unintTyAt R0 u.1 with
      | some xs, some (ys, t) => (tuplesOf (List.range (top C)) xs.length).flatMap fun is =>
        let tps := is.map (elemTy C.elems)
        if noBags C.names tps then kindsAt (tyAt (ys.zip tps) t) else []
      | _, _ => []

/-- The types of functions in those of the variables of the coverage. -/
def varKinds (C : Coverage) : List (Ty × Kind) :=
  C.varFns.flatMap fun (Te, _, k, t, _) => fnKindsIn (elemTy C.elems) Te (erase t) k

/-- The types of functions in those of the variables that the lambdas of the input capture. A lambda of a
function with type parameters may capture a function on values of a type parameter, which the lambda's
closures at the types of `exactFns` carry, so that this type of functions is one of them too. -/
def capKinds (C : Coverage) (R0 : InputRead) : List (Ty × Kind) :=
  (inputLams R0).flatMap fun
    | .LambdaEntry ps b ctx => (capturedKinds C ps b ctx).flatMap fun (x, k) =>
      match ctx_type ctx x with
      | some t => fnKindsIn (elemTy C.elems) C.elems (erase t) k
      | none => []

/-- Whether the components `Ts` are those of `ts` without their refinements, or also without those inside
them. -/
def compsReadAs : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, T :: Ts => (tyEq (match t with | .RefinementType _ b _ => b | t => t) T || tyEq (erase t) T) &&
      compsReadAs ts Ts
  | _, _ => false

/-- Whether the checker reads a variable of the tuple type `t` as one of the tuple `T`, whose components have no
refinements, and the refinements as a constraint of the input (`Inox.Joined.varRefs`): those inside a component, such
as the refinement of the parameter of a function, stay in its type. -/
def readAs (t T : Ty) : Bool := match t, T with
  | .SigmaType ps u, .TupleType Ts => compsReadAs (param_types ps ++ [u]) Ts
  | .TupleType ts, .TupleType Ts => compsReadAs ts Ts
  | _, _ => false

/-- The types of the variables of the two inputs that the checker reads without the refinements of their
components (`readAs`), for `Coverage.varFns`. -/
def tupleReadings (C : Coverage) (R0 Re : InputRead) : List (Types × List (Id × Kind) × Kind × Ty × Ty) :=
  (R0.typedVars.zip Re.typedVars).filterMap fun ((_, T), (_, U)) =>
    if C.varTypes.any fun q => tyEq q.2.2.2.1 T && tyEq q.2.2.2.2 U then none else
      (C.varTypes.find? fun q => readAs q.2.2.2.1 T && readAs q.2.2.2.2 U).map fun (Te, _, k, _, _) => (Te, [], k, T, U)

/-- The coverage `C` of the input `R0` with the types of its variables that hold functions and those of its
uninterpreted functions, and with `caps` those of the variables that its lambdas capture (`capKinds`), where its
checks hold. Its quantifiers range over functions only with `quants`, and otherwise
over types with refinements but no functions. The elements `own` of the types of functions are all those whose values
in the encoded input `Re` are typed where they check, and `pairs` those that relate to typed values; `fullSorts` are the sorts with functions of which
this holds. `bagged` lists the type parameters that the bodies of the functions compare (`baggedOf`). -/
def varsCover (C : Coverage) (R0 Re : InputRead) (quants : Bool) (caps : Bool := false) : Coverage :=
  let fns := if quants then C.sig.fns else
    C.sig.fns.filter fun (_, k, t, _) => !tyEq (erase t) t && foKind (fun _ => true) k
  let C := { C with sig := { C.sig with fns := fns }, varFns := C.varTypes ++ tupleReadings C R0 Re }
  let G := checkedRanges C R0 Re ownFuel
  let C := { C with
    own := (List.range C.sig.elems.length).filter (checkedAt C G ownFuel)
    pairs := (List.range C.sig.elems.length).filter (pairElem C R0 Re ownFuel) }
  let C := { C with fnKinds := C.fnKinds ++ varKinds C ++ unintKinds C R0 ++ if caps then capKinds C R0 else [] }
  gate { C with fullSorts := fullSortsOf C R0.program Re.program, bagged := baggedOf C R0, erased := erasedBoth R0 Re }

theorem varsCover_ok (C : Coverage) (R0 Re : InputRead) (quants caps : Bool) :
    (varsCover C R0 Re quants caps).Ok := gate_ok _

/-- The encoded input `Re` with the interpretations of merges of maps of the coverage `C`. -/
def withMerges (C : Coverage) (Re : InputRead) : InputRead :=
  { Re with interps := addedInterps C.names C.plain.sig Re }

/-- The coverage of the input `R0` of the certificate, where `checkVars` accepts it with the encoded input `Re`:
one whose quantifiers don't range over functions, if there is one, so that the refutation of the encoded
input may take that every function is admitted. It first looks for one without types of functions where
the encoded program admits only encodings (`exactFns`), as only these give an encoded input to refute where
every function is admitted, then for any, and then for one with the types of the functions that lambdas
capture (`capKinds`). -/
def varsOf (certificate : Logos.Sexp) (R0 Re : InputRead) : Option (BagLink × Coverage) :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L =>
    [(false, false, false), (true, false, false), (false, false, true), (true, false, true), (false, true, true),
        (true, true, true)].findSome? fun (quants, caps, exact) =>
      coversFirst (Inox.Input.readInput (unintsAsVars certificate) (some L.N)).withGenerics fun C0 =>
      let C := varsCover C0 R0 Re quants caps
      let Re := withMerges C Re
      if checkVars L C (admEntries C R0 Re) (funInsts R0 Re) (lamsCertOf C R0 Re) R0 Re && (exact || (exactFns C).isEmpty) &&
          constsCheck C R0 Re (lamsCertOf C R0 Re)
      then some (L, C) else none
  | none => none

theorem varsOf_sound {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) : C.Ok ∧
      checkVars L C (admEntries C R0 (withMerges C Re)) (funInsts R0 (withMerges C Re)) (lamsCertOf C R0 (withMerges C Re)) R0
        (withMerges C Re) = true := by
  unfold varsOf at h
  split at h
  · obtain ⟨⟨quants, caps, exact⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨C0, -, h⟩ := coversFirst_some h
    simp only at h
    split at h
    · next h1 =>
      cases h
      simp only [Bool.and_eq_true] at h1
      exact ⟨varsCover_ok _ _ _ _ _, h1.1.1⟩
    · cases h
  · cases h

/-- The constant lambdas of the quantifier steps of the encoded input of `varsOf` are encodings of those of the input. -/
theorem varsOf_consts {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) :
    constsCheck C R0 (withMerges C Re) (lamsCertOf C R0 (withMerges C Re)) = true := by
  unfold varsOf at h
  split at h
  · obtain ⟨⟨quants, caps, exact⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨C0, -, h⟩ := coversFirst_some h
    simp only at h
    split at h
    · next h1 =>
      cases h
      simp only [Bool.and_eq_true] at h1
      exact h1.2
    · cases h
  · cases h

/-- The lambdas of the functions of the input are encoded by `lamsCertOf`. -/
theorem lamsCertOf_lams (C : Coverage) (R0 Re : InputRead) {e : LambdaEntry} (h : e ∈ funLamsC R0) :
    e ∈ (lamsCertOf C R0 Re).lams := by
  obtain ⟨ps, b, ctx⟩ := e
  simp only [LamsCert.lams, lamsCertOf, List.map_map, List.mem_append, List.mem_map, List.mem_filter]
  cases hc : entryClosed ps b ctx
  · exact .inr ⟨_, ⟨h, by simp [hc]⟩, rfl⟩
  · exact .inl ⟨_, ⟨h, hc⟩, rfl⟩

/-- The entries of the certificate of the lambdas of the input are lambdas of the input. -/
theorem allCerts_lamsCertOf (C : Coverage) (R0 Re : InputRead) {e : LambdaEntry}
    (h : e ∈ (lamsCertOf C R0 Re).allCerts.map Prod.fst) : e ∈ certLams C R0 := by
  simp only [LamsCert.allCerts, lamsCertOf, List.map_map, List.map_append, List.mem_append, List.mem_map,
    List.mem_filter] at h
  rcases h with (⟨⟨_, _, _⟩, ⟨h, -⟩, rfl⟩ | ⟨⟨_, _, _⟩, ⟨h, -⟩, rfl⟩) | ⟨⟨_, _, _⟩, h, rfl⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

/-- An oracle that admits no closures without a type check lists only lambdas of any input: that of the
semantics is one (`lamsIn_intended`). -/
theorem lamsIn_of_nil {O : Oracle} {P : Program} (h : O.lambdas P = []) (Ls : List LambdaEntry) :
    O.LamsIn P Ls := fun ps b ctx hm => by
  rw [h] at hm
  simp [mem_lambda] at hm

theorem lamsIn_intended (P : Program) (Ls : List LambdaEntry) : Oracle.intended.extVariant.LamsIn P Ls :=
  lamsIn_of_nil rfl Ls

/-- The encoded input `Re` with the interpretations of the solution: those of merges and the encodings of those of
`R0`. -/
noncomputable def withInterps (C : Coverage) (R0 Re : InputRead) : InputRead :=
  { Re with interps := allInterps C R0 Re }

/-- `refinedIn` of the encoded input with the interpretations of the solution is the encoded input of `refinedIn`
with them. -/
theorem refinedIn_withInterps (C : Coverage) (R0 Re : InputRead) (js : List Interpretation) :
    refinedIn C { R0 with interps := js } (withInterps C { R0 with interps := js } Re) =
      { refinedIn C R0 Re with interps := allInterps C { R0 with interps := js } Re } := by
  have e : guardCheck C { R0 with interps := js } (withInterps C { R0 with interps := js } Re) =
      guardCheck C R0 Re := by
    funext f
    rw [withInterps, guardCheck_interps_r, guardCheck_interps_l]
  unfold refinedIn
  rw [e]
  rfl

/-- **The input of a certificate that `varsOf` accepts has no solution, whatever its interpretations are
where they are typed, where the encoded input has none** under the oracles that admit every function or, where
quantifiers range over functions or functions take functions, those that admit its lambdas, for all typed
interpretations, given that these are of the types of its uninterpreted functions
(`InterpsDeclared`), that the oracle lists for the input its lambdas and admits them (`hin`), and that evaluation keeps
closures admissible in the encoded program. -/
theorem no_solution_of_varsOf {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTA : O.Answered) (hTW : ∀ Q, O.AdmitsAll Q) {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (is : List Interpretation)
    (hid : InterpsDeclared { R0 with interps := is })
    {Li : List LambdaEntry}
    (hL : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas ({ R0 with interps := is } : InputRead).program) = true →
      LambdaEntry.LambdaEntry ps b ctx ∈ funLamsC R0 ∨ LambdaEntry.LambdaEntry ps b ctx ∈ Li)
    (hLi : ∀ gt, instances_ok ({ R0 with interps := is } : InputRead).program gt gt = true → ∀ ps b tys,
      declared_params R0.sorts (env_subst O tys) = true →
      LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) ({ R0 with interps := is } : InputRead).program gt Li
        (QLDS O ({ R0 with interps := is } : InputRead).program (withInterps C { R0 with interps := is } Re).program
          ((lamsCertOf C R0 (withMerges C Re)).entries ++
            nonPureEntries (withInterps C { R0 with interps := is } Re).program) R0.sorts C.names (sigOf C)) ps b tys)
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hGd : GuardsOk C { R0 with interps := is } Re)
    (hQ : InterpsQuantOk C { R0 with interps := is })
    (hQS : InterpsQSkel { R0 with interps := is })
    (hGP : ∀ f, guardCheck C { R0 with interps := is } (withInterps C { R0 with interps := is } Re) f = true →
      pure_expr R0.sorts (inBody { R0 with interps := is } f) = true)
    {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)
      ((lamsCertOf C R0 (withMerges C Re)).entries ++ nonPureEntries (withInterps C { R0 with interps := is } Re).program)) C { R0 with interps := is }
      (withInterps C { R0 with interps := is } Re) plain)
    (hkS : InKeeps (varOracle O C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)
      ((lamsCertOf C R0 (withMerges C Re)).entries ++ nonPureEntries (withInterps C { R0 with interps := is } Re).program)) C { R0 with interps := is }
      (withInterps C { R0 with interps := is } Re) plainS)
    (hKA : KeepsAdmitted (varOracle O C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)
      ((lamsCertOf C R0 (withMerges C Re)).entries ++ nonPureEntries (withInterps C { R0 with interps := is } Re).program)) (withInterps C { R0 with interps := is } Re).program)
    (hin : exactFns C ≠ [] → O.AdmitsTyped ({ R0 with interps := is } : InputRead).program
      ((certLams C R0 ++ Inox.Joined.constLamsOf (R0.simps.map Prod.fst)).map fun
        | .LambdaEntry ps b ctx => (ps, b, ctx)))
    (hno : ∀ O1 : Oracle, O1.Sound → O1.Answered → (∀ Q, (exactFns C ≠ [] → progPartial Re.program = false) → O1.TypingWF Q) →
      (exactFns C = [] → ∀ Q, O1.NoOpaque Q) →
      O1.Respects → O1.ExtCoherent → KeepsAdmitted O1 (withInterps C { R0 with interps := is } Re).program →
      (exactFns C ≠ [] → O1.AdmitsLams (withInterps C { R0 with interps := is } Re).program
        (admEntries C R0 Re ++ Re.constEntries) ∧
        CarriesLams O O1 C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) { R0 with interps := is }
          (withInterps C { R0 with interps := is } Re) ((lamsCertOf C R0 (withMerges C Re)).insts C R0)
          ((lamsCertOf C R0 (withMerges C Re)).instsE C R0 Re) (lamsCertOf C R0 (withMerges C Re)).allCerts (admEntries C R0 Re)) →
      ResAdm O1 (withInterps C { R0 with interps := is } Re).program →
      InputRead.InterpsTyped O1 (refinedIn C { R0 with interps := is } (withInterps C { R0 with interps := is } Re)) →
        ∀ vs, ¬ InputSolution O1 (withInterps C { R0 with interps := is } Re) vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  have hv0 := h
  obtain ⟨hok, h⟩ := varsOf_sound h
  rw [← checkVars_interps _ _ _ _ _ _ _ is, withMerges, checkVars_interps_enc,
    ← checkVars_interps_enc _ _ _ _ _ _ _ (allInterps C { R0 with interps := is } Re)] at h
  have := hKA
  simp only [withMerges, withInterps] at this
  have hcc := varsOf_consts hv0
  rw [← constsCheck_interps _ _ _ _ is, withMerges, constsCheck_interps_enc,
    ← constsCheck_interps_enc _ _ _ _ (allInterps C { R0 with interps := is } Re)] at hcc
  refine no_solution_of_checkVars (Li := Li) hO hR hE hTA hTW hok (allInterps_interps_r _ _ _ _).symm h hid ?_ ?_ hit hQ
    (guardsOk_interps_r _ hGd) hQS hGP hk hkS
    (fun hx ps b ctx hl => hin hx ps b ctx ?_) ?_ (fun hx ps b ctx hl => hin hx ps b ctx ?_)
    fun O1 h1 h2 h3 h9 h4 h8 h5 h6 h7 => hno O1 h1 h2
      (fun Q hp => h3 Q fun hx => by
        have := hp hx
        rw [progPartial_program] at this ⊢
        exact this) h9 h5 h6 h7 h4 h8
  · exact fun ps b ctx hm => (hL ps b ctx hm).imp_left (lamsCertOf_lams C R0 (withMerges C Re))
  · exact hLi
  · obtain ⟨⟨⟨_, _, _⟩, c⟩, hm, e⟩ := List.mem_map.1 hl
    cases e
    have hm := allCerts_lamsCertOf C R0 (withMerges C Re) (List.mem_map_of_mem (f := Prod.fst) hm)
    exact List.mem_map.2 ⟨_, List.mem_append_left _ hm, rfl⟩
  · exact hcc
  · obtain ⟨⟨⟨_, _, _⟩, c⟩, hm, e⟩ := List.mem_map.1 hl
    cases e
    have hm := List.mem_map_of_mem (f := Prod.fst) hm
    rw [constCerts_fst] at hm
    exact List.mem_map.2 ⟨_, List.mem_append_right _ hm, rfl⟩

end Inox.BagInput
