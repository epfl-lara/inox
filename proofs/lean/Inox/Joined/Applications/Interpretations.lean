/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.TypingSymbols
public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassClo
public import Inox.Joined.LamTREval
public import Inox.Joined.Read
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.WitsAt
public import Inox.Joined.InstTyping
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.Admissible
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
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

-- the signature of a link doesn't depend on the interpretations, which `Link.rtypSym` doesn't read
unseal Link.rtypSym

section Interps
variable (R : InputRead) (is : List Interpretation)
theorem wkeys_interps (L : Link) : L.wkeys { R with interps := is } = L.wkeys R := rfl
theorem dlc_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck { R with interps := is } L P M = dataLinkCheck R L P M := rfl
theorem keptPairs_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    keptPairs { R with interps := is } L P M = keptPairs R L P M := rfl
theorem refs_interps (L : Link) : L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.instIds, Link.fieldRef]
theorem fb_interps (r : TermSteps) (L : Link) :
    freeBodies { R with interps := is } r L = freeBodies R r L := rfl
theorem lp_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram; rw [refs_interps, fb_interps]
theorem final_interps : InputRead.final { R with interps := is } = R.final := rfl
theorem finals_interps : InputRead.finals { R with interps := is } = R.finals := rfl
theorem typings_interps : typings { R with interps := is } = typings R := rfl
theorem exs_interps : Link.exs { R with interps := is } = Link.exs R := rfl
theorem wits_interps (L : Link) : L.wits { R with interps := is } = L.wits R := rfl
theorem falseQ_interps (S : LSig) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (τok : TypGuards) (cg : Wits) (ω : List (Id × Id)) :
    falseQ S { R with interps := is } L D Sq Γt τok cg ω = falseQ S R L D Sq Γt τok cg ω := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext Γ Δ e b'
    unfold falseQ
    simp only [ih, fkR_interps]
    rfl
mutual
theorem argN_interps (L : Link) : ∀ T : Ty, L.argN { R with interps := is } T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_interps L T]
  | .TupleType Ts => by simp only [Link.argN, argNs_interps L Ts]
  | .SetType E => by simp only [Link.argN, argN_interps L E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_interps L B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl
theorem argNs_interps (L : Link) : ∀ Ts : List Ty,
    L.argNs { R with interps := is } Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_interps L T, argNs_interps L Ts]
end
theorem argC_interps (L : Link) : L.argC { R with interps := is } = L.argC R := by
  funext T; simp only [Link.argC, argN_interps]
theorem laTy_interps (L : Link) : L.laTy { R with interps := is } = L.laTy R := by
  have h : L.capTy { R with interps := is } = L.capTy R := by
    funext T; simp only [Link.capTy, argN_interps]; rfl
  funext c x; unfold Link.laTy; simp only [h, argN_interps]; rfl

theorem laCheck_interps (r : TermSteps) (L : Link) : laCheck { R with interps := is } r L = laCheck R r L := by
  funext c p; unfold laCheck; simp only [laTy_interps]; rfl

theorem lamFree_interps (r : TermSteps) (L : Link) : lamFree { R with interps := is } r L = lamFree R r L := by
  funext p; unfold lamFree; simp only [laCheck_interps]; rfl

theorem lamCheck_interps (L : Link) : lamCheck { R with interps := is } L = lamCheck R L := by
  funext p; unfold lamCheck; simp only [Link.laCtx, laTy_interps]; rfl

theorem lrCheck_interps (L : Link) : lrCheck { R with interps := is } L = lrCheck R L := by
  funext p; unfold lrCheck lrNamed; simp only [Link.laCtx, laTy_interps, simpAlike_interps]; rfl

theorem lcCheck_interps (r : TermSteps) (L : Link) : lcCheck { R with interps := is } r L = lcCheck R r L := by
  funext p; unfold lcCheck; simp only [Link.laCtx, laTy_interps, laCheck_interps]; rfl

theorem lfCheck_interps (r : TermSteps) (L : Link) : lfCheck { R with interps := is } r L = lfCheck R r L := by
  funext p; unfold lfCheck; simp only [Link.laCtx, laTy_interps]; rfl

theorem app_interps (r : TermSteps) (L : Link) (x g : Id) :
    appCheckL { R with interps := is } r L x g = appCheckL R r L x g := by
  unfold appCheckL appCheckT appCheck
  simp only [argC_interps]
  rfl
theorem rapp_interps (r : TermSteps) (L : Link) :
    rappCheck { R with interps := is } r L = rappCheck R r L := by
  funext x g; unfold rappCheck; simp only [argC_interps]; rfl
theorem gt_interps (r : TermSteps) (L : Link) :
    gtCheck { R with interps := is } r L = gtCheck R r L := by
  funext p; unfold gtCheck; simp only [argC_interps]; rfl
theorem wa_interps (r : TermSteps) (L : Link) :
    waCheck { R with interps := is } r L = waCheck R r L := by
  funext p; unfold waCheck; simp only [argC_interps]; rfl
theorem unints_interps (r : TermSteps) (L : Link) :
    unintsCheck { R with interps := is } r L = unintsCheck R r L := by
  have hi : L.rkInsts { R with interps := is } = L.rkInsts R := by
    funext D
    unfold Link.rkInsts
    rfl
  have hd : deepParOk { R with interps := is } r L = deepParOk R r L := by
    have h : deepSort { R with interps := is } r L = deepSort R r L := by
      funext T A
      simp only [deepSort, argN_interps, hi]
      rfl
    funext T
    simp only [deepParOk, h]
    rfl
  have hg : guardSortsOk { R with interps := is } r L = guardSortsOk R r L := by
    simp only [guardSortsOk, hd]
    rfl
  simp only [unintsCheck, hg]
  rfl
end Interps

theorem sig_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.sig { R with interps := is } = L.sig R := rfl

theorem ds_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ds { R with interps := is } = L.ds R := rfl

theorem invLowFn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFn { R with interps := is } r L = invLowFn R r L := rfl

theorem refPar_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refPar { R with interps := is } = L.refPar R := by
  funext T; simp only [Link.refPar, argC_interps]; rfl

theorem invLowFnA_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFnA { R with interps := is } r L = invLowFnA R r L := rfl

theorem refsOf_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refsOf { R with interps := is } = L.refsOf R := by
  unfold Link.refsOf; simp only [refPar_interps]; rfl

theorem funCheck_interps (S : LSig) (R : InputRead) (is : List Interpretation) :
    funCheck S { R with interps := is } = funCheck S R := rfl

theorem rfreeOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) :
    ∀ n L, Link.rfreeOf { R with interps := is } r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, sig_interps, fb_interps, funCheck_interps, rfreeOf_interps R is r n]

theorem withRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.withRefs { R with interps := is } r = L.withRefs R r := by
  simp only [Link.withRefs, refsOf_interps, rfreeOf_interps]

theorem ctx_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ctx { R with interps := is } = L.ctx R := rfl

theorem unfTypingOk_interps (R : InputRead) (is : List Interpretation) (L : Link) (tv : Id → Bool)
    (Γ : Id → Option (Expr × LK)) (ps : List PartDef) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      unfTypingOk { R with interps := is } L tv Γ ps n es T κ a = unfTypingOk R L tv Γ ps n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : unfTypingOk { R with interps := is } L tv Γ ps n = unfTypingOk R L tv Γ ps n := by
      funext es T κ a; exact unfTypingOk_interps R is L tv Γ ps n es T κ a
    unfold unfTypingOk
    simp only [ih]
    unfold aboutPath leafTypingOk typFnLeafOk typFnsSimple testAt refTypingOk plainOk InputRead.sorted
    rfl

theorem depTy_interps (R : InputRead) (is : List Interpretation) :
    ∀ n p, depTy { R with interps := is } n p = depTy R n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold depTy
    simp only [depTy_interps R is n]
    rfl

theorem pathTy_interps (R : InputRead) (is : List Interpretation) (n : Nat) (p : Expr) :
    pathTy { R with interps := is } n p = pathTy R n p := by
  simp only [pathTy, depTy_interps]

theorem pathsTo_interps (R : InputRead) (is : List Interpretation) (L : Link) (S : LSig)
    (Γ : Id → Option (Expr × LK)) :
    ∀ n e, pathsTo { R with interps := is } L S Γ n e = pathsTo R L S Γ n e
  | 0, _ => rfl
  | n + 1, e => by
    have h : pathSels { R with interps := is } = pathSels R := by
      funext p; simp only [pathSels, depTy_interps]
    unfold pathsTo
    simp only [pathsTo_interps R is L S Γ n, h]

theorem pathTypedIn_interps (R : InputRead) (is : List Interpretation) (ok : Ty → LK → Bool) (L : Link) (S : LSig)
    (Γ : Id → Option (Expr × LK)) :
    pathTypedIn { R with interps := is } ok L S Γ = pathTypedIn R ok L S Γ := by
  funext g e
  simp only [pathTypedIn, pathsTo_interps, pathTy_interps]

theorem depTypedIn_interps (R : InputRead) (is : List Interpretation) (ok : Ty → LK → Bool) (L : Link) (S : LSig)
    (Γ : Id → Option (Expr × LK)) :
    depTypedIn { R with interps := is } ok L S Γ = depTypedIn R ok L S Γ := by
  funext g e
  simp only [depTypedIn, pathsTo_interps, depTy_interps]

theorem pathTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    pathTypedAsm { R with interps := is } L = pathTypedAsm R L := by
  funext g e
  exact congrFun (congrFun (pathTypedIn_interps R is (L.fnKindOk R) L _ _) g) e

theorem witTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    witTypedAsm { R with interps := is } L = witTypedAsm R L := by
  funext g e
  have h : ∀ y T, pathTypedIn (InputRead.only { R with interps := is } y T)
      (L.fnKindOk { R with interps := is }) L = pathTypedIn (R.only y T) (L.fnKindOk R) L :=
    fun y T => by funext S Γ; exact pathTypedIn_interps (R.only y T) is (L.fnKindOk R) L S Γ
  have h' : ∀ y T, depTypedIn (InputRead.only { R with interps := is } y T)
      (L.fnKindOk { R with interps := is }) L = depTypedIn (R.only y T) (L.fnKindOk R) L :=
    fun y T => by funext S Γ; exact depTypedIn_interps (R.only y T) is (L.fnKindOk R) L S Γ
  simp only [witTypedAsm, h, h']
  rfl

theorem typGuards_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typGuards { R with interps := is } r L = typGuards R r L := by
  funext Γ x T g
  simp only [typGuards, witTypedAsm_interps, unfTypingOk_interps]
  rfl

theorem depTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    depTypedAsm { R with interps := is } L = depTypedAsm R L := by
  funext g e
  simp only [depTypedAsm, depTypedIn_interps]
  rfl

theorem typedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) (Γs : List (Id × Ty)) :
    typedAsm { R with interps := is } L Γs = typedAsm R L Γs := by
  funext a
  unfold typedAsm
  simp only [unfTypingOk_interps, pathTypedAsm_interps, witTypedAsm_interps, depTypedAsm_interps]
  unfold fnTypedAsm refTypedAsm setTypingAsm refTypingAt
  rfl

theorem droppedOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (Γs : List (Id × Ty)) (hd ok : Expr → Bool) :
    droppedOk { R with interps := is } r L Γs hd ok = droppedOk R r L Γs hd ok := by
  funext q; simp only [droppedOk, heldConds, heldQuants, typedAsm_interps]
  rfl

theorem lowerOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOk { R with interps := is } L M = lowerOk R L M := rfl

theorem guardTab_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.guardTab { R with interps := is } r = L.guardTab R r := by
  funext T
  unfold Link.guardTab
  rw [show L.tabSort { R with interps := is } r = L.tabSort R r from rfl,
    show L.tabRight { R with interps := is } r = L.tabRight R r from rfl,
    show L.witDs { R with interps := is } = L.witDs R from rfl,
    show L.sig { R with interps := is } = L.sig R from rfl]

theorem guardFn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.guardFn { R with interps := is } r = L.guardFn R r := rfl

theorem guardElem_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.guardElem { R with interps := is } r = L.guardElem R r := by
  funext T
  unfold Link.guardElem
  rw [guardTab_interps, guardFn_interps]
  rfl

theorem lowerConsWBy_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (rft rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) :
    lowerConsWBy rft rfm { R with interps := is } L = lowerConsWBy rft rfm R L := by
  funext M gs cs q'
  unfold lowerConsWBy
  simp only [sig_interps, ctx_interps]
  rfl

theorem lowerOkW_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOkW { R with interps := is } r L M = lowerOkW R r L M := by
  funext q'
  unfold lowerOkW lowerConsW
  simp only [lowerConsWBy_interps, guardElem_interps, typings_interps]
  rfl

theorem lowM_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lowM { R with interps := is } r L = lowM R r L := rfl

theorem pathsFrom_interps (R : InputRead) (is : List Interpretation) :
    ∀ n p, pathsFrom { R with interps := is } n p = pathsFrom R n p
  | 0, _ => rfl
  | n + 1, p => by
    have h : pathsFrom { R with interps := is } n = pathsFrom R n :=
      funext (pathsFrom_interps R is n)
    simp only [pathsFrom, pathSels, depTy_interps, h]

theorem depsOn_interps (R : InputRead) (is : List Interpretation) :
    depsOn { R with interps := is } = depsOn R := by
  funext δ; simp only [depsOn, depTy_interps]

theorem heldFacts_interps (R : InputRead) (is : List Interpretation) :
    InputRead.heldFacts { R with interps := is } = R.heldFacts := by
  simp only [InputRead.heldFacts, pathTypings, typings_interps, final_interps, pathsFrom_interps,
    depTy_interps, depsOn_interps]

theorem nsQ_interps (R : InputRead) (is : List Interpretation) : nsQ { R with interps := is } = nsQ R := by
  unfold nsQ
  simp only [decided_interps]
  rfl

theorem sorted_interps (R : InputRead) (is : List Interpretation) :
    { R with interps := is }.sorted = R.sorted := rfl

theorem qdOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    qdOf { R with interps := is } r L = qdOf R r L := rfl

theorem guardOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    guardOk { R with interps := is } r L = guardOk R r L := by
  funext q'
  unfold guardOk
  simp only [nsQ_interps, sorted_interps, qdOf_interps, sig_interps, ctx_interps, keptPairs_interps, lp_interps,
    heldFacts_interps, exs_interps, typGuards_interps, typedAsm_interps]
  rfl

theorem guardOkN_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    ∀ n, guardOkN { R with interps := is } r L n = guardOkN R r L n := by
  intro n; unfold guardOkN; rw [guardOk_interps]

theorem lowerQuant_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerQuant { R with interps := is } r L M = lowerQuant R r L M := by
  funext e q'
  unfold lowerQuant lowerConsW
  simp only [lowerConsWBy_interps, guardElem_interps]
  rfl

theorem truth_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (y : Id) : L.truth { R with interps := is } r y = L.truth R r y := rfl

theorem truthVarOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    truthVarOf { R with interps := is } r L = truthVarOf R r L := rfl

theorem plowIn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowIn { R with interps := is } r L = plowIn R r L := by
  funext A c q q'
  unfold plowIn
  simp only [sig_interps, fkR_interps]

theorem freeElem_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.freeElem { R with interps := is } r = L.freeElem R r := rfl

/-- A variable in scope of the parameters `tps` of a quantifier of the query is one of them, or a
variable of the query. -/
theorem lookup_freshP {L : Link} {Γt tps : List (Id × Ty)} (h : tps.all (freshP L Γt) = true) {y : Id}
    (hy : ((tps ++ Γt).lookup y).isSome = true) :
    (Γt.lookup y).isSome = true ∨ ∃ p ∈ tps, p.1 = y ∧ freshP L Γt p = true := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hy
  rcases List.mem_append.mp (Inox.Lowered.mem_of_lookup hT) with hm | hm
  · exact .inr ⟨_, hm, rfl, List.all_eq_true.mp h _ hm⟩
  · refine .inl ?_
    cases hl : Γt.lookup y with
    | some _ => rfl
    | none => simpa using List.lookup_eq_none_iff.mp hl _ hm

theorem mem_param_ids_pparam {x : Id} : ∀ {ps : List Param}, x ∈ param_ids ps →
    ∃ p ∈ ps, (pparam p).1 = x
  | [], h => by simp [param_ids] at h
  | .Param y T :: ps, h => by
    simp only [param_ids, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, .head _, rfl⟩
    · obtain ⟨p, hp, he⟩ := mem_param_ids_pparam h
      exact ⟨p, .tail _ hp, he⟩

/-- What `quantP` checks. -/
theorem quantP_spec {R : InputRead} {r : TermSteps} {L : Link} {e e' : Expr}
    (h : quantP R r L e e' = true) :
    ∃ ps' b', e' = .PropAssume (.Forall ps' b') (.BooleanLiteral true) ∧
      ((ps'.all (fun p => (witKind (pparam p).2).isSome || qdTy (qdOf R r L) (pparam p).2 ||
        tupTy (pparam p).2) = true ∧
      ∃ sk, (sk = true → (L.sig R).loose = false) ∧ trueCheck (L.sig R) sk (quantBody R r L (ps'.map pparam))
        (keptPairs R L (linkProgram R r L) L.sortPairs)
        (fwits e ps' ++ L.ω) (ps'.map pparam) (nsQ R) 1000 (shadow (L.ctx R) (param_ids ps')) e b' = true) ∨
      ∃ ps b ks gs b'' γ, e = .Forall ps b ∧ Inox.FMono.propForm b = true ∧
        guardedParams (L.sig R) (lowM R r L) L.tys (L.guardElem R r) (L.freeElem R r) γ ps
          (param_ids ps') = some (ps', ks, gs) ∧ (param_ids ps').Nodup ∧
        b' = underGuards (guardsE (param_ids ps') gs) b'' ∧
        quantBody R r L (ps'.map pparam) (forallsCtx (L.ctx R) (param_ids ps) (param_ids ps') ks) b b'' =
          true) := by
  unfold quantP at h
  dsimp only at h
  generalize keptPairs R L (linkProgram R r L) L.sortPairs = M
    at h ⊢
  split at h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨sk, -, ht⟩ := List.any_eq_true.mp h.2
      obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.mp ht
      exact ⟨_, _, rfl, .inl ⟨h.1, sk, fun hs => by simpa [hs] using hl, ht⟩⟩
    · split at h
      · simp only [Bool.and_eq_true] at h
        obtain ⟨hp, h⟩ := h
        split at h
        · next hd =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hpe, hnd⟩, h⟩ := h
          rw [paramsEq_eq hpe] at hd
          split at h
          · next hg => exact ⟨_, _, rfl, .inr ⟨_, _, _, _, _, _, rfl, hp, hd, hnd, by
              rw [underGuards, ite_eq_left hg], h⟩⟩
          · next hg =>
            split at h
            · simp only [Bool.and_eq_true] at h
              exact ⟨_, _, rfl, .inr ⟨_, _, _, _, _, _, rfl, hp, hd, hnd, by
                rw [underGuards, ite_eq_right hg, exprEq_eq _ _ _ h.1], h.2⟩⟩
            · cases h
        · cases h
      · cases h
  · cases h

/-- The parameters of a quantifier of the query are no variables for function values. -/
theorem fnVarOk_freshP {R : InputRead} {L : Link} {Γt tps : List (Id × Ty)}
    (h : tps.all (freshP L Γt) = true) {y : Id} (hy : fnVarOk R L (tps ++ Γt) y = true) :
    fnVarOk R L Γt y = true := by
  simp only [fnVarOk, Bool.and_eq_true] at hy ⊢
  rcases lookup_freshP h hy.1 with h1 | ⟨p, -, rfl, hp⟩
  · exact ⟨h1, hy.2⟩
  · simp only [freshP, Bool.and_eq_true, Option.isNone_iff_eq_none] at hp
    simp [hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2] at hy

/-- Nor are they variables for codes. -/
theorem codeLeaf_freshP {R : InputRead} {L : Link} {Γt tps : List (Id × Ty)}
    (h : tps.all (freshP L Γt) = true) {T : Ty} {e : Expr}
    (he : codeLeaf R L (tps ++ Γt) T e = true) : codeLeaf R L Γt T e = true := by
  unfold codeLeaf at he ⊢
  split at he
  · next y =>
    simp only [Bool.and_eq_true] at he ⊢
    rcases lookup_freshP h he.1 with h1 | ⟨p, -, rfl, hp⟩
    · exact ⟨h1, he.2⟩
    · simp only [freshP, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hp
      have h2 := he.2
      rw [hp.1.1.1.1.2] at h2
      have h3 := hp.2
      have hw : witCodeOk R L p.1 T = false := by simp only [witCodeOk, hp.1.2, Bool.false_and]
      simp only [hw, Bool.false_or] at h2
      split at h3
      · next hl => simp [hl] at h2
      · cases h3
  · exact he
  · cases he

theorem qLeaf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (A : LetCtx → Expr → Expr → Bool) : ∀ n, qLeaf { R with interps := is } r L A n = qLeaf R r L A n
  | 0 => by
    funext c pos e e'
    unfold qLeaf
    simp only [sig_interps]
  | n + 1 => by
    funext c pos e e'
    unfold qLeaf
    simp only [sig_interps, lp_interps, qLeaf_interps R is r L A n]
    rfl

theorem plowQIn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowQIn { R with interps := is } r L = plowQIn R r L := by
  funext A c q q'
  unfold plowQIn
  rw [qLeaf_interps]

theorem quantProp_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    quantProp { R with interps := is } r L = quantProp R r L := by
  funext c e e'
  unfold quantProp
  rw [sig_interps, plowIn_interps, plowQIn_interps, lowM_interps, guardElem_interps, freeElem_interps]
  rw [refs_interps]
  rfl

theorem quantP_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    quantP { R with interps := is } r L = quantP R r L := by
  have h : quantBody { R with interps := is } r L = quantBody R r L := by
    funext tps Γ e b'
    unfold quantBody
    simp only [sig_interps, fkR_interps]
  funext e e'
  unfold quantP
  simp only [h, nsQ_interps, qdOf_interps, sig_interps, ctx_interps, lp_interps, lowM_interps, guardElem_interps]
  rfl

theorem instHeld_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    instHeld { R with interps := is } r L = instHeld R r L := by
  funext e e'
  unfold instHeld Link.instPs Link.instKey Link.dfltOk
  simp only [nsQ_interps, sig_interps, ctx_interps, exs_interps, wits_interps, typGuards_interps]

theorem plowR_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowR { R with interps := is } r L = plowR R r L := by
  funext q q'
  unfold plowR
  simp only [nsQ_interps, sorted_interps, qdOf_interps, sig_interps, ctx_interps, keptPairs_interps, lp_interps,
    heldFacts_interps, exs_interps, wits_interps, falseQ_interps, typGuards_interps, guardOkN_interps,
    truthVarOf_interps, lowerQuant_interps, quantProp_interps, quantP_interps, fkR_interps,
    instHeld_interps]
  rfl

theorem plowTo_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowTo { R with interps := is } r L = plowTo R r L := by
  funext q q'
  unfold plowTo
  simp only [plowR_interps]

theorem plowOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowOk { R with interps := is } r L = plowOk R r L := by
  funext q'
  unfold plowOk
  simp only [plowTo_interps]
  rfl

theorem pqLow0_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.pqLow0 { R with interps := is } = L.pqLow0 R := by
  unfold Link.pqLow0 Link.pqU Link.pqUfs Link.predPairs
  simp only [sig_interps]
  rfl

theorem typingP_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γ : Id → Option (Expr × LK)) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      typingP { R with interps := is } L Γ n es T κ a = typingP R L Γ n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : typingP { R with interps := is } L Γ n = typingP R L Γ n := by
      funext es T κ a; exact typingP_interps R is L Γ n es T κ a
    unfold typingP invLeafP
    simp only [ih, unfTypingOk_interps, pqLow0_interps]
    unfold testAt plainOk
    rfl

theorem guardQ_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.guardQ { R with interps := is } = L.guardQ R := by
  funext γ p'
  unfold Link.guardQ
  simp only [typingP_interps]
  rfl

theorem pqOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    pqOk { R with interps := is } r L = pqOk R r L := by
  funext q'
  unfold pqOk Link.pqLow Link.topLeaf Link.sigP Link.invPreds Link.pqU Link.pqUfs Link.predSb Link.predPairs
  simp only [sig_interps, ctx_interps, fb_interps, guardQ_interps, plowTo_interps]
  rfl

theorem truthDefOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    truthDefOk { R with interps := is } r L = truthDefOk R r L := by
  funext q
  unfold truthDefOk truthDef
  simp only [nsQ_interps, sorted_interps, qdOf_interps, decided_interps, truth_interps, sig_interps, ctx_interps, keptPairs_interps, lp_interps, heldFacts_interps,
    exs_interps, typGuards_interps, lowerQuant_interps, lowM_interps, plowTo_interps]
  rfl

theorem typFnsKOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typFnsKOk { R with interps := is } r L = typFnsKOk R r L := by
  unfold typFnsKOk
  simp only [lp_interps, freeElem_interps, keptPairs_interps]
  rfl

theorem typFnsCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typFnsCheck { R with interps := is } r L = typFnsCheck R r L := by
  unfold typFnsCheck
  rw [lp_interps, show typFnOk { R with interps := is } L = typFnOk R L from rfl, typFnsKOk_interps]
  rfl

theorem opTyped_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γ : Id → Option (Expr × LK)) (Δ : Id → Option Ty) (a : Expr) (U : Ty) :
    opTyped { R with interps := is } L Γ Δ a U = opTyped R L Γ Δ a U := by
  unfold opTyped
  rfl

theorem perTy_interps (R : InputRead) (is : List Interpretation) (T : Ty) :
    perTy { R with interps := is }.program T = perTy R.program T := by
  rw [perTy_eq, perTy_eq]
  rfl

theorem perTys_interps (R : InputRead) (is : List Interpretation) :
    ∀ Ts : List Ty, perTys { R with interps := is }.program Ts = perTys R.program Ts
  | [] => by simp only [perTys]
  | T :: Ts => by simp only [perTys, perTy_interps, perTys_interps R is Ts]

theorem giOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    giOk { R with interps := is } r L = giOk R r L := by
  unfold giOk giCheck; simp only [argC_interps, perTys_interps]; rfl

theorem codeShape_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γt : List (Id × Ty)) (T : Ty) :
    codeShape { R with interps := is } L Γt T = codeShape R L Γt T := by
  funext e
  have h : codeLeaf { R with interps := is } L Γt T = codeLeaf R L Γt T := by
    funext e
    unfold codeLeaf witCodeOk
    simp only [sig_interps, ctx_interps, opTyped_interps, perTy_interps]
    rfl
  unfold codeShape
  rw [h]

theorem sideLowE_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    sideLowE { R with interps := is } r L = sideLowE R r L := by
  funext h k e e'
  unfold sideLowE sideLow
  simp only [sig_interps, ctx_interps, codeShape_interps]
  rfl

theorem detK_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.detK { R with interps := is } = L.detK R := by
  funext k
  unfold Link.detK Link.detSorts
  simp only [sig_interps]
  rfl

theorem oneLow_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.oneLow { R with interps := is } = L.oneLow R := by
  funext k
  unfold Link.oneLow Link.oneK Link.oneList Link.keptList Link.oneAt
  simp only [sig_interps, detK_interps]
  rfl

theorem letDefOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    letDefOk { R with interps := is } r L = letDefOk R r L := by
  funext q'
  unfold letDefOk
  simp only [ctx_interps, sideLowE_interps, oneLow_interps, sig_interps]

theorem linkCheckAt_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : linkCheckAt { R with interps := is } r L = linkCheckAt R r L := by
  unfold linkCheckAt linkCheckWith linkCheckOn qArms
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, keptPairs_interps, lp_interps,
    fb_interps, finals_interps, heldFacts_interps, exs_interps, typGuards_interps, refs_interps, app_interps,
    instFields_interps, unints_interps, fieldKind_interps, guardOkN_interps, droppedOk_interps,
    lowerOk_interps, lowerOkW_interps, plowOk_interps, pqOk_interps, letDefOk_interps, lowM_interps, truthDefOk_interps,
    rapp_interps, gt_interps, wa_interps, lamFree_interps, wits_interps, nsQ_interps, sorted_interps, qdOf_interps,
    typFnsCheck_interps]
  repeat' refine congrArg₂ Bool.and ?_ ?_
  all_goals rfl

theorem lemsCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lemsCheck { R with interps := is } r L = lemsCheck R r L := rfl

theorem accepted_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.accepted { R with interps := is } r = L.accepted R r := by
  simp only [Link.accepted, refsOf_interps, linkCheckAt_interps, withRefs_interps, lemsCheck_interps]

theorem linkPredEval_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkPredEval { R with interps := is } r L = linkPredEval R r L := by
  simp only [linkPredEval, accepted_interps]; rfl

theorem linkVals_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkVals { R with interps := is } r L = linkVals R r L :=
  rfl

theorem lowAlts_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : Inox.TypedTerms.ValSig) :
    lowAlts { R with interps := is } r L V = lowAlts R r L V := by
  unfold lowAlts linkBuild
  rw [linkPredEval_interps, refs_interps]
  rfl

theorem linkAlts_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : Inox.TypedTerms.ValSig) :
    linkAlts { R with interps := is } r L V = linkAlts R r L V := by
  unfold linkAlts
  rw [lowAlts_interps]
  rfl

theorem injTy_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.injTy { R with interps := is } r = L.injTy R r := by
  funext k U T'
  unfold Link.injTy
  simp only [sig_interps]
  rfl

theorem diffWitOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    diffWitOk { R with interps := is } r L = diffWitOk R r L := by
  funext has t a b ws
  unfold diffWitOk
  simp only [injTy_interps, sideLowE_interps, Link.ansTy, sig_interps, ctx_interps, ds_interps]
  rfl

theorem witFOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witFOk { R with interps := is } r L = witFOk R r L := by
  funext w
  rw [witFOk, diffWitOk_interps, witFOk]

theorem witOkF_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witOkF { R with interps := is } r L = witOkF R r L := by
  funext w
  simp only [witOkF, witOkAt, withRefs_interps, witFOk_interps]

theorem witTOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witTOk { R with interps := is } r L = witTOk R r L := by
  funext has w
  simp only [witTOk, withRefs_interps, diffWitOk_interps]

theorem witClausesW_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witClausesW { R with interps := is } r L = witClausesW R r L := by
  simp only [witClausesW, witOkF_interps]

theorem fnTCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    fnTCheck { R with interps := is } r L = fnTCheck R r L := by
  simp only [fnTCheck, lamCheck_interps, lcCheck_interps, lfCheck_interps,
    lrCheck_interps]

end Inox.Joined
