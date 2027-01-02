/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The solution of the input that a link carries

The graph of the query answers the typing symbols whose types mention variables of the input
(`Link.tysD`) at the values that a solution of the input gives them. The link carries this solution
(`Link.inBs`), which no check reads (`linkCheckAt_inBs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

-- the two links of the lemmas differ only in a field that `Link.rtypSym` doesn't read
unseal Link.rtypSym

/-- The link with the solution `bs` of the input that it carries. -/
def Link.withInBs (L : Link) (bs : List Binding) : Link := { L with inBs := bs }

section
variable (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)

theorem restypOf_inBs : (L.withInBs bs).restypOf R = L.restypOf R := by
  funext f t
  unfold Link.restypOf
  rfl

theorem tys_inBs : (L.withInBs bs).tys = L.tys := rfl

theorem rtypSym_inBs : (L.withInBs bs).rtypSym R = L.rtypSym R := by
  funext f
  have h1 : (L.withInBs bs).rtypOf R f = L.rtypOf R f := rfl
  have h2 : (L.withInBs bs).unintTyOf R f = L.unintTyOf R f := rfl
  have h3 : (L.withInBs bs).uguardOf R f = L.uguardOf R f := rfl
  unfold Link.rtypSym
  rw [h1, h2, h3, restypOf_inBs, tys_inBs]

theorem sig_inBs : (L.withInBs bs).sig R = L.sig R := by
  unfold Link.sig
  rw [rtypSym_inBs]
  rfl

theorem ds_inBs : (L.withInBs bs).ds R = L.ds R := rfl

theorem ds_refs (ur : List (Id × List Id × Id × Expr)) (rf : List Id) :
    ({ L with ur := ur, rf := rf } : Link).ds R = L.ds R := rfl

theorem ds_withRefs : (L.withRefs R r).ds R = L.ds R := ds_refs ..

theorem ctx_inBs : (L.withInBs bs).ctx R = L.ctx R := rfl

theorem wkeys_inBs : (L.withInBs bs).wkeys R = L.wkeys R := rfl


theorem qdOf_inBs : qdOf R r (L.withInBs bs) = qdOf R r L := rfl

theorem refinements_inBs : (L.withInBs bs).refinements R = L.refinements R := rfl

theorem freeBody_inBs : freeBody R (L.withInBs bs) = freeBody R L := by
  funext s
  have h : ({ L.withInBs bs with ur := [], rf := [] } : Link) =
      ({ L with ur := [], rf := [] } : Link).withInBs bs := rfl
  unfold freeBody
  simp only [h, sig_inBs]
  rfl

theorem freeBodies_inBs : freeBodies R r (L.withInBs bs) = freeBodies R r L := by
  unfold freeBodies
  simp only [freeBody_inBs]
  rfl

theorem linkProgram_inBs : linkProgram R r (L.withInBs bs) = linkProgram R r L := by
  unfold linkProgram
  rw [freeBodies_inBs, refinements_inBs]

theorem lowM_inBs : lowM R r (L.withInBs bs) = lowM R r L := by
  unfold lowM
  rw [linkProgram_inBs]
  rfl

theorem codeShape_inBs [ByResults] (Γt : List (Id × Ty)) (T : Ty) :
    codeShape R (L.withInBs bs) Γt T = codeShape R L Γt T := by
  have h : codeLeaf R (L.withInBs bs) Γt T = codeLeaf R L Γt T := by
    funext e
    unfold codeLeaf
    simp only [sig_inBs, ctx_inBs]
    rfl
  funext e
  unfold codeShape
  rw [h]
  rfl

theorem sideLowE_inBs [ByResults] (h : Id) (k : LK) :
    sideLowE R r (L.withInBs bs) h k = sideLowE R r L h k := by
  funext e e'
  unfold sideLowE
  simp only [codeShape_inBs, sig_inBs, ctx_inBs]
  rfl

theorem falseQ_inBs [ByResults] (S : LSig) (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty))
    (τok : TypGuards) (cg : Wits) (ω : List (Id × Id)) :
    falseQ S R (L.withInBs bs) D Sq Γt τok cg ω = falseQ S R L D Sq Γt τok cg ω := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext Γ Δ e b'
    unfold falseQ
    simp only [ih]
    rfl

theorem pathsTo_inBs (S : LSig) (Γ : Id → Option (Expr × LK)) :
    ∀ n e, pathsTo R (L.withInBs bs) S Γ n e = pathsTo R L S Γ n e
  | 0, _ => rfl
  | n + 1, e => by
    unfold pathsTo
    simp only [pathsTo_inBs S Γ n]
    rfl

theorem aboutPath_inBs (Γ : Id → Option (Expr × LK)) : aboutPath R (L.withInBs bs) Γ = aboutPath R L Γ := by
  funext es a
  unfold aboutPath
  rw [sig_inBs]
  rfl

theorem testAt_inBs (Γ : Id → Option (Expr × LK)) : testAt R (L.withInBs bs) Γ = testAt R L Γ := by
  funext es c Ts g
  unfold testAt
  simp only [sig_inBs]
  rfl

theorem splitsHere_inBs (Γ : Id → Option (Expr × LK)) :
    splitsHere R (L.withInBs bs) Γ = splitsHere R L Γ := by
  funext es T κ a
  unfold splitsHere
  simp only [testAt_inBs]

theorem refTypingOk_inBs (Γ : Id → Option (Expr × LK)) :
    refTypingOk R (L.withInBs bs) Γ = refTypingOk R L Γ := by
  funext es T c
  unfold refTypingOk
  simp only [sig_inBs]
  rfl

theorem fnKindOk_inBs : (L.withInBs bs).fnKindOk R = L.fnKindOk R := rfl

theorem typFnLeafOk_inBs (Γ : Id → Option (Expr × LK)) :
    typFnLeafOk R (L.withInBs bs) Γ = typFnLeafOk R L Γ := by
  funext es T c
  unfold typFnLeafOk
  simp only [sig_inBs]
  rfl

theorem leafTypingOk_inBs (tv : Id → Bool) (Γ : Id → Option (Expr × LK)) :
    leafTypingOk R (L.withInBs bs) tv Γ = leafTypingOk R L tv Γ := by
  funext es T c
  unfold leafTypingOk
  simp only [sig_inBs, tys_inBs, fnKindOk_inBs, refTypingOk_inBs, typFnLeafOk_inBs]
  rfl

theorem partGuard_inBs (Γ : Id → Option (Expr × LK)) :
    partGuard R (L.withInBs bs) Γ = partGuard R L Γ := by
  funext ok T d a
  unfold partGuard
  rfl

theorem unfTypingOk_inBs (tv : Id → Bool) (Γ : Id → Option (Expr × LK)) (ps : List PartDef) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      unfTypingOk R (L.withInBs bs) tv Γ ps n es T κ a = unfTypingOk R L tv Γ ps n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : unfTypingOk R (L.withInBs bs) tv Γ ps n = unfTypingOk R L tv Γ ps n := by
      funext es T κ a; exact unfTypingOk_inBs tv Γ ps n es T κ a
    unfold unfTypingOk
    simp only [ih, aboutPath_inBs, testAt_inBs, splitsHere_inBs, leafTypingOk_inBs, partGuard_inBs]

theorem witTypedAsm_inBs : witTypedAsm R (L.withInBs bs) = witTypedAsm R L := by
  funext g e
  unfold witTypedAsm pathTypedIn depTypedIn
  simp only [pathsTo_inBs, sig_inBs]
  rfl

theorem trueVar_inBs : trueVar R r (L.withInBs bs) = trueVar R r L := rfl

theorem swTyping_inBs (tv qv : Id → Bool) (Γ : Id → Option (Expr × LK)) :
    swTyping R (L.withInBs bs) tv qv Γ = swTyping R L tv qv Γ := by
  funext y k T a
  unfold swTyping
  simp only [leafTypingOk_inBs, wkeys_inBs]
  rfl

theorem typGuards_inBs : typGuards R r (L.withInBs bs) = typGuards R r L := by
  funext Γ x T g
  simp only [typGuards, unfTypingOk_inBs, witTypedAsm_inBs, trueVar_inBs, swTyping_inBs]

theorem setTypingAsm_inBs (Γs : List (Id × Ty)) :
    setTypingAsm R (L.withInBs bs) Γs = setTypingAsm R L Γs := by
  have h : refTypingAt R (L.withInBs bs) = refTypingAt R L := by
    funext e' k T c
    unfold refTypingAt
    rw [sig_inBs]
  funext a
  unfold setTypingAsm
  simp only [h]
  rfl

theorem fnTypedAsm_inBs : fnTypedAsm R (L.withInBs bs) = fnTypedAsm R L := by
  funext g q
  unfold fnTypedAsm
  simp only [ctx_inBs, tys_inBs, fnKindOk_inBs]

theorem typedVars_inBs : (L.withInBs bs).typedVars R = L.typedVars R := by
  unfold Link.typedVars
  simp only [ctx_inBs, tys_inBs, fnTypedAsm_inBs]
  rfl

theorem refTypedAsm_inBs : refTypedAsm R (L.withInBs bs) = refTypedAsm R L := rfl

theorem parts_inBs : (L.withInBs bs).parts = L.parts := rfl

theorem pathTypedIn_inBs (ok : Ty → LK → Bool) (S : LSig) (Γ : Id → Option (Expr × LK)) (g : Id) (e : Expr) :
    pathTypedIn R ok (L.withInBs bs) S Γ g e = pathTypedIn R ok L S Γ g e := by
  unfold pathTypedIn
  simp only [pathsTo_inBs]
  rfl

theorem depTypedIn_inBs (ok : Ty → LK → Bool) (S : LSig) (Γ : Id → Option (Expr × LK)) (g : Id) (e : Expr) :
    depTypedIn R ok (L.withInBs bs) S Γ g e = depTypedIn R ok L S Γ g e := by
  unfold depTypedIn
  simp only [pathsTo_inBs]
  rfl

theorem pathTypedAsm_inBs : pathTypedAsm R (L.withInBs bs) = pathTypedAsm R L := by
  funext g e
  unfold pathTypedAsm
  rw [pathTypedIn_inBs, fnKindOk_inBs, sig_inBs, ctx_inBs]

theorem depTypedAsm_inBs : depTypedAsm R (L.withInBs bs) = depTypedAsm R L := by
  funext g e
  unfold depTypedAsm
  rw [depTypedIn_inBs, fnKindOk_inBs, sig_inBs, ctx_inBs]
  rfl

theorem typedAsm_inBs (Γs : List (Id × Ty)) :
    typedAsm R (L.withInBs bs) Γs = typedAsm R L Γs := by
  funext a
  unfold typedAsm
  simp only [pathTypedAsm_inBs, depTypedAsm_inBs, unfTypingOk_inBs, setTypingAsm_inBs, witTypedAsm_inBs,
    fnTypedAsm_inBs, typedVars_inBs, refTypedAsm_inBs, ctx_inBs, parts_inBs]

theorem truth_inBs (y : Id) : (L.withInBs bs).truth R r y = L.truth R r y := by
  unfold Link.truth
  simp only [wkeys_inBs]
  rfl

theorem freeTrue_inBs (Γs : List (Id × Ty)) :
    freeTrue R r (L.withInBs bs) Γs = freeTrue R r L Γs := by
  funext e
  unfold freeTrue
  simp only [wkeys_inBs, truth_inBs]
  rfl

theorem tabSort_inBs : (L.withInBs bs).tabSort R r = L.tabSort R r := rfl

theorem tabRight_inBs : (L.withInBs bs).tabRight R r = L.tabRight R r := rfl

theorem witDs_inBs : (L.withInBs bs).witDs R = L.witDs R := rfl

theorem guardTab_inBs : (L.withInBs bs).guardTab R r = L.guardTab R r := by
  funext T
  unfold Link.guardTab
  rw [tabSort_inBs, tabRight_inBs, witDs_inBs, sig_inBs]
  rfl

theorem guardFn_inBs : (L.withInBs bs).guardFn R r = L.guardFn R r := rfl

theorem guardElem_inBs : (L.withInBs bs).guardElem R r = L.guardElem R r := by
  funext T
  unfold Link.guardElem
  rw [guardTab_inBs, guardFn_inBs]
  rfl

theorem freeElem_inBs : (L.withInBs bs).freeElem R r = L.freeElem R r := rfl

theorem lowerConsWBy_inBs
    (rft rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) :
    lowerConsWBy rft rfm R (L.withInBs bs) = lowerConsWBy rft rfm R L := by
  funext M gs cs q'
  unfold lowerConsWBy
  simp only [sig_inBs, ctx_inBs]
  rfl

theorem lowerOkW_inBs (M : List (Id × List Ty × Id)) :
    lowerOkW R r (L.withInBs bs) M = lowerOkW R r L M := by
  funext q'
  unfold lowerOkW lowerConsW
  simp only [lowerConsWBy_inBs, guardElem_inBs, freeElem_inBs]
  rfl

theorem guardOk_inBs : guardOk R r (L.withInBs bs) = guardOk R r L := by
  funext q
  unfold guardOk
  simp only [typGuards_inBs, typedAsm_inBs, sig_inBs, ctx_inBs, qdOf_inBs, linkProgram_inBs]
  rfl

theorem guardOkN_inBs : ∀ n, guardOkN R r (L.withInBs bs) n = guardOkN R r L n := by
  intro n
  unfold guardOkN
  rw [guardOk_inBs]

theorem droppedOk_inBs (Γs : List (Id × Ty)) (hd ok : Expr → Bool) :
    droppedOk R r (L.withInBs bs) Γs hd ok = droppedOk R r L Γs hd ok := by
  funext q; simp only [droppedOk, heldConds, heldQuants, typedAsm_inBs, freeTrue_inBs]

theorem truthVarOf_inBs : truthVarOf R r (L.withInBs bs) = truthVarOf R r L := by
  funext e e'
  unfold truthVarOf
  simp only [truth_inBs]

theorem sortPairs_inBs : (L.withInBs bs).sortPairs = L.sortPairs := rfl

theorem ω_inBs : (L.withInBs bs).ω = L.ω := rfl

theorem ωg_inBs : (L.withInBs bs).ωg = L.ωg := rfl

theorem wits_inBs : (L.withInBs bs).wits R = L.wits R := rfl

theorem gkeys_inBs : (L.withInBs bs).gkeys R = L.gkeys R := rfl

theorem freshP_inBs (V : List (Id × Ty)) : freshP (L.withInBs bs) V = freshP L V := rfl

theorem lamSub_inBs : lamSub (L.withInBs bs) = lamSub L := rfl

theorem lamSubP_inBs : lamSubP (L.withInBs bs) = lamSubP L := rfl

theorem fkR_inBs [ByResults] (S : LSig) (all neg : Bool) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) :
    fkR S R (L.withInBs bs) all neg D Sq Γt = fkR S R L all neg D Sq Γt := rfl

theorem keptPairs_inBs (P : Program) (M : List (Id × List Ty × Id)) :
    keptPairs R (L.withInBs bs) P M = keptPairs R L P M := rfl

theorem quantP_inBs [ByResults] : quantP R r (L.withInBs bs) = quantP R r L := by
  have h : quantBody R r (L.withInBs bs) = quantBody R r L := by
    funext tps Γ e b'
    unfold quantBody
    simp only [sig_inBs, freshP_inBs, lamSub_inBs, fkR_inBs]
  funext e e'
  unfold quantP
  simp only [h, sig_inBs, ctx_inBs, linkProgram_inBs, qdOf_inBs, lowM_inBs, guardElem_inBs,
    freeElem_inBs, keptPairs_inBs, sortPairs_inBs, ω_inBs, tys_inBs]

theorem plowIn_inBs [ByResults] : plowIn R r (L.withInBs bs) = plowIn R r L := by
  funext A c q q'
  unfold plowIn
  simp only [sig_inBs, fkR_inBs]
  rfl

theorem qLeaf_inBs [ByResults] (A : LetCtx → Expr → Expr → Bool) :
    ∀ n, qLeaf R r (L.withInBs bs) A n = qLeaf R r L A n
  | 0 => by
    funext c pos e e'
    unfold qLeaf
    simp only [sig_inBs, lamSub_inBs, lamSubP_inBs]
  | n + 1 => by
    funext c pos e e'
    unfold qLeaf
    simp only [sig_inBs, lamSub_inBs, lamSubP_inBs, linkProgram_inBs, qLeaf_inBs A n]

theorem plowQIn_inBs [ByResults] : plowQIn R r (L.withInBs bs) = plowQIn R r L := by
  funext A c q q'
  unfold plowQIn
  rw [qLeaf_inBs]

theorem quantProp_inBs [ByResults] : quantProp R r (L.withInBs bs) = quantProp R r L := by
  funext c e e'
  unfold quantProp
  rw [sig_inBs, plowIn_inBs, plowQIn_inBs, lowM_inBs, guardElem_inBs, freeElem_inBs, lamSub_inBs,
    refinements_inBs]
  rfl

theorem lowerQuant_inBs (M : List (Id × List Ty × Id)) :
    lowerQuant R r (L.withInBs bs) M = lowerQuant R r L M := by
  funext e q'
  unfold lowerQuant lowerConsW
  simp only [lowerConsWBy_inBs, guardElem_inBs, freeElem_inBs, lamSub_inBs]
  rfl

theorem pqLow0_inBs : (L.withInBs bs).pqLow0 R = L.pqLow0 R := by
  unfold Link.pqLow0 Link.pqU Link.pqUfs Link.predPairs
  simp only [sig_inBs]
  rfl

theorem callLow_inBs : callLow R r (L.withInBs bs) = callLow R r L := by
  funext Γ b e e'
  unfold callLow Link.predsOk Link.predSb
  rw [pqLow0_inBs, sig_inBs]
  rfl

theorem instHeld_inBs : instHeld R r (L.withInBs bs) = instHeld R r L := by
  funext e e'
  unfold instHeld Link.instPs Link.instKey Link.dfltOk
  simp only [typGuards_inBs, sig_inBs, ctx_inBs, lamSub_inBs, ω_inBs, wits_inBs]

set_option maxHeartbeats 1000000 in
theorem plowR_inBs [ByResults] : plowR R r (L.withInBs bs) = plowR R r L := by
  funext q q'
  unfold plowR
  simp only [keptPairs_inBs, falseQ_inBs, typGuards_inBs, guardOkN_inBs, truthVarOf_inBs, quantP_inBs, quantProp_inBs,
    sig_inBs, ctx_inBs, linkProgram_inBs, fkR_inBs, qdOf_inBs, lowM_inBs, lamSub_inBs, lowerQuant_inBs,
    sortPairs_inBs, ω_inBs, ωg_inBs, wits_inBs, gkeys_inBs, callLow_inBs, instHeld_inBs]

theorem plowTo_inBs [ByResults] : plowTo R r (L.withInBs bs) = plowTo R r L := by
  funext q q'
  unfold plowTo
  simp only [plowR_inBs]

theorem plowOk_inBs [ByResults] : plowOk R r (L.withInBs bs) = plowOk R r L := by
  funext q
  unfold plowOk
  simp only [plowTo_inBs]

theorem typingP_inBs (Γ : Id → Option (Expr × LK)) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      typingP R (L.withInBs bs) Γ n es T κ a = typingP R L Γ n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : typingP R (L.withInBs bs) Γ n = typingP R L Γ n := by
      funext es T κ a; exact typingP_inBs Γ n es T κ a
    unfold typingP invLeafP
    simp only [ih, unfTypingOk_inBs, pqLow0_inBs]
    rfl

theorem guardQ_inBs : (L.withInBs bs).guardQ R = L.guardQ R := by
  funext γ p'
  unfold Link.guardQ
  simp only [typingP_inBs]

theorem pqOk_inBs [ByResults] : pqOk R r (L.withInBs bs) = pqOk R r L := by
  funext q'
  unfold pqOk Link.pqLow Link.topLeaf Link.sigP Link.invPreds Link.pqU Link.pqUfs Link.predSb Link.predPairs
  simp only [sig_inBs, ctx_inBs, freeBodies_inBs, guardQ_inBs, plowTo_inBs]
  rfl

set_option maxHeartbeats 1000000 in
theorem truthDefOk_inBs [ByResults] : truthDefOk R r (L.withInBs bs) = truthDefOk R r L := by
  funext q
  unfold truthDefOk truthDef
  simp only [truth_inBs, sig_inBs, ctx_inBs, linkProgram_inBs, typGuards_inBs, plowTo_inBs,
    qdOf_inBs, lowM_inBs, lamSub_inBs, lowerQuant_inBs, keptPairs_inBs, sortPairs_inBs, ω_inBs,
    wits_inBs]

theorem branchesOk_inBs (F A M Q p i σ iv) (cs : List Constructor) :
    ∀ e, branchesOk F A M (L.withInBs bs) Q p i σ iv cs e = branchesOk F A M L Q p i σ iv cs e := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih => intro e; cases c; simp only [branchesOk, ih]; rfl

theorem branchesOkK_inBs (A free fk nm Q p i iv) (cs : List Constructor) :
    ∀ e, branchesOkK A free fk nm (L.withInBs bs) Q p i iv cs e = branchesOkK A free fk nm L Q p i iv cs e := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih => intro e; cases c; simp only [branchesOkK, ih]; rfl

theorem typFnsKOk_inBs : typFnsKOk R r (L.withInBs bs) = typFnsKOk R r L := by
  have h : ∀ Q free A, typFnEntryK R (L.withInBs bs) Q free A = typFnEntryK R L Q free A := by
    intro Q free A; funext e; unfold typFnEntryK; simp only [branchesOkK_inBs]; rfl
  unfold typFnsKOk
  simp only [h, linkProgram_inBs, keptPairs_inBs, freeElem_inBs]
  rfl

theorem typFnsCheck_inBs : typFnsCheck R r (L.withInBs bs) = typFnsCheck R r L := by
  have h : typFnOk R (L.withInBs bs) = typFnOk R L := by
    funext Q M A; unfold typFnOk typFnEntryOk; simp only [branchesOk_inBs]; rfl
  unfold typFnsCheck
  rw [h, typFnsKOk_inBs]
  rfl

theorem classOk_inBs : (L.withInBs bs).classOk R = L.classOk R := rfl

theorem injTy_inBs : (L.withInBs bs).injTy R r = L.injTy R r := by
  funext k U T'
  unfold Link.injTy
  simp only [sig_inBs, classOk_inBs]
  rfl

theorem ansTy_inBs : (L.withInBs bs).ansTy R r = L.ansTy R r := rfl

theorem diffWitOk_inBs [ByResults] : diffWitOk R r (L.withInBs bs) = diffWitOk R r L := by
  funext t a b ws
  unfold diffWitOk
  simp only [sig_inBs, ctx_inBs, sideLowE_inBs, injTy_inBs, ansTy_inBs]
  rfl

theorem witFOk_inBs [ByResults] : witFOk R r (L.withInBs bs) = witFOk R r L := by
  funext w
  simp only [witFOk, diffWitOk_inBs]

mutual
theorem argN_inBs : ∀ T : Ty, (L.withInBs bs).argN R T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_inBs T]
  | .TupleType Ts => by simp only [Link.argN, argNs_inBs Ts]
  | .SetType E => by simp only [Link.argN, argN_inBs E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_inBs B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl

theorem argNs_inBs : ∀ Ts : List Ty, (L.withInBs bs).argNs R Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_inBs T, argNs_inBs Ts]
end

theorem argC_inBs : (L.withInBs bs).argC R = L.argC R := by
  funext T; simp only [Link.argC, argN_inBs]

theorem refsOf_inBs : (L.withInBs bs).refsOf R = L.refsOf R := by
  have h : (L.withInBs bs).refPar R = L.refPar R := by
    funext T; simp only [Link.refPar, argC_inBs]; rfl
  unfold Link.refsOf; simp only [h]; rfl

theorem appCheckL_inBs : appCheckL R r (L.withInBs bs) = appCheckL R r L := by
  funext x g
  unfold appCheckL appCheckT appCheck
  simp only [argC_inBs]
  rfl

theorem rappCheck_inBs : rappCheck R r (L.withInBs bs) = rappCheck R r L := by
  funext x g
  unfold rappCheck
  simp only [argC_inBs]
  rfl

theorem gtCheck_inBs : gtCheck R r (L.withInBs bs) = gtCheck R r L := by
  funext p
  unfold gtCheck
  simp only [argC_inBs]
  rfl

theorem waCheck_inBs : waCheck R r (L.withInBs bs) = waCheck R r L := by
  funext p
  unfold waCheck
  simp only [argC_inBs]
  rfl

theorem laTy_inBs : (L.withInBs bs).laTy R = L.laTy R := by
  have h : (L.withInBs bs).capTy R = L.capTy R := by
    funext T; simp only [Link.capTy, argN_inBs]; rfl
  funext c x; unfold Link.laTy; simp only [h, argN_inBs]; rfl

theorem laCheck_inBs : laCheck R r (L.withInBs bs) = laCheck R r L := by
  funext c p
  unfold laCheck
  simp only [laTy_inBs, wkeys_inBs]
  rfl

theorem lamFree_inBs : lamFree R r (L.withInBs bs) = lamFree R r L := by
  funext c
  unfold lamFree
  simp only [laCheck_inBs, wkeys_inBs]
  rfl

theorem unintsCheck_inBs : unintsCheck R r (L.withInBs bs) = unintsCheck R r L := by
  have hi : (L.withInBs bs).rkInsts R = L.rkInsts R := by
    funext D
    simp only [Link.rkInsts, sig_inBs]
    rfl
  have hd : deepParOk R r (L.withInBs bs) = deepParOk R r L := by
    have h : deepSort R r (L.withInBs bs) = deepSort R r L := by
      funext T A
      simp only [deepSort, argN_inBs, hi]
      rfl
    funext T
    simp only [deepParOk, h]
    rfl
  have hg : guardSortsOk R r (L.withInBs bs) = guardSortsOk R r L := by
    simp only [guardSortsOk, hd]
    rfl
  simp only [unintsCheck, hg]
  rfl

theorem letDefOk_inBs [ByResults] : letDefOk R r (L.withInBs bs) = letDefOk R r L := by
  funext q'
  unfold letDefOk
  simp only [ctx_inBs, sideLowE_inBs]
  rfl

theorem tdFnOk_inBs : (L.withInBs bs).tdFnOk R = L.tdFnOk R := by
  funext D c T' T
  unfold Link.tdFnOk
  rfl

set_option maxHeartbeats 1000000 in
/-- No check reads the solution of the input that the link carries. -/
theorem linkCheckAt_inBs [ByResults] : linkCheckAt R r (L.withInBs bs) = linkCheckAt R r L := by
  unfold linkCheckAt linkCheckWith linkCheckOn qArms
  simp only [sig_inBs, ctx_inBs, wkeys_inBs, refinements_inBs, freeBodies_inBs, linkProgram_inBs,
    lowerOkW_inBs, plowOk_inBs, typGuards_inBs, guardOkN_inBs, droppedOk_inBs, typFnsCheck_inBs,
    truthDefOk_inBs, appCheckL_inBs, rappCheck_inBs, gtCheck_inBs, waCheck_inBs, lamFree_inBs,
    unintsCheck_inBs, tdFnOk_inBs, pqOk_inBs, letDefOk_inBs, keptPairs_inBs, sortPairs_inBs, ω_inBs, wits_inBs, qdOf_inBs,
    lowM_inBs, lamSub_inBs]
  repeat' refine congrArg₂ Bool.and ?_ ?_
  all_goals rfl

end

end Inox.Joined
