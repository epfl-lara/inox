/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.LowersBoth
import all Inox.Semantics

@[expose] public section

/-!
# Lowering invariants to more predicates of the query

`LSig.withInvPred S ip` is `S` where the invariants of `ip` are lowered to predicates of the query
(`adtInvProp`). Every other part of the signature is that of `S`, so where `ip` extends `S.invPred`,
what `S` lowers, `S.withInvPred ip` lowers alike (`LowersAt.withInvPred`), and the functions and the
other parts that the lowering reads are as sound (`Funs.withInvPred`, `Source.withInvPred`). The
source of the extended signature is that of `S` with the invariants of `ip` decided as the query
decides their predicates (`InvPOk`).
-/

namespace Inox.Lowered

open Inox.Semantics

/-- `S` where the invariants of `ip` are lowered to predicates of the query. -/
def LSig.withInvPred (S : LSig) (ip : Id → Option (Id × LK)) : LSig := { S with invPred := ip }

variable {S : LSig} {ip : Id → Option (Id × LK)}

theorem betas_withInvPred : (S.withInvPred ip).betas = S.betas := rfl
theorem selAt_withInvPred : (S.withInvPred ip).selAt = S.selAt := rfl
theorem quotf_withInvPred : (S.withInvPred ip).quotf = S.quotf := rfl
theorem fieldKinds_withInvPred : (S.withInvPred ip).fieldKinds = S.fieldKinds := rfl
theorem shapes_withInvPred : (S.withInvPred ip).shapes = S.shapes := rfl
theorem at_withInvPred (Θ : List (Id × Ty)) : (S.withInvPred ip).at Θ = (S.at Θ).withInvPred ip := rfl

theorem asLam_withInvPred (Γ : Id → Option (Expr × LK)) (n : Nat) (e : Expr) :
    (S.withInvPred ip).asLam Γ n e = S.asLam Γ n e := by
  fun_induction S.asLam Γ n e <;> simp_all [LSig.asLam, betas_withInvPred, selAt_withInvPred]

theorem trueB_withInvPred : (S.withInvPred ip).trueB = S.trueB := by
  funext Γ n e
  induction n generalizing e with
  | zero => cases e <;> simp [LSig.trueB, asLam_withInvPred]
  | succ n ih =>
    have ih' : (S.withInvPred ip).trueB Γ n = S.trueB Γ n := funext ih
    cases e <;> simp [LSig.trueB, asLam_withInvPred, ih']

theorem dataAt_withInvPred (cx : Id → Option Id) (e : Expr) :
    dataAt (S.withInvPred ip) cx e = dataAt S cx e := by
  fun_induction dataAt S cx e <;> simp_all [dataAt, quotf_withInvPred, fieldKinds_withInvPred]

theorem decided_withInvPred (cx : Id → Option Id) (Φ : List (Expr × Bool)) (c : Expr) :
    decided (S.withInvPred ip) cx Φ c = decided S cx Φ c := by
  simp only [decided, dataAt_withInvPred, shapes_withInvPred]

theorem known_withInvPred_all :
    (∀ cx Φ e, Lowered.known (S.withInvPred ip) cx Φ e = Lowered.known S cx Φ e) ∧
    (∀ r cx Φ es, knownL (S.withInvPred ip) r cx Φ es = knownL S r cx Φ es) := by
  apply Lowered.known.mutual_induct S
    (fun cx Φ e => Lowered.known (S.withInvPred ip) cx Φ e = Lowered.known S cx Φ e)
    (fun r cx Φ es => knownL (S.withInvPred ip) r cx Φ es = knownL S r cx Φ es) <;> intros <;>
    simp_all [Lowered.known, knownL, decided_withInvPred, dataAt_withInvPred]

theorem known_withInvPred (Θ : List (Id × Ty)) :
    Lowered.known ((S.withInvPred ip).at Θ) = Lowered.known (S.at Θ) := by
  rw [at_withInvPred]
  funext cx Φ e
  exact known_withInvPred_all.1 cx Φ e

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- What `S` lowers, `S` with more invariants lowered to predicates of the query does alike. -/
theorem LowersAt.withInvPred (hip : ∀ c x, S.invPred c = some x → ip c = some x)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : LowersAt S Θ Γ e e' k) : LowersAt (S.withInvPred ip) Θ Γ e e' k := by
  induction h
  case var => apply LowersAt.var <;> assumption
  case letIn => apply LowersAt.letIn <;> assumption
  case letLet => apply LowersAt.letLet <;> assumption
  case letSeq => apply LowersAt.letSeq <;> assumption
  case letDrop => apply LowersAt.letDrop <;> assumption
  case letSubst => apply LowersAt.letSubst <;> assumption
  case letSib => apply LowersAt.letSib <;> assumption
  case int => apply LowersAt.int <;> assumption
  case bool => apply LowersAt.bool <;> assumption
  case frac => apply LowersAt.frac <;> assumption
  case bvLit => apply LowersAt.bvLit <;> assumption
  case bvSignedLit => apply LowersAt.bvSignedLit <;> assumption
  case toUnsigned => apply LowersAt.toUnsigned <;> assumption
  case toSigned => apply LowersAt.toSigned <;> assumption
  case sbvOf => apply LowersAt.sbvOf <;> assumption
  case ofSbv => apply LowersAt.ofSbv <;> assumption
  case bvTyped => apply LowersAt.bvTyped <;> assumption
  case eqSigned => apply LowersAt.eqSigned <;> assumption
  case bin => apply LowersAt.bin <;> assumption
  case binSigned => apply LowersAt.binSigned <;> assumption
  case un => apply LowersAt.un <;> assumption
  case unSigned => apply LowersAt.unSigned <;> assumption
  case narrowSigned => apply LowersAt.narrowSigned <;> assumption
  case charLit => apply LowersAt.charLit <;> assumption
  case unitLit => apply LowersAt.unitLit <;> assumption
  case bvLitW => apply LowersAt.bvLitW <;> assumption
  case bvSignedLitW => apply LowersAt.bvSignedLitW <;> assumption
  case binW => apply LowersAt.binW <;> assumption
  case binSignedW => apply LowersAt.binSignedW <;> assumption
  case neutral => apply LowersAt.neutral <;> assumption
  case neutralSigned => apply LowersAt.neutralSigned <;> assumption
  case unW => apply LowersAt.unW <;> assumption
  case unSignedW => apply LowersAt.unSignedW <;> assumption
  case narrowSignedW => apply LowersAt.narrowSignedW <;> assumption
  case pullIte => apply LowersAt.pullIte <;> assumption
  case resign => apply LowersAt.resign <;> assumption
  case error => apply LowersAt.error <;> assumption
  case weaken => apply LowersAt.weaken <;> assumption
  case shape => apply LowersAt.shape <;> assumption
  case opBv => apply LowersAt.opBv <;> assumption
  case plusInt => apply LowersAt.plusInt <;> assumption
  case plusZero => apply LowersAt.plusZero <;> assumption
  case plus => apply LowersAt.plus <;> assumption
  case plusZeroId => apply LowersAt.plusZeroId <;> assumption
  case minusInt => apply LowersAt.minusInt <;> assumption
  case minus => apply LowersAt.minus <;> assumption
  case timesInt => apply LowersAt.timesInt <;> assumption
  case times => apply LowersAt.times <;> assumption
  case uminusInt => apply LowersAt.uminusInt <;> assumption
  case minusZeroNeg => apply LowersAt.minusZeroNeg <;> assumption
  case bv2int => apply LowersAt.bv2int <;> assumption
  case bv2intSigned => apply LowersAt.bv2intSigned <;> assumption
  case int2bv => apply LowersAt.int2bv <;> assumption
  case int2bvSigned => apply LowersAt.int2bvSigned <;> assumption
  case strLit => apply LowersAt.strLit <;> assumption
  case strConcat => apply LowersAt.strConcat <;> assumption
  case concatNil => apply LowersAt.concatNil <;> assumption
  case strLen => apply LowersAt.strLen <;> assumption
  case substr => apply LowersAt.substr <;> assumption
  case strLitS => apply LowersAt.strLitS <;> assumption
  case strConcatS => apply LowersAt.strConcatS <;> assumption
  case substrS => apply LowersAt.substrS <;> assumption
  case uminus => apply LowersAt.uminus <;> assumption
  case ratBin => apply LowersAt.ratBin <;> assumption
  case ratNeg => apply LowersAt.ratNeg <;> assumption
  case plusZeroReal => apply LowersAt.plusZeroReal <;> assumption
  case timesOneReal => apply LowersAt.timesOneReal <;> assumption
  case timesOne => apply LowersAt.timesOne <;> assumption
  case divInt => apply LowersAt.divInt <;> assumption
  case modInt => apply LowersAt.modInt <;> assumption
  case remInt => apply LowersAt.remInt <;> assumption
  case div => apply LowersAt.div <;> assumption
  case rem => apply LowersAt.rem <;> assumption
  case mod => apply LowersAt.mod <;> assumption
  case lt => apply LowersAt.lt <;> assumption
  case gt => apply LowersAt.gt <;> assumption
  case le => apply LowersAt.le <;> assumption
  case ge => apply LowersAt.ge <;> assumption
  case cmpChar => apply LowersAt.cmpChar <;> assumption
  case not => apply LowersAt.not <;> assumption
  case notGt => apply LowersAt.notGt <;> assumption
  case notGe => apply LowersAt.notGe <;> assumption
  case notLt => apply LowersAt.notLt <;> assumption
  case notLe => apply LowersAt.notLe <;> assumption
  case notNot => apply LowersAt.notNot <;> assumption
  case notTrue => apply LowersAt.notTrue <;> assumption
  case implOr => apply LowersAt.implOr <;> assumption
  case iteOr => apply LowersAt.iteOr <;> assumption
  case iteOrElse => apply LowersAt.iteOrElse <;> assumption
  case notImpl => apply LowersAt.notImpl <;> assumption
  case implTrue => apply LowersAt.implTrue <;> assumption
  case notAndNil => apply LowersAt.notAndNil <;> assumption
  case notAndCons => apply LowersAt.notAndCons <;> assumption
  case implies => apply LowersAt.implies <;> assumption
  case impTrue =>
    apply LowersAt.impTrue <;> first | assumption | rwa [trueB_withInvPred]
  case iteJunct => apply LowersAt.iteJunct <;> assumption
  case selCtor => apply LowersAt.selCtor <;> assumption
  case andNil => apply LowersAt.andNil <;> assumption
  case andCons => apply LowersAt.andCons <;> assumption
  case andGuard => apply LowersAt.andGuard <;> assumption
  case orNil => apply LowersAt.orNil <;> assumption
  case orCons => apply LowersAt.orCons <;> assumption
  case orGroup => apply LowersAt.orGroup <;> assumption
  case orGuardLet => apply LowersAt.orGuardLet <;> assumption
  case andGroup => apply LowersAt.andGroup <;> assumption
  case known =>
    apply LowersAt.known <;> first | assumption | rwa [known_withInvPred]
  case ite => apply LowersAt.ite <;> assumption
  case iteVar => apply LowersAt.iteVar <;> assumption
  case assume => apply LowersAt.assume <;> assumption
  case dropAssume => apply LowersAt.dropAssume <;> assumption
  case dropPropAssume => apply LowersAt.dropPropAssume <;> assumption
  case forallQ => apply LowersAt.forallQ <;> assumption
  case propAssume => apply LowersAt.propAssume <;> assumption
  case lemmaAssume => apply LowersAt.lemmaAssume <;> assumption
  case propNot => apply LowersAt.propNot <;> assumption
  case propImplies => apply LowersAt.propImplies <;> assumption
  case propEquals => apply LowersAt.propEquals <;> assumption
  case propIf => apply LowersAt.propIf <;> assumption
  case propAndNil => apply LowersAt.propAndNil <;> assumption
  case propAndCons => apply LowersAt.propAndCons <;> assumption
  case propOrNil => apply LowersAt.propOrNil <;> assumption
  case propOrCons => apply LowersAt.propOrCons <;> assumption
  case tupleNil => apply LowersAt.tupleNil <;> assumption
  case tupleCons => apply LowersAt.tupleCons <;> assumption
  case call => apply LowersAt.call <;> assumption
  case callG => apply LowersAt.callG <;> assumption
  case app => apply LowersAt.app <;> assumption
  case appFn => apply LowersAt.appFn <;> assumption
  case beta => apply LowersAt.beta <;> assumption
  case betaInl => apply LowersAt.betaInl <;> assumption
  case unint => apply LowersAt.unint <;> assumption
  case unintT => apply LowersAt.unintT <;> assumption
  case uconst => apply LowersAt.uconst <;> assumption
  case uconstRef => apply LowersAt.uconstRef <;> assumption
  case uconstRefProp => apply LowersAt.uconstRefProp <;> assumption
  case unintRef => apply LowersAt.unintRef <;> assumption
  case unintRefTyp => apply LowersAt.unintRefTyp <;> assumption
  case unintTyp => apply LowersAt.unintTyp <;> assumption
  case unintRefLet => apply LowersAt.unintRefLet <;> assumption
  case unintRefGuard => apply LowersAt.unintRefGuard <;> assumption
  case unintRefGuardLet => apply LowersAt.unintRefGuardLet <;> assumption
  case unintRefProp => apply LowersAt.unintRefProp <;> assumption
  case unintRefPropLet => apply LowersAt.unintRefPropLet <;> assumption
  case unintRes => apply LowersAt.unintRes <;> assumption
  case valTyp => apply LowersAt.valTyp <;> assumption
  case guardTyp => apply LowersAt.guardTyp <;> assumption
  case varTyp => apply LowersAt.varTyp <;> assumption
  case appTyp => apply LowersAt.appTyp <;> assumption
  case appResTyp => apply LowersAt.appResTyp <;> assumption
  case inline => apply LowersAt.inline <;> assumption
  case inlineArgs => apply LowersAt.inlineArgs <;> assumption
  case tupleSel => apply LowersAt.tupleSel <;> assumption
  case tupSel => apply LowersAt.tupSel <;> assumption
  case tupSelK => apply LowersAt.tupSelK <;> assumption
  case tdSel => apply LowersAt.tdSel <;> assumption
  case tdMk => apply LowersAt.tdMk <;> assumption
  case tupAny => apply LowersAt.tupAny <;> assumption
  case adt => apply LowersAt.adt <;> assumption
  case isCtor => apply LowersAt.isCtor <;> assumption
  case isCtorData => apply LowersAt.isCtorData <;> assumption
  case sel => apply LowersAt.sel <;> assumption
  case adtData => apply LowersAt.adtData <;> assumption
  case adtInv => apply LowersAt.adtInv <;> assumption
  case adtInvLet => apply LowersAt.adtInvLet <;> assumption
  case adtInvCall => apply LowersAt.adtInvCall <;> assumption
  case adtInvCallB => apply LowersAt.adtInvCallB <;> assumption
  case adtInvProp =>
    apply LowersAt.adtInvProp <;> first | assumption | exact hip _ _ ‹_›
  case selData => apply LowersAt.selData <;> assumption
  case quot => apply LowersAt.quot <;> assumption
  case quotInv => apply LowersAt.quotInv <;> assumption
  case read => apply LowersAt.read <;> assumption
  case selRead => apply LowersAt.selRead <;> assumption
  case eqKept => apply LowersAt.eqKept <;> assumption
  case member => apply LowersAt.member <;> assumption
  case subset => apply LowersAt.subset <;> assumption
  case foldSet => apply LowersAt.foldSet <;> assumption
  case setLet => apply LowersAt.setLet <;> assumption
  case setAdd => apply LowersAt.setAdd <;> assumption
  case setUnion => apply LowersAt.setUnion <;> assumption
  case setInter => apply LowersAt.setInter <;> assumption
  case setDiff => apply LowersAt.setDiff <;> assumption
  case mapApply => apply LowersAt.mapApply <;> assumption
  case mapUpdated => apply LowersAt.mapUpdated <;> assumption
  case mapMerge => apply LowersAt.mapMerge <;> assumption
  case constMap => apply LowersAt.constMap <;> assumption
  case finiteMapCons => apply LowersAt.finiteMapCons <;> assumption
  case finiteMapLet => apply LowersAt.finiteMapLet <;> assumption
  case fpLit => apply LowersAt.fpLit <;> assumption
  case rmLit => apply LowersAt.rmLit <;> assumption
  case fpCmp => apply LowersAt.fpCmp <;> assumption
  case fpCls => apply LowersAt.fpCls <;> assumption
  case fpUn => apply LowersAt.fpUn <;> assumption
  case fpBin => apply LowersAt.fpBin <;> assumption
  case fpRUn => apply LowersAt.fpRUn <;> assumption
  case fpRBin => apply LowersAt.fpRBin <;> assumption
  case fpFma => apply LowersAt.fpFma <;> assumption
  case fpCast => apply LowersAt.fpCast <;> assumption
  case fpOfBv => apply LowersAt.fpOfBv <;> assumption
  case fpOfReal => apply LowersAt.fpOfReal <;> assumption
  case fpFromBits => apply LowersAt.fpFromBits <;> assumption
  case fpToReal => apply LowersAt.fpToReal <;> assumption
  case fpToBvU => apply LowersAt.fpToBvU <;> assumption
  case fpToBvS => apply LowersAt.fpToBvS <;> assumption
  case fpToBvEnc => apply LowersAt.fpToBvEnc <;> assumption
  case lam => apply LowersAt.lam <;> assumption
  case lamLet => apply LowersAt.lamLet <;> assumption

theorem Lowers.withInvPred (hip : ∀ c x, S.invPred c = some x → ip c = some x)
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers S Γ e e' k) :
    Lowers (S.withInvPred ip) Γ e e' k :=
  LowersAt.withInvPred (S := S.at []) (ip := ip) hip h

theorem Funs.withInvPred {Gs : Graph} {O : Oracle} {Ps P : Program}
    (hip : ∀ c x, S.invPred c = some x → ip c = some x) (h : Funs Gs O Ps P S) :
    Funs Gs O Ps P (S.withInvPred ip) := by
  intro f o g ks k hf hG
  obtain ⟨tparams, params, params', body, body1, body', h1, h2, h3, h4, h5, h6, h7⟩ := h f o g ks k hf hG
  exact ⟨tparams, params, params', body, body1, body', h1, h2, h3, h4, h5, h6,
    Lowers.withInvPred (S := S.scope o tparams) hip h7⟩

instance {Gs : Graph} [h : S.Selects Gs] : (S.withInvPred ip).Selects Gs := ⟨h.none, h.fuel⟩

instance {Gs : Graph} [h : S.Applies Gs] : (S.withInvPred ip).Applies Gs := ⟨h.clo, h.beta⟩

theorem Ctors.withInvPred {Ps P : Program} (h : Ctors Ps P S) : Ctors Ps P (S.withInvPred ip) :=
  { h with }

theorem ValuesOk.withInvPred {CT : DCodes} {C : Codes} {Cd : Vals} {Gs G : Graph} {O : Oracle}
    {Ps : Program} (h : ValuesOk CT S C Cd Gs G O Ps) : ValuesOk CT (S.withInvPred ip) C Cd Gs G O Ps :=
  { h with }

/-- The source of `S` is that of `S` with the invariants of `ip` lowered to predicates of the
query, where these decide them (`InvPOk`). -/
theorem Source.withInvPred {Gs G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : Source Gs G O Ps P S C Cd CT)
    (hp : InvPOk Gs G O Ps P (S.withInvPred ip) C Cd CT) :
    Source Gs G O Ps P (S.withInvPred ip) C Cd CT :=
  { h with invP := hp }

end Inox.Lowered
