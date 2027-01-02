/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Captures
public import Inox.Joined.TabArgs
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
public import Inox.Joined.ProjFn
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

section
variable {O : Oracle} {R : InputRead} {L : Link} {S : List Id}

/-- A value of the kind of a field of a type of `plainField` is of that type, where those of the
kinds of the sorts of `S` are. -/
theorem clo_field_val (hS : L.CloSorts R S) {k : LK} {v : Value}
    (h1 : ∀ i, k = .data i → i ∈ S →
      OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v ∧
      TCV O R.program (.ADTType (L.srt i) (L.instTargs R i)) v)
    (h3 : k = .int → ∃ n, v = .IntV n) (h4 : k = .bool → ∃ b, v = .BoolV b) :
    ∀ T, plainField S (L.ins R) T = true → k = fieldKindOfTy L.nm T →
      OfTy R.ctors R.sorts T v ∧ TCV O R.program (erase T) v
  | .IntegerType, _, hk => by obtain ⟨n, rfl⟩ := h3 hk; exact ⟨.int n, .base rfl⟩
  | .BooleanType, _, hk => by obtain ⟨n, rfl⟩ := h4 hk; exact ⟨.bool n, .base rfl⟩
  | .ADTType s Us, hp, hk => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hm, hs⟩, hU⟩ := hp
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, _⟩ := hS _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [fieldKindOfTy, heU] at hk
    have := h1 _ hk hm
    simp only [Link.ins] at hs hU
    rw [hs, ← hU] at this
    simpa only [erase, heU] using this
  | .RefinementType x T p, hp, hk => by
    obtain ⟨a, b⟩ := clo_field_val hS h1 h3 h4 T hp hk
    rw [erase_refinement]
    exact ⟨.refine a, b⟩
  | .UnitType, hp, _ | .CharType, hp, _ | .RealType, hp, _ | .StringType, hp, _
  | .BVType _ _, hp, _ | .FPType _ _, hp, _ | .RoundingModeType, hp, _ | .TypeParameter _, hp, _
  | .TupleType _, hp, _ | .SetType _, hp, _ | .BagType _, hp, _ | .MapType _ _, hp, _
  | .FunctionType _ _, hp, _ | .PropType, hp, _ | .PiType _ _, hp, _
  | .SigmaType _ _, hp, _ => by simp [plainField] at hp

/-- A value of the kind of a field of a type of `plainField` is related with itself by results, where
those of the kinds of the sorts of `S` are. -/
theorem clo_field_per (hS : L.CloSorts R S) {k : LK} {v : Value}
    (hv : (∀ i, k = .data i → i ∈ S →
        OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v ∧
        TCV O R.program (.ADTType (L.srt i) (L.instTargs R i)) v) ∧
      (∀ i σ fs, k = .tuple ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) →
        L.rich i = false → (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
          ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts (Inox.Simplified.substParams σ fs) vs ∧
            TCVL O R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs) ∧
      (k = .int → ∃ n, v = .IntV n) ∧ (k = .bool → ∃ b, v = .BoolV b))
    (h1 : ∀ i, k = .data i → i ∈ S → perTy R.program (.ADTType (L.srt i) (L.instTargs R i)) = true →
      PerS O R.program (.ADTType (L.srt i) (L.instTargs R i)) v v) :
    ∀ T, plainField S (L.ins R) T = true → k = fieldKindOfTy L.nm T →
      perTy R.program (erase T) = true → PerS O R.program (erase T) v v
  | .IntegerType, hp, hk, _ | .BooleanType, hp, hk, _ =>
    perT_self_fo (by simp only [erase, FoTy, foTy]) (by simp [FoKeysB, foKeys, keyCTy, erase]) (clo_field_val hS hv.1 hv.2.2.1 hv.2.2.2 _ hp hk).2
  | .ADTType s Us, hp, hk, ht => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hm, hs⟩, hU⟩ := hp
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, _⟩ := hS _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [fieldKindOfTy, heU] at hk
    have := h1 _ hk hm
    simp only [Link.ins] at hs hU
    rw [hs, ← hU] at this
    simp only [erase, heU] at ht ⊢
    exact this ht
  | .RefinementType x T p, hp, hk, ht => by
    rw [erase_refinement] at ht ⊢
    exact clo_field_per hS hv h1 T (by simpa only [plainField] using hp)
      (by simpa only [fieldKindOfTy] using hk) ht
  | .UnitType, hp, _, _ | .CharType, hp, _, _ | .RealType, hp, _, _ | .StringType, hp, _, _
  | .BVType _ _, hp, _, _ | .FPType _ _, hp, _, _ | .RoundingModeType, hp, _, _ | .TypeParameter _, hp, _, _
  | .TupleType _, hp, _, _ | .SetType _, hp, _, _ | .BagType _, hp, _, _ | .MapType _ _, hp, _, _
  | .FunctionType _ _, hp, _, _ | .PropType, hp, _, _ | .PiType _ _, hp, _, _
  | .SigmaType _ _, hp, _, _ => by simp [plainField] at hp

/-- The values of the kinds of the sorts of `S` (`CloSorts`), with function values in their
fields, are of their types. -/
theorem clo_of_has (hS : L.CloSorts R S) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ i, k = .data i → i ∈ S →
      OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v ∧
      TCV O R.program (.ADTType (L.srt i) (L.instTargs R i)) v) ∧
    (∀ i σ fs, k = .tuple ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) →
      L.rich i = false → (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
        ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts (Inox.Simplified.substParams σ fs) vs ∧
          TCVL O R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs) ∧
    (k = .int → ∃ n, v = .IntV n) ∧ (k = .bool → ∃ b, v = .BoolV b) := by
  induction h with
  | int n => exact ⟨by simp, by simp, fun _ => ⟨n, rfl⟩, by simp⟩
  | bool b => exact ⟨by simp, by simp, by simp, fun _ => ⟨b, rfl⟩⟩
  | tupleNil =>
    refine ⟨by simp, fun i σ fs h _ _ => ?_, by simp, by simp⟩
    cases fs with
    | nil => exact ⟨[], rfl, by simp only [Inox.Simplified.substParams]; exact .nil, .nil⟩
    | cons p _ => cases p; simp [Inox.Simplified.substParams] at h
  | @tupleCons k ks v vs hv _ ih1 ihr =>
    refine ⟨by simp, fun i σ fs h hri hp => ?_, by simp, by simp⟩
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at h
    | cons p fs =>
      obtain ⟨f, T⟩ := p
      simp only [Inox.Simplified.substParams, List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      obtain ⟨ws, hws, hofs, htc⟩ := ihr.2.1 i σ fs (by rw [hks]) hri fun g U hm => hp g U (by simp [hm])
      cases hws
      have key : OfTy R.ctors R.sorts (Inox.Simplified.substTy σ T) v ∧
          TCV O R.program (erase (esubst (fun x => σ.lookup x) T)) v := by
        rcases hp f T (by simp) with ⟨hpf, he⟩ | ⟨harr, g, U, hg, hU, he⟩
        · rw [fieldKind_nfn L R hri (clo_notRich hS hpf) (nfn_of_plainField hpf), fieldKindOf] at hk
          rw [← he]
          exact clo_field_val hS ih1.1 ih1.2.2.1 ih1.2.2.2 _ hpf hk
        · rw [hg] at hk
          subst hk
          cases hv with
          | code hc =>
          obtain ⟨U', hU', hfp, -, -⟩ := hc
          rw [hU] at hU'
          cases hU'
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨ofTy_closure (isFnTy_arrowAt σ T ▸ harr), he ▸ hfp.2⟩
      exact ⟨v :: _, rfl, by simp only [Inox.Simplified.substParams]; exact .cons key.1 hofs,
        by simp only [param_types, List.map_cons, erase_all]; exact .cons key.2 htc⟩
  | @data i c tps ks vs hc _ _ ih =>
    refine ⟨fun s0 hs0 hm => ?_, by simp, by simp, by simp⟩
    cases hs0
    obtain ⟨fs, hl, -, rfl, rfl⟩ := link_kinds_inv hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, hls, hlen, herase, hri, hcs⟩ := hS i hm
    rw [instFields_eq, instFieldsA_of hls] at ih
    obtain ⟨ws, hws, hofs, htc⟩ := ih.2.1 _ _ _ rfl hri (hcs _ _ hmem)
    cases hws
    refine ⟨.adt hl hls hlen hofs herase, .adt (Fs := (param_types fs).map
      (esubst fun x => (tparams.zip (L.instTargs R i)).lookup x)) ?_ htc (fun h => by
      simp [sortEq, pSs, InputRead.program, hls] at h) rfl⟩
    show ctorTys R.ctors R.sorts (L.srt i) _ c = _
    simp [ctorTys, hl, hls, hlen]
  | _ => exact ⟨by simp, by simp, by simp, by simp⟩

/-- The values of the kinds of the sorts of `S` (`CloSorts`), of types that the relation of the classes
by results speaks of, are related with themselves. -/
theorem clo_per (on : ByResults.on) (hS : L.CloSorts R S) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ i, k = .data i → i ∈ S → perTy R.program (.ADTType (L.srt i) (L.instTargs R i)) = true →
      PerS O R.program (.ADTType (L.srt i) (L.instTargs R i)) v v) ∧
    ∀ i σ fs, k = .tuple ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) →
      L.rich i = false → (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
        perTys R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) = true →
          ∃ vs, v = .TupleV vs ∧ PerL (fnSpec O R.program)
            (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs vs := by
  have h0 := h
  induction h with
  | tupleNil =>
    refine ⟨by simp, fun i σ fs h _ _ _ => ?_⟩
    cases fs with
    | nil => exact ⟨[], rfl, by simp only [param_types, List.map_nil, erase_all, PerL]⟩
    | cons p _ => cases p; simp [Inox.Simplified.substParams] at h
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    refine ⟨by simp, fun i σ fs h hri hp hpt => ?_⟩
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at h
    | cons p fs =>
      obtain ⟨f, T⟩ := p
      simp only [Inox.Simplified.substParams, List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      simp only [param_types, List.map_cons, erase_all, perTys, Bool.and_eq_true] at hpt
      obtain ⟨ws, hws, hpl⟩ := (ihr hr).2 i σ fs (by rw [hks]) hri (fun g U hm => hp g U (by simp [hm])) hpt.2
      cases hws
      have key : PerS O R.program (erase (esubst (fun x => σ.lookup x) T)) v v := by
        rcases hp f T (by simp) with ⟨hpf, he⟩ | ⟨harr, g, U, hg, hU, he⟩
        · rw [fieldKind_nfn L R hri (clo_notRich hS hpf) (nfn_of_plainField hpf), fieldKindOf] at hk
          rw [← he] at hpt ⊢
          exact clo_field_per hS (clo_of_has hS hv) (ih1 hv).1 _ hpf hk hpt.1
        · rw [hg] at hk
          subst hk
          cases hv with
          | code hc =>
          obtain ⟨U', hU', -, -, hs⟩ := hc
          rw [hU] at hU'
          cases hU'
          exact he ▸ hs on
      exact ⟨v :: _, rfl, by
        simp only [param_types, List.map_cons, erase_all, PerL]; exact ⟨key, hpl⟩⟩
  | @data i c tps ks vs hc hr _ ih =>
    refine ⟨fun s0 hs0 hm hp => ?_, by simp⟩
    cases hs0
    obtain ⟨-, ht⟩ := (clo_of_has hS h0).1 _ rfl hm
    cases hf : perFo R.program (.ADTType (L.srt i) (L.instTargs R i))
    swap
    · exact perT_self_fo (perFo_fo hf) (perFo_keysB hf) ht
    obtain ⟨fs, hl, -, rfl, rfl⟩ := link_kinds_inv hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, hls, hlen, herase, hri, hcs⟩ := hS i hm
    replace ih := ih hr
    rw [instFields_eq, instFieldsA_of hls] at ih
    have hF : ctorTys R.ctors R.sorts (L.srt i) (L.instTargs R i) c = some ((param_types fs).map
        (esubst fun x => (tparams.zip (L.instTargs R i)).lookup x)) := by
      simp [ctorTys, hl, hls, hlen]
    obtain ⟨ws, hws, hpl⟩ := ih.2 _ _ _ rfl hri (hcs _ _ hmem)
      (perTys_iff.2 fun F hF' => (perTy_rk_adt hp hf hF F hF').1)
    cases hws
    exact perT_adt_intro hp hF ht hpl
  | _ => exact ⟨by simp, by simp⟩

end

section
variable {O : Oracle} {R : InputRead} {L : Link}

/-- A value of the kind of a type of `argP` is of the type. -/
theorem argP_of_has
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (ha : L.argP R T = true) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x) :
    OfTy R.ctors R.sorts T x ∧ TCV O R.program (erase T) x := by
  rw [argL_argK ha] at h
  have h0 := argL_ofTy (dsIn_link L R) (richIn_link L R fun _ h => h) hS ha h
  have hC : HasColls (Dist O R.program) x := hasColls_of_has (fun _ h => h) (foCtors_link hS) h
    (argL_foK (E := L.foE R) (dsIn_link L R) (fun i h => Bool.or_eq_true_iff.mpr (.inl h))
      (richIn_link L R (fo := R.fo) fun _ h => h).el (plainSorts_erased hS) ha)
  exact ⟨h0, (argL_tcva (A' := .admitted O R.program) (P := R.program)
    (richIn_link L R fun _ h => h) hS (fun _ h => InputRead.fo_fo h) T ha h0 hC).1⟩

/-- The values of the kind of a dispatcher of codes are of the type of its function values. -/
theorem cg_of_has {T : Ty} {g : Id} (hg : fnTyGraph (L.cg R) T = some g) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (.code g) x) :
    (∃ ps b e, x = .ClosureV ps b e) ∧ TCV O R.program (erase T) x := by
  cases h with
  | code hc =>
  obtain ⟨T'', hT'', hfp, -, -⟩ := hc
  obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
  rw [hT'] at hT''
  cases hT''
  exact ⟨funPlain_closure hfp, he ▸ hfp.2⟩

mutual
/-- The types of `Link.argP` are of `Link.argN`. -/
theorem argP_argN {L : Link} {R : InputRead} : ∀ {T : Ty}, L.argP R T = true → L.argN R T = true
  | .RefinementType _ T _, h => by
    simp only [Link.argP, argL] at h; simp only [Link.argN]; exact argP_argN h
  | .TupleType Ts, h => by
    simp only [Link.argP, argL] at h; simp only [Link.argN]; exact argPs_argNs h
  | .SetType _, h | .MapType _ _, h | .ADTType _ _, h => by
    simp only [Link.argN, h, Bool.true_or]
  | .FunctionType _ _, h | .PiType _ _, h => by simp [Link.argP, argL] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .BagType _, h | .PropType, h | .SigmaType _ _, h => by simpa only [Link.argN] using h
theorem argPs_argNs {L : Link} {R : InputRead} : ∀ {Ts : List Ty},
    argLs (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo Ts = true → L.argNs R Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [argLs, Bool.and_eq_true] at h
    simp only [Link.argNs, argP_argN (L := L) (R := R) (T := T) h.1, argPs_argNs h.2, Bool.and_self]
end

/-- What `Link.argN` asks of a type of maps, where it isn't of `Link.argP`: no kind of `ekOf`, keys of
`Link.argP` and values of `Link.argN`. -/
theorem argN_map {L : Link} {R : InputRead} {A B : Ty} (h : L.argN R (.MapType A B) = true) :
    L.argP R (.MapType A B) = true ∨
      ekOf L.τ (L.ds R) (.MapType A B) = none ∧ L.argP R A = true ∧ L.argN R B = true := by
  simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with (h | ⟨⟨⟨⟨he, ha⟩, -⟩, hb⟩, -⟩) | ht
  · exact .inl h
  · exact .inr ⟨he, ha, hb⟩
  · obtain ⟨hf, hA, hB, -⟩ := argT_spec ht
    exact .inr ⟨ekOf_map_fin hf, hA, argP_argN hB⟩

mutual
/-- A value of the kind of a type of `argN` is of the type, as `OfTy` types it and at its erasure. -/
theorem argN_of_has
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {T : Ty}, L.argN R T = true → ∀ {x : Value},
      Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x →
        OfTy R.ctors R.sorts T x ∧ TCV O R.program (erase T) x
  | .FunctionType As B, ha, x, h => by
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    obtain ⟨⟨ps, b, e, rfl⟩, ht⟩ := cg_of_has hg h
    exact ⟨.fn, ht⟩
  | .PiType qs B, ha, x, h => by
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    obtain ⟨⟨ps, b, e, rfl⟩, ht⟩ := cg_of_has hg h
    exact ⟨.pi, ht⟩
  | .RefinementType _ T _, ha, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    obtain ⟨h1, h2⟩ := argN_of_has hS hcl ha h
    rw [erase_refinement]
    exact ⟨.refine h1, h2⟩
  | .TupleType Ts, ha, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    obtain ⟨vs, rfl⟩ := has_tuple_inv h
    obtain ⟨h1, h2⟩ := argNs_of_has hS hcl ha h
    simp only [erase]
    exact ⟨.tuple (ofTys_of_forall h1), .tuple h2⟩
  | .SetType E, ha, x, h => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    rcases ha with ha | ⟨⟨he, ha⟩, -⟩
    · exact argP_of_has hS ha h
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | @mset _ _ t xs hx hA hn hc =>
    have hp := fun x hm => argN_of_has hS hcl ha (hx x hm)
    simp only [erase]
    have hcoll : Asked (Ask.admitted O R.program (.SetType (erase E)) (.SetV t xs)) := ⟨hc⟩
    exact ⟨.set (fun x hm => (hp x hm).1) (hA _ rfl) (nodup_of_distinct hn),
      .set (tcve_iff.2 fun x hm => (hp x hm).2)
        (storedOk_iff.mpr ⟨(hA _ rfl).trans (erase_erase E).symm, hn⟩)⟩
  | .MapType A B, ha, x, h => by
    rcases argN_map ha with ha | ⟨he, ha, hb⟩
    · exact argP_of_has hS ha h
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | @mmap _ _ _ _ tA tB es d hk hw hd hA hB hn hc =>
    have hn' := hn
    rw [show entryKeys _ = map_keys _ from
      (entryKeys_eq_map _).trans (map_keys_eq _).symm] at hn' hc
    have hpk := fun a b hm => argP_of_has hS ha (hk a b hm)
    have hpw := fun a b hm => argN_of_has hS hcl hb (hw a b hm)
    have hpd := argN_of_has hS hcl hb hd
    simp only [erase]
    have hcoll : Asked (Ask.admitted O R.program (.MapType (erase A) (erase B)) (.MapV tA tB es d)) :=
      ⟨hc⟩
    exact ⟨.map (fun a b hm => (hpk a b hm).1) (fun a b hm => (hpw a b hm).1) hpd.1 (hA _ rfl)
        (hB _ rfl) (nodup_of_distinct hn'),
      .map (tcvm_iff.2 fun a b hm => ⟨(hpk a b hm).2, (hpw a b hm).2⟩) hpd.2
        ⟨storedOk_iff.mpr ⟨(hA _ rfl).trans (erase_erase A).symm, hn'⟩,
          (hB _ rfl).trans (erase_erase B).symm⟩⟩
  | .ADTType s Us, ha, x, h => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at ha
    rcases ha with (ha | ⟨ha, -⟩) | ha
    · exact argP_of_has hS ha h
    rotate_left
    · -- a datatype whose values are the same where they are lowered to one value
      obtain ⟨hd, hkd, -, hq⟩ := toldArg_spec ha
      have ho := kA_ofTy (kindsA_link hkd) (fun _ _ _ h => by cases h) _ x _ (Nat.lt_succ_self _) (kA_kdom hd) h
      exact ⟨ho, kA_tcv (P := R.program) (kindsA_link hkd) hq (fun _ _ _ h => by cases h) (fun _ h => h) _ x _
        (Nat.lt_succ_self _) (kA_kdom hd) h ho⟩
    rcases ha with ha | ⟨hkf, hd⟩
    swap
    · -- a datatype whose values are lowered along the types of its fields
      have hA := kindsF_link hkf
      have hk : kA L.τ L.kfdom L.nmE (L.cgFn R) (.ADTType s Us) = some (.data (L.nmE s Us)) := by
        simp only [kA, hd, ite_true]
      have hcg : ∀ {T : Ty} {g : Id} {v : Value}, L.cgFn R T = some g → CodeTy O R L g v →
          (∃ ps b e, v = .ClosureV ps b e) ∧ TCV O R.program (erase T) v := fun hg hc =>
        cg_of_has (Option.filter_eq_some_iff.mp hg).1 (.code hc)
      have ho := kA_ofTy hA (fun _ _ _ hg hc => (hcg hg hc).1) _ x _ (Nat.lt_succ_self _) hk h
      exact ⟨ho, kA_tcv (P := R.program) hA (kfdom_eqEv hkf)
        (fun _ _ _ hg hc => by
        have := (hcg hg hc).2
        rwa [erase_erase] at this) (fun _ h => h) _ x _ (Nat.lt_succ_self _) hk h ho⟩
    obtain ⟨i, he, hs, hU, hn⟩ := cloArg_spec hcl ha
    cases he
    simp only [erase, hU]
    exact (clo_of_has hcl h).1 i (by simp only [argK, valK, hU]; exact congrArg LK.data hn) hs
  | .IntegerType, ha, x, h | .BooleanType, ha, x, h | .UnitType, ha, x, h | .CharType, ha, x, h
  | .RealType, ha, x, h | .StringType, ha, x, h | .FPType _ _, ha, x, h
  | .RoundingModeType, ha, x, h | .BVType _ _, ha, x, h | .TypeParameter _, ha, x, h
  | .BagType _, ha, x, h | .PropType, ha, x, h
  | .SigmaType _ _, ha, x, h => by simp only [Link.argN] at ha; exact argP_of_has hS ha h
/-- `argN_of_has` position by position. -/
theorem argNs_of_has
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {Ts : List Ty}, L.argNs R Ts = true → ∀ {xs : List Value},
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (argKs L.τ (L.ds R) (L.cg R) Ts)) (.TupleV xs) →
        List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧ TCVL O R.program (erase_all Ts) xs
  | [], _, [], _ => by simp only [erase_all]; exact ⟨.nil, .nil⟩
  | [], _, _ :: _, h => by cases h
  | T :: Ts, ha, xs, h => by
    simp only [Link.argNs, Bool.and_eq_true] at ha
    simp only [argKs] at h
    cases h with
    | tupleCons h1 hr =>
    have a := argN_of_has hS hcl ha.1 h1
    have b := argNs_of_has hS hcl ha.2 hr
    simp only [erase_all]
    exact ⟨.cons a.1 b.1, .cons a.2 b.2⟩
end

omit [FunTyping] in
/-- The function values of the kind of a dispatcher of codes are ones that the classes speak of. -/
theorem cg_per {T : Ty} {g : Id} (hg : fnTyGraph (L.cg R) T = some g) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (.code g) x) (on : ByResults.on) :
    PerS O R.program (erase T) x x := by
  cases h with
  | code hc =>
  obtain ⟨T'', hT'', -, -, hs⟩ := hc
  obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
  rw [hT'] at hT''
  cases hT''
  exact he ▸ hs on

/-- `CVals` at erased types, position by position. -/
theorem vals_erase {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    CVals O P (erase_all Ts) vs → List.Forall₂ (fun A v => CVal O P (erase A) v) Ts vs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp only [erase_all] at h; cases h.1
  | _ :: _, [], h => by simp only [erase_all] at h; cases h.1
  | _ :: _, _ :: _, h => by
    simp only [erase_all] at h
    exact .cons (vals_cons h).1 (vals_erase (vals_cons h).2)

/-- The parts of values that the classes speak of are ones that they speak of (`PartsH`). -/
theorem partsH_val {O : Oracle} {P : Program} {T : Id → List Ty → Option (Id × List LK)}
    {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    (hT : KindsA (pCs P) (pSs P) T τ dom nm cg) :
    PartsH (pCs P) (pSs P) dom fun A v => CVal O P (erase A) v where
  refine h := by rwa [erase_refinement] at h
  sigma h := by rwa [← erase_bareTy, bareTy] at h
  tuple h := by
    simp only [erase] at h
    obtain ⟨_, e, h⟩ := val_tuple h
    cases e; exact vals_erase h
  set h := by
    simp only [erase] at h
    obtain ⟨_, _, e, h, -⟩ := val_set h
    cases e; exact h
  map h := by
    simp only [erase] at h
    obtain ⟨_, _, _, _, e, h, hd, -⟩ := val_map h
    cases e; exact ⟨h, hd⟩
  adt {s tps c t vs} hd h := by
    simp only [erase] at h
    obtain ⟨_, _, Fs, e, hF, hf, -⟩ := val_adt h
    cases e
    unfold ctorTys at hF
    split at hF
    · next c' s' fs s2 tparams inv eq hc hs =>
      split at hF <;> cases hF
      next hq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨rfl, -⟩ := hq
      obtain ⟨_, _, he⟩ := (Inox.Simplified.lookup_ctor_mem hc).2
      cases he
      obtain rfl := lookup_sort_name hs
      exact vals_erase (by rw [erase_fieldsAt hT hd hc hs]; exact hf)
    · cases hF

/-- `fnK_has` for the values that the classes speak of. -/
theorem fnK_has_val {O : Oracle} {R : InputRead} {L : Link} {T : Ty} {k : LK} (h : L.fnK R T = some k)
    {Cd : Vals}
    (hC : ∀ F g ps b e, L.cgFn R (erase F) = some g →
      CVal O R.program (erase F) (.ClosureV ps b e) → Cd g (.ClosureV ps b e))
    (hCd : HasData R.ctors R.sorts Cd)
    (hcl : ∀ A x, OfTy R.ctors R.sorts A x → TCV O R.program (erase A) x → Cd.CollOf x)
    {x : Value} (hx : OfTy R.ctors R.sorts T x) (ht : CVal O R.program (erase T) x) :
    Has (L.sig R).kinds Cd k x := by
  obtain ⟨hk, h1, -⟩ := fnK_spec h
  have hA := kindsF_link hk
  exact kA_hasH (H := fun A v => CVal O R.program (erase A) v) (partsH_val (P := R.program) hA) hA hC hCd
    (fun A x h hv => hcl A x h hv.1) _ x _
    (Nat.lt_succ_self _) hx ht h1

/-- The function values of a type with a graph that the classes speak of are of `CodeTy`. -/
theorem codeTy_cgFn {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {g : Id} (hk : L.kfIn R = false) (h : L.cgFn R T = some g) {v : Value}
    (hv : CVal O R.program (erase T) v) : CodeTy O R L g v := by
  obtain ⟨T', hT', hp, ht⟩ := cgFn_code hO hTW hk h hv.1
  refine ⟨T', hT', hp, ht, fun on => ?_⟩
  obtain ⟨hg, -⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
  rw [hT] at hT'
  cases hT'
  rw [he]
  exact hv.2 on

omit [FunTyping] in
/-- A value of the kind of a type of `argP`, that the relation of results speaks of, is related with
itself: it has no function values inside. -/
theorem argP_per
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (ha : L.argP R T = true) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x)
    (hp : perTy R.program (erase T) = true) : PerS O R.program (erase T) x x := by
  have ht := (argP_of_has hS ha h).2
  rw [argL_argK ha] at h
  have h0 := argL_tcv (O := O) (P := R.program) (richIn_link L R fun _ h => h) hS (fun _ h => InputRead.fo_fo h) T ha
    (argL_ofTy (dsIn_link L R) (richIn_link L R fun _ h => h) hS ha h)
  exact perS_foV _ _ _ (Nat.lt_succ_self _) h0.2 hp ht

mutual
/-- A value of the kind of a type of `argN` is one that the classes speak of, where the relation of
these classes speaks of the type. -/
theorem argN_val
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {T : Ty}, L.argN R T = true →
      (ByResults.on → perTy R.program (erase T) = true) → ∀ {x : Value},
      Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x →
        CVal O R.program (erase T) x
  | .FunctionType As B, ha, _, x, h => by
    refine ⟨(argN_of_has hS hcl ha h).2, ?_⟩
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    exact cg_per hg h
  | .PiType qs B, ha, _, x, h => by
    refine ⟨(argN_of_has hS hcl ha h).2, ?_⟩
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    exact cg_per hg h
  | .RefinementType _ T _, ha, hp, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    rw [erase_refinement] at hp ⊢
    exact argN_val hS hcl ha hp h
  | .TupleType Ts, ha, hp, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    obtain ⟨vs, rfl⟩ := has_tuple_inv h
    simp only [erase, perTy] at hp ⊢
    obtain ⟨h1, h2⟩ := argNs_val hS hcl ha hp h
    refine ⟨.tuple h1, fun on => ?_⟩
    exact perT_tuple.2 ⟨vs, vs, rfl, rfl, h2 on⟩
  | .ADTType s Us, ha, hp, x, h => by
    have ho := argN_of_has hS hcl ha h
    refine ⟨ho.2, fun on => ?_⟩
    have ha0 := ha
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at ha
    rcases ha with (ha | ⟨ha | ⟨hkf, hd⟩, -⟩) | ha
    rotate_right
    · obtain ⟨hd, hkd, -, hq⟩ := toldArg_spec ha
      exact kA_per (P := R.program) (kindsA_link hkd) hq (fun _ _ _ h => by cases h) (fun _ h => h) _ x _
        (Nat.lt_succ_self _) (kA_kdom hd) h ho.1 (hp on)
    · exact argP_per hS ha h (hp on)
    · obtain ⟨i, he, hs, hU, hn⟩ := cloArg_spec hcl ha
      cases he
      simp only [erase, hU] at hp ⊢
      exact (clo_per on hcl h).1 i (by simp only [argK, valK, hU]; exact congrArg LK.data hn) hs (hp on)
    · -- a datatype whose values are lowered along the types of its fields
      have hk : kA L.τ L.kfdom L.nmE (L.cgFn R) (.ADTType s Us) = some (.data (L.nmE s Us)) := by
        simp only [kA, hd, ite_true]
      exact kA_per (P := R.program) (kindsF_link hkf) (kfdom_eqEv hkf) (fun F g v hg hc => by
        have := cg_per (Option.filter_eq_some_iff.mp hg).1 (.code hc) on
        rwa [erase_erase] at this) (fun _ h => h) _ x _ (Nat.lt_succ_self _) hk h ho.1 (hp on)
  | .MapType A B, ha, hp, x, h => by
    have ho := argN_of_has hS hcl ha h
    refine ⟨ho.2, fun on => ?_⟩
    have hp := hp on
    rcases argN_map ha with ha | ⟨he, -, hb⟩
    · exact argP_per hS ha h hp
    simp only [erase] at hp ⊢
    have ht := ho.2
    simp only [erase] at ht
    cases hf : perFo R.program (.MapType (erase A) (erase B))
    swap
    · exact perT_self_fo (perFo_fo hf) (perFo_keysB hf) ht
    have hV := (perTy_rk_map hp hf).2.1
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | mmap hk hw hd _ _ _ =>
    exact perS_map hp ht ((argN_val hS hcl hb (fun _ => hV) hd).2 on) fun a b hm =>
      (argN_val hS hcl hb (fun _ => hV) (hw a b hm)).2 on
  | .SetType E, ha, hp, x, h => by
    have ho := argN_of_has hS hcl ha h
    refine ⟨ho.2, fun on => ?_⟩
    have hp := hp on
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    rcases ha with ha | ⟨⟨he, ha⟩, -⟩
    · exact argP_per hS ha h hp
    simp only [erase] at hp ⊢
    have ht := ho.2
    simp only [erase] at ht
    by_cases hf : foI R.program (.SetType (erase E))
    · exact perT_self_foI hf hp ht
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | mset hx _ _ _ =>
    exact perS_set hp ht fun y hy =>
      (argN_val hS hcl ha (fun _ => perTy_set hp) (hx y hy)).2 on
  | .IntegerType, ha, hp, x, h | .BooleanType, ha, hp, x, h | .UnitType, ha, hp, x, h
  | .CharType, ha, hp, x, h | .RealType, ha, hp, x, h | .StringType, ha, hp, x, h
  | .FPType _ _, ha, hp, x, h | .RoundingModeType, ha, hp, x, h | .BVType _ _, ha, hp, x, h
  | .TypeParameter _, ha, hp, x, h | .BagType _, ha, hp, x, h | .PropType, ha, hp, x, h => by
    have ht := (argN_of_has hS hcl ha h).2
    refine ⟨ht, fun on => ?_⟩
    have hf := hp on
    simp only [erase] at hf ht ⊢
    simp only [perTy] at hf
    exact perT_self_fo (perFo_fo hf) (perFo_keysB hf) ht
  | .SigmaType _ _, ha, hp, x, h => by
    simp only [Link.argN] at ha
    exact ⟨(argP_of_has hS ha h).2, fun on => argP_per hS ha h (hp on)⟩
/-- `argN_val` position by position. -/
theorem argNs_val
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {Ts : List Ty}, L.argNs R Ts = true →
      (ByResults.on → perTys R.program (erase_all Ts) = true) → ∀ {xs : List Value},
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (argKs L.τ (L.ds R) (L.cg R) Ts)) (.TupleV xs) →
        CVals O R.program (erase_all Ts) xs
  | [], _, _, [], _ => by simp only [erase_all]; exact ⟨.nil, fun _ => by simp only [PerL]⟩
  | [], _, _, _ :: _, h => by cases h
  | T :: Ts, ha, hp, xs, h => by
    simp only [Link.argNs, Bool.and_eq_true] at ha
    simp only [argKs] at h
    simp only [erase_all, perTys, Bool.and_eq_true] at hp ⊢
    cases h with
    | tupleCons h1 hr =>
    have a := argN_val hS hcl ha.1 (fun on => (hp on).1) h1
    have b := argNs_val hS hcl ha.2 (fun on => (hp on).2) hr
    refine ⟨.cons a.1 b.1, fun on => ?_⟩
    simp only [PerL]
    exact ⟨a.2 on, b.2 on⟩
end

end

/-- Closures are values of each type of function values, as `OfTy` types them. -/
theorem ofTy_arrow {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : isArrow T = true)
    {ps : List Param} {b : Expr} {e : Env} : OfTy cs ss T (.ClosureV ps b e) := by
  unfold isArrow at h
  split at h
  · exact .fn
  · exact .pi
  · cases h

/-- The values of a type of function values are closures. -/
theorem closure_of_arrow {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : isArrow T = true)
    {v : Value} (hv : OfTy cs ss T v) : ∃ ps b e, v = .ClosureV ps b e := by
  unfold isArrow at h
  split at h
  · cases hv; exact ⟨_, _, _, rfl⟩
  · cases hv; exact ⟨_, _, _, rfl⟩
  · cases h

/-- The relation of the classes by results speaks of the types of the parameters of the function values
that a function of the link applies. -/
theorem argTys_per {O : Oracle} {R : InputRead} {L : Link} [PerLink O R L] {g : Id} {Ts : List Ty} {U : Ty}
    (hT : L.appTy R g = some (.FunctionType Ts U)) (on : ByResults.on) :
    perTys R.program (erase_all Ts) = true := by
  have h := (PerLink.app (O := O) on _ _ hT).2
  simp only [erase, perTy, Bool.and_eq_true] at h
  exact h.1

/-- Arguments of the kinds of parameters of `ArgL` or of `fnArg` are of the types of the
parameters, as `OfTy` types them and as `ArgT` asks: a function value of a graph of `gt` is a
closure of the type of the graph, of the erasure of the parameter's type. -/
theorem args_of_has_fn {O : Oracle} {L : Link} {R : InputRead} {r : TermSteps}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
      true)
    (hcl : L.CloSorts R (L.cloSorts R)) (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      (ByResults.on → perTys R.program (erase_all Ts) = true) →
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
        List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts
  | [], [], _, _, _ => ⟨.nil, .nil⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | T :: Ts, x :: xs, hT, hp, h => by
    simp only [List.map_cons] at h
    simp only [erase_all, perTys, Bool.and_eq_true] at hp
    cases h with
    | tupleCons h1 hr =>
      obtain ⟨ih1, ih2⟩ :=
        args_of_has_fn hS hcl hgt (fun U hU => hT U (List.mem_cons_of_mem _ hU)) (fun on => (hp on).2) hr
      rcases hT T List.mem_cons_self with ha | hf | hc
      · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [paramKind_argK ha.1] at h1
        have h0 := argN_of_has hS hcl ha.2 h1
        exact ⟨.cons h0.1 ih1, .cons ⟨h0, (fun hf => by rw [ha.1] at hf; cases hf),
          (argN_val hS hcl ha.2 (fun on => (hp on).1) h1).2⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hf
        obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
        simp only [hn, hg] at h1
        cases h1 with
        | fn hc =>
        obtain ⟨T'', hT'', hfp, hty, hs⟩ := hc
        obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hg
        rw [hT'] at hT''
        cases hT''
        obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
        simp only at hpT
        subst hpT
        obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
        exact ⟨.cons (ofTy_arrow har) ih1, .cons ⟨⟨ofTy_arrow har, he ▸ hfp.2⟩, fun _ hH E => by
          rw [← he]; exact hty (by simpa only [Link.argTyped, hg] using hH) E, fun on => he ▸ hs on⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hc
        obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
        cases hfg : fnTyGraph L.fg T with
        | some g' =>
          simp only [hn, hfg] at h1
          cases h1 with
          | fn hc =>
          obtain ⟨T'', hT'', hfp, hty, hs⟩ := hc
          obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hfg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
          simp only at hpT
          subst hpT
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨.cons (ofTy_arrow har) ih1, .cons ⟨⟨ofTy_arrow har, he ▸ hfp.2⟩, fun _ hH E => by
            rw [← he]; exact hty (by simpa only [Link.argTyped, hfg] using hH) E, fun on => he ▸ hs on⟩ ih2⟩
        | none =>
          simp only [hn, hfg, hg] at h1
          cases h1 with
          | code hc =>
          obtain ⟨T'', hT'', hfp, hty, hs⟩ := hc
          obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨.cons (ofTy_arrow har) ih1, .cons ⟨⟨ofTy_arrow har, he ▸ hfp.2⟩, fun _ hH E => by
            rw [← he]; exact hty (by simpa only [Link.argTyped, hfg, hg] using hH) E, fun on => he ▸ hs on⟩ ih2⟩

/-- The types of the parameters of an application that `appCheckL` accepts, as
`csames_of_vks` asks: function types of a dispatcher of the same erasure, or types of values
without function values. -/
theorem argCase {L : Link} {R : InputRead} {r : TermSteps}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) {T : Ty}
    (hT : L.argC R T = true ∨ fnArg L.fg T = true ∨
      fnArg (L.cg R) T = true) :
    (∃ h, isArrow T = true ∧
      (paramKind L.τ (L.ds R) L.fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .fn h n) ∧
      erase (L.dTy R h) = erase T) ∨ L.argC R T = true := by
  have viaFg : isArrow T = true → ∀ g, fnTyGraph L.fg T = some g →
      ∃ h, isArrow T = true ∧
        (paramKind L.τ (L.ds R) L.fg (L.cg R) T = .code h ∨
          ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .fn h n) ∧
        erase (L.dTy R h) = erase T := by
    intro har g hg
    obtain ⟨T', hT', he, -⟩ := fnTyGraph_gt hgt hg
    obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
    exact ⟨g, har, .inr ⟨n, by simp only [hn, hg]⟩, by
      simp only [Link.dTy, hT', Option.getD_some]; exact he⟩
  rcases hT with ha | hf | hc
  · exact .inr ha
  · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hf
    exact .inl (viaFg har g hg)
  · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hc
    cases hfg : fnTyGraph L.fg T with
    | some g' => exact .inl (viaFg har g' hfg)
    | none =>
      obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
      obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
      exact .inl ⟨g, har, .inl (by simp only [hn, hfg, hg]), by
        simp only [Link.dTy, hT', Option.getD_some]; exact he⟩

/-- Arguments of `ArgT` are values that the classes speak of. -/
theorem args_vals {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) :
    List.Forall₂ (fun v T => CVal O R.program (erase T) v) xs Ts :=
  h.imp fun _ _ h => ⟨h.1.2, h.2.2⟩

/-- Arguments of `ArgT` are of their erased types, with every oracle. -/
theorem args_self {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) :
    List.Forall₂ (fun v T => SelfT O R.program (erase T) v) xs Ts :=
  (args_vals h).imp fun _ _ h => h.selfT

open Classical in
/-- The function that applications of function values of the parameter types `Ts` and of the
result type `U` call: of the code `j` of a function value and of arguments, the lowering of the
value of the application of the value of the code `j` to the values of the types `Ts` that are
related to the arguments by the kinds of the parameters, where it has one of the type `U`,
and none where it has none: an application without a value has none in Logos either. `W` is what
else these values and the arguments satisfy, such as that the function values among them are of
the types of the functions that apply them (`Link.argsW`). -/
noncomputable def appFun (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (K : CMap)
    (C : Codes) (CT : DCodes) (τ τs : List (Id × Id)) (μ : List (Ty × Id)) (ds : Insts)
    (fg cg : List (Ty × Id)) (H : Ty → Bool) (W : List Value → List Value → Prop) (Ts : List Ty) (U : Ty) (vs : List Value) :
    Result Value :=
  match vs with
  | .IntV j :: xs' =>
    if h : ∃ r, ∃ xs, (∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧
          VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
        List.Forall₂ (ArgT O R H) xs Ts ∧
        List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts ∧
        (∃ w n, TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j ∧
          apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
        W xs xs' then
      .Ok (lowerR R.ctors R.sorts cd K.name τ τs μ ds U h.choose)
    else .Stuck
  | _ => .Stuck

variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

/-- `W` relates values of the input to arguments up to what the graphs of function variables read
of these: closures of the same function and code, and values of the same normal forms. -/
def ArgsRel (Ts : List Ty) (W : List Value → List Value → Prop) : Prop :=
  ∀ xs us us', (List.Forall₂ SameArg us us' ∨ canonAs Ts us = canonAs Ts us') → W xs us → W xs us'

/-- `appFun` answers a code and arguments as it answers the code and the same arguments up to
closures of the same function and code (`SameArg`): it relates the values of the input to the
arguments through their kinds only. -/
theorem appFun_congr {O : Oracle} {R : InputRead} {K : CMap} {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)}
    {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {vs vs' : List Value}
    {W : List Value → List Value → Prop} (hW : ArgsRel Ts W) (hs : List.Forall₂ SameArg vs vs') :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: vs) = appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: vs') := by
  simp only [appFun]
  refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K.name τ τs μ ds U r)) ?_ _
  intro r
  have go : ∀ {us us' : List Value}, List.Forall₂ SameArg us us' → ∀ xs,
      (∃ xs'', canonAs Ts xs'' = canonAs Ts us ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) →
      ∃ xs'', canonAs Ts xs'' = canonAs Ts us' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT :=
    fun hs xs ⟨xs'', h0, h1⟩ =>
      let ⟨ys, hy1, hy2⟩ := canonAs_sameArgs h0 hs
      ⟨ys, hy2, vks_sameArgs h1 hy1⟩
  exact ⟨fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, go hs xs h1, h2, h3, h4, h5, hW _ _ _ (.inl hs) h6⟩,
    fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, go (sameArgs_symm hs) xs h1, h2, h3, h4, h5,
      hW _ _ _ (.inl (sameArgs_symm hs)) h6⟩⟩

/-- `appFun` answers a code and arguments of the same normal forms `canonAs` alike: it relates the
values of the input to the arguments up to the order of sets and maps, and to tables by their
lookups. -/
theorem appFun_congr_canonA {O : Oracle} {R : InputRead} {K : CMap} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {W : List Value → List Value → Prop} (hW : ArgsRel Ts W) {x y : Value} {vs vs' : List Value}
    (hx : canonD x = canonD y) (h : canonAs Ts vs = canonAs Ts vs') :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (x :: vs) =
      appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (y :: vs') := by
  by_cases hx' : ∃ j, x = .IntV j
  · obtain ⟨j, rfl⟩ := hx'
    obtain rfl := eq_int_of_canonD hx
    simp only [appFun]
    refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K.name τ τs μ ds U r)) (fun r => ?_) _
    rw [h]
    exact ⟨fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, h1, h2, h3, h4, h5, hW _ _ _ (.inr h) h6⟩,
      fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, h1, h2, h3, h4, h5, hW _ _ _ (.inr h.symm) h6⟩⟩
  · have hy : ¬ ∃ j, y = .IntV j := fun ⟨j, hj⟩ => hx' ⟨j, eq_int_of_canonD (hj ▸ hx.symm)⟩
    have hs : ∀ {z : Value} {zs : List Value}, (¬ ∃ j, z = .IntV j) →
        appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (z :: zs) = .Stuck := fun {z zs} hz => by
      cases z <;> first | exact absurd ⟨_, rfl⟩ hz | rfl
    rw [hs hx', hs hy]

/-- `appFun` answers arguments of the same normal forms alike: it relates the values of the input
to the arguments up to the order of sets and maps. -/
theorem appFun_congr_canonD {O : Oracle} {R : InputRead} {K : CMap} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {W : List Value → List Value → Prop} (hW : ArgsRel Ts W) :
    ∀ {vs vs' : List Value}, canonDs vs = canonDs vs' →
      appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs = appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs'
  | [], [], _ => rfl
  | x :: vs, y :: vs', h => by
    simp only [canonDs, List.cons.injEq] at h
    exact appFun_congr_canonA hW h.1 (canonAs_of_canonDs Ts h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [canonDs] at h

/-- The closure of the interpretation of the uninterpreted function `f` without type
arguments, if it has one, and otherwise a function value whose applications get stuck. -/
noncomputable def interpOf (R : InputRead) (f : Id) : Value :=
  match lookup_interpretation R.interps f [] with
  | .Ok (.Interpretation _ _ ps _ _ b) => interpClosure (R.unintTy f) ps b
  | _ => stuckV R.ctors R.sorts (erase (R.unintTy f))

/-- The closure of the interpretation of the uninterpreted function `f` at the type arguments
`θ`, if it has one, and a function value without results otherwise. -/
noncomputable def interpAt (R : InputRead) (f : Id) (θ : List Ty) : Value :=
  match lookup_interpretation R.interps f θ with
  | .Ok (.Interpretation _ _ ps _ _ b) =>
    interpClosure (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)) ps b
  | _ => stuckV R.ctors R.sorts (erase (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)))

theorem interpAt_nil (R : InputRead) (f : Id) : interpAt R f [] = interpOf R f := by
  simp only [interpAt, interpOf, List.zip_nil_right, tyAt_nil]

/-- The graph of the free functions that the functions that merge maps call, the merge and a
code, of those that constant maps are lowered to calls of, the constant map, of the constants of
closed lambdas, their closures, and of those that operations on floating-point numbers are
lowered to calls of, the operation. -/
noncomputable def mergeGraph (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (g : Id) :
    Option (List Value → Result Value) :=
  if L.mg.any (·.h == g) then some Inox.MergeFn.mergeG
  else if L.mg.any (·.c == g) then some fun _ => .Ok (.IntV (mergeCode cd L g))
  else match L.cs.find? (·.1 == g) with
    | some (_, K, V) => some (Inox.Lowered.constG K V)
    | none => match L.lm.lookup g with
      | some (ps, b, h) => some fun ws =>
        .Ok (mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
          (capEnv ps b (((L.la.lookup g).getD []).map Prod.fst)
            (decArgs (L.decs O cd R g ((L.la.lookup g).getD [])) ws))))))
      | none => match L.fps.find? (·.1 == g) with
        | some q => some q.2.graph
        | none => match L.lc.lookup g <|> L.lf.lookup g with
          | some (ps, b, h) => some fun ws =>
            .Ok (.IntV (cd (L.dTy R h) (letsFn O R.program ((L.ld.lookup g).getD []) ps b
              (zipB (((L.la.lookup g).getD []).map Prod.fst)
                (decArgs (L.decs O cd R g ((L.la.lookup g).getD [])) ws)))))
          | none => none

/-- The graph of the typing symbols of the query: the typing of the lowered values of their type
at their kind, up to the SMT values of the datatypes of the query (`typingGS`), where the
variables that the type mentions (`Link.tysD`) have their values in the solution of the input that
the link carries (`depEnv`). -/
noncomputable def typingGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (D : List Data)
    (g : Id) : Option (List Value → Result Value) :=
  match L.tys.find? (·.1 == g) with
  | some (_, k, T) =>
    some (typingGB (L.mngC O cd R g) D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] []) k T)
  | none => (L.tysD.find? (·.1 == g)).map fun (_, k, T, δ) =>
    typingGS D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] (depEnv O R L.inBs δ)) k T

/-- A value of an uninterpreted function in the evaluator of the proofs is its value in the
semantics. -/
theorem unintSem_of_eval {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {n : Int} {u : Id} {vs : List Value} {v : Value} (h : unintEval noGraph O Ps n u vs = .Ok v) :
    unintSem O Ps n u vs = .Ok v := by
  rw [unintEval_unfolds] at h
  unfold unintSem
  by_cases hn : n ≤ 0
  · simp [hn] at h
  simp only [hn, ite_false] at h ⊢
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h ⊢
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h <;>
    try cases h
  obtain ⟨_, _, ps, _, _, b⟩ := i
  simp only at h ⊢
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h <;> try cases h
  exact Inox.Truth.feval_sound_guarded hO hTW h

/-- An uninterpreted function has at most one value of its arguments in the semantics. -/
theorem unintSem_det {O : Oracle} (hO : O.Sound) {Ps : Program} {n m : Int} {u : Id}
    {vs : List Value} {v w : Value} (h1 : unintSem O Ps n u vs = .Ok v)
    (h2 : unintSem O Ps m u vs = .Ok w) : v = w := by
  unfold unintSem at h1 h2
  by_cases hn : n ≤ 0
  · simp [hn] at h1
  by_cases hm : m ≤ 0
  · simp [hm] at h2
  simp only [hn, hm, ite_false] at h1 h2
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h1 h2
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h1 h2 <;>
    try cases h1
  obtain ⟨_, _, ps, _, _, b⟩ := i
  simp only at h1 h2
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h1 h2 <;> try cases h1
  have := Inox.Bridge.eval_det hO (by rw [h1]; simp) (by rw [h2]; simp) (n := n - 1) (m := m - 1)
    (e := b) (env := .Env [] bs) (P := .Program fs cs ss is eq fe) (g := true) (O := O)
  rw [h1, h2] at this
  cases this
  rfl

/-- Variables evaluate, in the semantics, to their values in the environment. -/
theorem eval_vars_sem {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {vs : List Binding} :
    ∀ {as : List Id} {ws : List Value}, List.Forall₂ (fun a u => lookup_var vs a = .Ok u) as ws →
      eval_list O P g n (.Env tys vs) (as.map .Variable) = .Ok ws
  | [], [], .nil => by simp [eval_list]
  | _ :: _, _ :: _, .cons h1 h2 => by
    rw [List.map_cons, eval_list, eval]
    simp only [env_vars, h1, eval_vars_sem h2]

/-- A call of a function, in the semantics, evaluates its body where its parameters are the
arguments. -/
theorem call_inv_sem {O : Oracle} {g : Bool} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : call O Q g fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      eval O Q g (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

/-- A call of a function, in the semantics, has the value of its body where its parameters are the
arguments. -/
theorem call_of_sem {O : Oracle} {g : Bool} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel) {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    call O Q g fuel f tps tenv vs =
      eval O Q g (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call, dite_eq_right_of_eq_false (eq_false (by omega : ¬ fuel ≤ 0))]
  simp only [h, hbs]

/-- An application of the closure of an interpretation, in the semantics, is its call. -/
theorem apply_interp {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} {bs : List Binding} (hpos : ¬ fuel ≤ 0)
    (hbs : bind_all ps vs = .Ok bs) :
    apply O P true fuel (interpClosure T ps b) vs = eval O P true (fuel - 1) (.Env [] bs) b := by
  simp only [interpClosure]
  rw [apply]
  simp only [hpos, dite_false, param_ids_interpParams, hbs, append_env_nil]

open Classical in
/-- The value of the uninterpreted function `u`, of the result type `U`, at the arguments `vs`,
in the semantics, where it has one of the type that `U` refines. -/
noncomputable def gfFn (O : Oracle) (R : InputRead) (u : Id) (U : Ty) (vs : List Value) :
    Result Value :=
  if h : ∃ v, (∃ fuel, unintSem O R.program fuel u vs = .Ok v) ∧
      OfTy R.ctors R.sorts (baseTy U) v then .Ok h.choose else .Stuck

/-- The graph of the free functions of the query that the functions of the input of `gf` are
lowered to calls of: the value of the uninterpreted function that the body of the function of
the input calls (`gfFn`). -/
noncomputable def gfGraph (O : Oracle) (R : InputRead) (L : Link) (g : Id) :
    Option (List Value → Result Value) :=
  (L.gf.find? (·.2 == g)).bind fun (f, _) => (gfInfo R f).map fun (u, _, U) => gfFn O R u U

/-- The arguments that the graph of the link applies function values of parameters of the types `Ts`
to: values of the kinds of the parameters, which the arguments are lowered from with the codes
of the link. So a code among them is one of a function value of the type of the function that
applies it. -/
def Link.argsW (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (Ts : List Ty) (xs xs' : List Value) : Prop :=
  Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs) ∧
    ∃ xs'', canonAs Ts xs'' = canonAs Ts xs' ∧
      VKs (L.sig R).cmap C (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R))) xs xs'' (linkCT O cd R L)

theorem argsRel_argsW {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {Ts : List Ty} :
    ArgsRel Ts (L.argsW cd O R C Ts) := by
  rintro xs us us' hs ⟨hH, xs'', h0, h1⟩
  refine ⟨hH, ?_⟩
  rcases hs with hs | hs
  · obtain ⟨ys, hy1, hy2⟩ := canonAs_sameArgs h0 hs
    exact ⟨ys, hy2, vks_sameArgs h1 hy1⟩
  · exact ⟨xs'', h0.trans hs, h1⟩

/-- The answers of `f`, where they are codes of function values that a graph `h` applies, as closures
that apply them. -/
def wrapF (o : Option (Id × Nat)) (f : List Value → Result Value) : List Value → Result Value :=
  match o with
  | none => f
  | some (h, n) => fun vs => match f vs with
    | .Ok (.IntV j) => .Ok (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) j)
    | r => r

theorem wrapF_congr {o : Option (Id × Nat)} {f : List Value → Result Value} {vs vs' : List Value}
    (h : f vs = f vs') : wrapF o f vs = wrapF o f vs' := by
  cases o <;> simp only [wrapF, h]

theorem wrapF_ok {o : Option (Id × Nat)} {f : List Value → Result Value} {vs : List Value}
    {v : Value} (h : wrapF o f vs = .Ok v) : ∃ u, f vs = .Ok u := by
  cases o with
  | none => exact ⟨v, h⟩
  | some p =>
    simp only [wrapF] at h
    split at h
    · next j hj => exact ⟨_, hj⟩
    · exact ⟨v, h⟩

theorem wrapF_stuck {o : Option (Id × Nat)} {f : List Value → Result Value} {vs : List Value}
    (h : f vs = .Stuck) : wrapF o f vs = .Stuck := by
  cases o <;> simp only [wrapF, h]

/-- The closure of the lambda of the parameters `ps`, of the types `Ts`, that calls the function `f` of
the input on them, in the empty environment: its applications are the calls of `f`. -/
def giClo (f : Id) (ps : List Id) (Ts : List Ty) : Value :=
  .ClosureV (ps.zipWith .Param Ts) (.FunctionInvocation f [] (ps.map .Variable)) (.Env [] [])

/-- The graph of a free function `g` of the query that calls of a function `f` of the input, whose
body calls no uninterpreted function (`gfInfo`), are lowered to (`Link.gf`): what the graph of the
applications of function values answers the code of the closure that calls `f` (`giClo`) and the
arguments, the lowering of the value of the call at the values of the input that these stand for. -/
noncomputable def giGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (g : Id) : Option (List Value → Result Value) :=
  (L.gf.find? (·.2 == g)).bind fun (f, _) => if (gfInfo R f).isSome then none else
    (giInfo R f).map fun (ps, Ts, U) => fun vs =>
    appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
      (L.argTyped R) (L.argsW cd O R C Ts) Ts U (.IntV (cd (.FunctionType Ts U) (giClo f ps Ts)) :: vs)

open Classical in
/-- The graph of the free functions of the query that say where the applications of the codes of
function values fail: whether the graph of the function that applies these codes has no answer. -/
noncomputable def nfGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (f : Id) : Option (List Value → Result Value) :=
  (L.nf.find? (·.1 == f)).bind fun p => match L.appTy R p.2 with
    | some (.FunctionType Ts U) => some fun vs => .Ok (.BoolV (decide ¬ ∃ a, wrapF (fnRes L.fg U)
        (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
          (L.argTyped R) (L.argsW cd O R C Ts) Ts U) vs = .Ok a))
    | _ => none

/-- The graph of the functions of no parameters of the query that calls of uninterpreted functions without
parameters are lowered to calls of (`Link.uk`): what the graph of the applications of their type
answers the code of the interpretation, which has a value where the interpretation has one. So one
that has none, which partial functions allow, is answered by none. -/
noncomputable def ukGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (c : Id) : Option (List Value → Result Value) :=
  (L.uk.find? (·.2.2 == c)).bind fun p => match L.appTy R p.2.1 with
    | some (.FunctionType Ts U) => some fun _ => wrapF (fnRes L.fg U)
        (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
          (L.argTyped R) (L.argsW cd O R C Ts) Ts U)
        [.IntV (cd (interpTy R (L.fn p.1) ((L.θs.lookup p.1).getD []))
          (interpAt R (L.fn p.1) ((L.θs.lookup p.1).getD [])))]
    | _ => none

/-- The graph of the functions that applications of function values call, and of the functions
of no parameters that give the codes of the interpretations of uninterpreted functions. -/
noncomputable def appGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (D : List Data) : Graph where
  call g := match L.appTy R g with
  | some (.FunctionType Ts U) => some (wrapF (fnRes L.fg U)
      (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U))
  | _ => match L.υ.find? (·.2 == g) with
    | some (f, _) => some fun _ =>
      .Ok (.IntV (cd (interpTy R (L.fn f) ((L.θs.lookup f).getD []))
        (interpAt R (L.fn f) ((L.θs.lookup f).getD []))))
    | none => (((mergeGraph O cd R L g).or (typingGraph cd O R L C D g)).or (gfGraph O R L g)).or
        ((nfGraph cd O R L C g).or ((ukGraph cd O R L C g).or (giGraph cd O R L C g)))

instance {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} :
    (appGraph cd O R L C D).Unfolds := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} :
    (appGraph cd O R L C D).Reads := ⟨fun _ => rfl⟩

/-- The graph of the applications whose results no graph applies. -/
theorem appGraph_app {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {g : Id}
    {Ts : List Ty} {U : Ty} (hT : L.appTy R g = some (.FunctionType Ts U))
    (hU : fnRes L.fg U = none) :
    appGraph cd O R L C D g =
      some (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R)
        (L.argsW cd O R C Ts) Ts U) := by
  simp only [appGraph, hT, hU, wrapF]

/-- An integer of a predicate of the variables `xs`: a literal or one of them. -/
def pIntIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable z => decide (z ∈ xs)
  | _ => false

mutual
/-- A predicate of the integer variables `xs` that `pevalE` evaluates: comparisons of them and
of literals, their negations and literals. -/
def pBoolIn (xs : List Id) : Expr → Bool
  | .BooleanLiteral _ => true
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    pIntIn xs a && pIntIn xs b
  | .Not a => pBoolIn xs a
  | .And es => pBoolIns xs es
  | _ => false

/-- `pBoolIn` of each conjunct. -/
def pBoolIns (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pBoolIn xs e && pBoolIns xs es
end


mutual
/-- The predicate `e` of `pBoolIn` where its variables are the expressions that `σ` gives them. -/
def substI (σ : List (Id × Expr)) : Expr → Expr
  | .Variable z => (σ.lookup z).getD (.Variable z)
  | .LessThan a b => .LessThan (substI σ a) (substI σ b)
  | .GreaterThan a b => .GreaterThan (substI σ a) (substI σ b)
  | .LessEquals a b => .LessEquals (substI σ a) (substI σ b)
  | .GreaterEquals a b => .GreaterEquals (substI σ a) (substI σ b)
  | .Not a => .Not (substI σ a)
  | .And es => .And (substIs σ es)
  | e => e

/-- `substI` of each conjunct. -/
def substIs (σ : List (Id × Expr)) : List Expr → List Expr
  | [] => []
  | e :: es => substI σ e :: substIs σ es
end

/-- `lamWfB`, where the semantics also admits the closures of the lambdas inside of the expression
(`lamsPure`). -/
def lamWfC (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Bool :=
  lamWfB R Γ e T && lamsPure R.ctors R.sorts (instL (lamGtU R e)) []
    (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e

/-- What `lamWfC` checks. -/
def LamWf (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Prop :=
  lamClosedIn (Γ.map Prod.fst) [] e = true ∧
    ∃ gt, InstsOf R gt gt ∧ tcE R.ctors R.sorts (instL gt) []
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = some (erase T) ∧
      (ByResults.on → sameB R.program (instL gt) (keptFns R) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true) ∧
      lamsPure R.ctors R.sorts (instL gt) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) (.Lambda [] e) = true ∧
      lamsPure R.ctors R.sorts (instL gt) [] (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true

/-- The expression `e` has the same results in environments of values of one class, as `sameB` finds with
instances that Inox accepts with others for the interpretations. -/
def SameWf (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Prop :=
  ∃ gt GT', InstsIn R.program (instL gt) GT' ∧ tcE R.ctors R.sorts (instL gt) []
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = some (erase T) ∧
    sameB R.program (instL gt) (keptFns R) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true ∧
    lamsPure R.ctors R.sorts (instL gt) [] (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true

/-- `lamsPure` of a lambda doesn't depend on the instances, whether the lambda type checks or not: it looks at no other lambda. -/
theorem lamsPure_lambda {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} (h : lamsPure (pCs P) (pSs P) GT σ Γ (.Lambda ps b) = true) :
    lamsPure (pCs P) (pSs P) GT' σ Γ (.Lambda ps b) = true := by
  simpa only [lamsPure, partsOk] using h

/-- The instances of `LamWf` are among some that Inox accepts, with which it holds too. -/
theorem LamWf.ok {R : InputRead} (hX : InstsExt R) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : LamWf R Γ e T) : lamClosedIn (Γ.map Prod.fst) [] e = true ∧
      ∃ gt, instances_ok R.program gt gt = true ∧ tcE R.ctors R.sorts (instL gt) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = some (erase T) ∧
        (ByResults.on → SameWf R Γ e T) ∧
        lamsPure R.ctors R.sorts (instL gt) []
          (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) (.Lambda [] e) = true ∧
        lamsPure R.ctors R.sorts (instL gt) [] (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true := by
  obtain ⟨hc, gt, hgt, hT, hs, hp, hq⟩ := h
  obtain ⟨gt', hgt', hA, hin⟩ := hX _ hgt
  exact ⟨hc, gt', hgt', tcE_mono hA _ _ _ hT, fun on => ⟨gt, _, hgt.inOk hgt' hA hin, hT, hs on, hq⟩,
    lamsPure_lambda (P := R.program) hp, lamsPure_mono (P := R.program) hA hT hq⟩

/-- Where the classes go by results, an expression of `LamWf` has the same results in environments of
values of one class. -/
theorem evalSame_of_lamWf {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (hs : ByResults.on → SameWf R Γ e T) (on : ByResults.on) :
    EvalSame O R.program (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e (erase T) := by
  obtain ⟨gt, GT', hin, hT, hs, hp⟩ := hs on
  exact evalSame_of_check on hO hTW hin (keptFns_ok hO hTW on (hR on)) hT
    (KeepsAdmitted.lamsOk_sub hO hin.gt hp) hs

theorem lamWfC_spec {R : InputRead} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : lamWfC R Γ e T = true) : LamWf R Γ e T := by
  simp only [lamWfC, lamWfB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hs⟩, h⟩, hp⟩, hq⟩ := h
  refine ⟨hc, _, lamGtU_ok R e, ?_, fun on =>
    (sameB_defs _ _).trans (by simpa [on] using hs), hp, hq⟩
  split at h
  · next U hU => rw [hU, (ebeq_iff_r (erase_erase T)).mp h]
  · cases h

theorem laVal_none {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW : List (Id × Value)} {p : Id × Id} (h : L.ψ.lookup p.1 = none)
    (hp : L.pre p.2 = none) (hT : ∀ T, (L.wkeys R).lookup p.2 = some T → T = .IntegerType) :
    laVal cd R r L bs AW p = awVal cd R L AW p.2 := by
  simp only [laVal, h, hp, awVal, Option.isSome_none, Bool.false_eq_true, ite_false]
  cases AW.lookup p.2 with
  | some v => rfl
  | none => cases hw : (L.wkeys R).lookup p.2 with
    | none => rfl
    | some T => cases hT T hw; rfl

/-- A lambda that the link names by a constant (`Link.lm`): it captures only the variables
of `Link.la`, of the types of `Link.laTy`, and has no lets around it, and it is
applied through a function `h` of `fnT` of as many arguments, whose type is its own
(`lamWfC`). -/
def lamCheck (R : InputRead) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    (L.ld.lookup c).isNone &&
    L.fnT.lookup h == some ps.length &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      lamWfC R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

/-- A lambda whose closures' codes the link names by a constant (`Link.lc`): the constant is an
integer of the query that names nothing else, the variables that it captures are those of
`lamFree`, and the lambda is of `lamCheck`, compared through a dispatcher `h` of codes, of `ψ`
and not of `fnT`. Whatever types the variables that it captures have, its closures have one code over
values of the codes of theirs, since it type checks (`letsFn_code`). -/
def lcCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c matches some .IntegerType) &&
    (L.pre c).isNone && ((L.wkeys R).lookup c).isNone && (L.appTy R c).isNone &&
    L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (freeSigs r).all (·.name != c) && (L.lm.lookup c).isNone && L.fps.all (·.1 != c) &&
    as.all (laCheck R r L c) &&
    decide (as.map Prod.fst).Nodup &&
    (L.ld.lookup c).isNone &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      lamWfC R (L.laCtx R c as) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

theorem lcCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lcCheck R r L (c, ps, b, h) = true) :
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some .IntegerType ∧ L.pre c = none ∧
    (L.wkeys R).lookup c = none ∧ L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) ∧
    L.lm.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    L.ld.lookup c = none ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
  simp only [lcCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h00⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hlm⟩, hfp⟩, h8⟩, h9⟩,
    hsc⟩, hfT⟩, hty⟩ := hc
  refine ⟨?_, h0, h00, h1, h2, h3, h4, h5, h6, h7, hlm, hfp, fun p hp => ?_, h9, hsc, hfT, ?_⟩
  · revert hv
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | none => simp
    | some T => cases T <;> simp
  · exact laCheck_spec (h8 p hp)
  · split at hty
    · next Ts U hT =>
      simp only [Bool.and_eq_true] at hty
      obtain ⟨hpe, hib⟩ := hty
      exact ⟨Ts, U, hT, hpe, lamWfC_spec hib⟩
    · cases hty

/-- A lambda that the certificate lifts to a function `c` of the query (`Link.lf`): every
function of the query of that name is of arguments that the graph reads up to the equality of the
semantics (`qArg`) to an integer and neither applies function values nor says where applications fail, `c` names nothing else of the link, the variables that
the lambda captures are of the types of `laTy`, and the lambda is as in `lcCheck`, with the lets
of `ld` around it, which can be moved into it (`letsIn`). -/
def lfCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    let ds := (L.ld.lookup c).getD []
    (freeSigs r).all (fun s => s.name != c || !s.app && !s.fail && (s.ret matches .IntegerType) &&
      s.params.all (fun p => qArgF (dataOf r) (foDatas (dataOf r)) p.2) &&
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r)))) &&
    (L.appTy R c).isNone &&
    L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (L.lm.lookup c).isNone && (L.lc.lookup c).isNone && L.fps.all (·.1 != c) &&
    as.all (fun p => (L.laTy R c p.1).isSome) &&
    decide (as.map Prod.fst).Nodup &&
    letsIn ps ds &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      lamWfC R (L.laCtx R c as) (Inox.Lowered.letsE ds (.Lambda ps b)) (.FunctionType Ts U) &&
      lamWfC R (L.laCtx R c as) (.Lambda ps (Inox.Lowered.letsE ds b)) (.FunctionType Ts U)
    | _ => false

/-- A variable that the lambda `c` of the link captures: one that `capG` doesn't read as a function
value, or a function value of `laTy`. -/
def LaW (R : InputRead) (L : Link) (c : Id) (p : Id × Id) : Prop :=
  L.capG R c p.1 = none ∧ (L.laTy R c p.1).isSome = true ∨ ∃ g Ts U, L.capG R c p.1 = some g ∧
    L.appTy R g = some (.FunctionType Ts U) ∧ L.laTy R c p.1 = some (.FunctionType Ts U)

theorem laW_of_laOk {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {p : Id × Id}
    (h : LaOk R r L c p) : LaW R L c p := by
  rcases h with ⟨hn, hl, -⟩ | ⟨g, Ts, U, -, hg, -, hA, hl, -⟩ | ⟨g, Ts, U, hg, hA, hl, -⟩
  · exact .inl ⟨hn, hl⟩
  · exact .inr ⟨g, Ts, U, hg, hA, hl⟩
  · exact .inr ⟨g, Ts, U, Link.capG_some hg, hA, hl⟩

/-- A variable that `laTy` gives a type is as `LaW` asks. -/
theorem laW_of_laTy {R : InputRead} {L : Link} {c : Id} {p : Id × Id} (h : (L.laTy R c p.1).isSome = true) :
    LaW R L c p := by
  cases hg : L.capG R c p.1 with
  | none => exact .inl ⟨hg, h⟩
  | some g =>
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
    have hT' := hT
    simp only [Link.laTy, hg] at hT'
    split at hT'
    · next Ts U hA => cases hT'; exact .inr ⟨g, Ts, U, hg, hA, hT⟩
    · cases hT'

/-- What the link says of a lambda `c` that it names by a constant, in either reading, with the
lets around it, of its captured variables and of its type: of `lamCheck`, of `lcCheck` and of
`lfCheck`. -/
def LamTOk (R : InputRead) (L : Link) (c : Id) (ps : List Param) (b : Expr) (h : Id) : Prop :=
  (∀ p ∈ (L.la.lookup c).getD [], LaW R L c p) ∧
  (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
  letsIn ps ((L.ld.lookup c).getD []) = true ∧
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
    LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
      (Inox.Lowered.letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) (.FunctionType Ts U) ∧
    LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
      (.Lambda ps (Inox.Lowered.letsE ((L.ld.lookup c).getD []) b)) (.FunctionType Ts U)

theorem lamTOk_of_lm {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hla : ∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p)
    (hnd : (((L.la.lookup c).getD []).map Prod.fst).Nodup)
    (hc : lamCheck R L (c, ps, b, h) = true) : L.ld.lookup c = none ∧ LamTOk R L c ps b h := by
  simp only [lamCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨hld, -⟩, hty⟩ := hc
  split at hty
  · next Ts U hT =>
    simp only [Bool.and_eq_true] at hty
    obtain ⟨-, hib⟩ := hty
    exact ⟨hld, fun p hp => laW_of_laOk (hla p hp), hnd, by rw [hld]; rfl, Ts, U, hT,
      by rw [hld]; exact lamWfC_spec hib, by rw [hld]; exact lamWfC_spec hib⟩
  · cases hty

theorem lamTOk_of_lc {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lcCheck R r L (c, ps, b, h) = true) : LamTOk R L c ps b h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hwit, hnd, hld, -, Ts, U, hT, -, hwf⟩ :=
    lcCheck_spec hc
  exact ⟨fun p hp => laW_of_laOk (hwit p hp), hnd, by rw [hld]; rfl, Ts, U, hT,
    by rw [hld]; exact hwf, by rw [hld]; exact hwf⟩

theorem lfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lfCheck R r L (c, ps, b, h) = true) :
    (∀ s ∈ freeSigs r, s.name = c → s.app = false ∧ s.fail = false ∧ s.ret = .IntegerType ∧
      (∀ p ∈ s.params, qArgF (dataOf r) (foDatas (dataOf r)) p.2 = true) ∧
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true) ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧
    L.lm.lookup c = none ∧ L.lc.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], (L.laTy R c p.1).isSome = true) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    letsIn ps ((L.ld.lookup c).getD []) = true ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
        (Inox.Lowered.letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) (.FunctionType Ts U) ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
        (.Lambda ps (Inox.Lowered.letsE ((L.ld.lookup c).getD []) b)) (.FunctionType Ts U) := by
  simp only [lfCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hlm⟩, hlc⟩, hfp⟩, hψ⟩, hnd⟩,
    hsc⟩, hfT⟩, hty⟩ := hc
  refine ⟨fun s hs' he => ?_, h1, h2, h3, h4, h5, h6, hlm, hlc, hfp, hψ, hnd, hsc, hfT, ?_⟩
  · have := hs s hs'
    simp only [he, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at this
    obtain ⟨⟨⟨⟨ha, hf⟩, hr⟩, hp⟩, hS⟩ := this
    refine ⟨ha, hf, ?_, hp, List.all_eq_true.mpr hS⟩
    revert hr; cases s.ret <;> simp
  · split at hty
    · next Ts U hT =>
      simp only [Bool.and_eq_true] at hty
      obtain ⟨⟨hpe, hib⟩, hib'⟩ := hty
      exact ⟨Ts, U, hT, hpe, lamWfC_spec hib, lamWfC_spec hib'⟩
    · cases hty

theorem lamTOk_of_lf {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lfCheck R r L (c, ps, b, h) = true) : LamTOk R L c ps b h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hψ, hnd, hds, -, Ts, U, hT, -, hwf⟩ :=
    lfCheck_spec hc
  exact ⟨fun p hp => laW_of_laTy (hψ p hp), hnd, hds, Ts, U, hT, hwf⟩

/-- A lambda of `Link.lr`: it is as `lrNamed` says, and it type checks at the type of the dispatcher
of its constant, as the lambda of the constant does, whose results are of a type that `resOkB` takes where
the two are the same only once simplified. The constant has no lets around its lambda. -/
def lrCheck (R : InputRead) (L : Link) : Id × List Param × Expr → Bool
  | (c, ps, b) =>
    let as := (L.la.lookup c).getD []
    let q0 := L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)
    lrNamed R L (c, ps, b) && (L.ld.lookup c).isNone &&
    match q0.bind fun q => L.appTy R q.2.2 with
    | some (.FunctionType Ts U) =>
      (q0.any (fun q => Inox.Alpha.lamAlpha ps b q.1 q.2.1) || resOkB R U) &&
        lamWfC R (L.laCtx R c as) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

theorem lrCheck_spec {R : InputRead} {L : Link} {c h : Id} {ps ps0 : List Param} {b b0 : Expr}
    (hc : lrCheck R L (c, ps, b) = true)
    (hl : (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h)) :
    L.ld.lookup c = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      LamAlike R (L.laCtx R c ((L.la.lookup c).getD [])) Ts U (ps, b) (ps0, b0) ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
  simp only [lrCheck, lrNamed, hl, Option.bind_some, Option.any_some, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨ha, -⟩, hld⟩, hty⟩ := hc
  split at hty
  · next Ts U hT =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hty
    simp only [hT, Bool.or_eq_true] at ha
    refine ⟨hld, Ts, U, hT, ?_, lamWfC_spec hty.2⟩
    rcases hty.1 with h | h
    · exact .inl h
    · exact ha.imp_right fun ha => ⟨ha, h⟩
  · cases hty

/-- The lambdas that the link names by constants (`Link.lm`, `Link.lc`), those that the certificate
lifts to functions of the query (`Link.lf`) and those up to the names of their variables
(`Link.lr`) are lambdas of the input, and the query has no orders of function values. -/
def fnTCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.lm.all (lamCheck R L) && L.lc.all (lcCheck R r L)) &&
    (r.fns.ords.isEmpty && (L.lf.all (lfCheck R r L) && L.lr.all (lrCheck R L)))

section Refs
variable (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)
  (u : List (Id × List Id × Id × Expr)) (f : List Id)

/-! What a link assumes of the results of calls (`Link.ur`, `Link.rf`) and the solution that it
carries (`Link.inBs`) don't matter for the checks of its lambdas. -/

theorem laTy_refs : ({ L with ur := u, rf := f } : Link).laTy R = L.laTy R := by
  have h : ({ L with ur := u, rf := f } : Link).capTy R = L.capTy R := by
    funext T; simp only [Link.capTy, argN_refs]; rfl
  funext c x; unfold Link.laTy; simp only [h, argN_refs]; rfl

theorem laCheck_refs : laCheck R r { L with ur := u, rf := f } = laCheck R r L := by
  funext c p; unfold laCheck; simp only [laTy_refs]; rfl

theorem lamCheck_inBs : lamCheck R (L.withInBs bs) = lamCheck R L := by
  funext p; unfold lamCheck; simp only [Link.laCtx, laTy_inBs]; rfl

theorem lamCheck_refs : lamCheck R { L with ur := u, rf := f } = lamCheck R L := by
  funext p; unfold lamCheck; simp only [Link.laCtx, laTy_refs]; rfl

theorem lcCheck_inBs : lcCheck R r (L.withInBs bs) = lcCheck R r L := by
  funext p; unfold lcCheck; simp only [Link.laCtx, laTy_inBs, laCheck_inBs, wkeys_inBs]; rfl

theorem lcCheck_refs : lcCheck R r { L with ur := u, rf := f } = lcCheck R r L := by
  funext p; unfold lcCheck; simp only [Link.laCtx, laTy_refs, laCheck_refs]; rfl

theorem lfCheck_inBs : lfCheck R r (L.withInBs bs) = lfCheck R r L := by
  funext p; unfold lfCheck; simp only [Link.laCtx, laTy_inBs]; rfl

theorem lfCheck_refs : lfCheck R r { L with ur := u, rf := f } = lfCheck R r L := by
  funext p; unfold lfCheck; simp only [Link.laCtx, laTy_refs]; rfl

theorem lrCheck_inBs : lrCheck R (L.withInBs bs) = lrCheck R L := by
  funext p; unfold lrCheck lrNamed; simp only [Link.laCtx, laTy_inBs]; rfl

theorem lrCheck_refs : lrCheck R { L with ur := u, rf := f } = lrCheck R L := by
  funext p; unfold lrCheck lrNamed; simp only [Link.laCtx, laTy_refs]; rfl

end Refs

end Inox.Joined
