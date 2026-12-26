/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmBack
public import Inox.Compare
import all Inox.Semantics

@[expose] public section


/-!
# The typing hypotheses of the determination of encodings

`Hyps` asks of the typing of the parameters of quantifiers that it is determined alike in the input
and in the encoded program, and of the extensional equalities of values that relate that they are
determined alike. The typing parts follow from what the theorems assume of the programs (`Base`):
the parameters of quantifiers that keep the converse are of types whose typing is determined in both
programs and whose values correspond (`ParamsOk` at `true`, `params_wfP`, `params_fwd_det`,
`params_back`), and those that the body doesn't read are of inhabited types
(`params_inhab_det`). The extensional equalities of values that relate have the same definition with
all answers that agree with determination in both programs (`ext_alike`), so they are determined, and
alike (`ext_det`). `Base.hyps` builds `Hyps` from these, and `Base.hypsB` builds `HypsB`, the
determination of the input's typing of these parameters.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.QEquiv Inox.Classes Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
  (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
  (hT : TysAt O N S.quant Te T0 tys tys')
include hB hSo hC hT

/-- The typing of the parameters of the encoding of a quantifier none of whose parameters is of
`S.oneWay` is determined. -/
theorem params_wfP {b : Bool} (hb : b = true) {ps ps' : List Param} {ks : List Kind}
    {Γ : Id → Option Kind} (h : ParamsOk S N Te b Γ ps ps' ks) :
    ∀ vars vs, O.WFC (.params_have_types P (.Env tys' vars) vs ps') := by
  induction h with
  | nil => exact fun _ vs => by cases vs <;> wfc_leaf
  | cons hk _ ih =>
    intro vars vs
    cases vs with
    | nil => wfc_leaf
    | cons v rest =>
      exact hB.typing.wfc_params_cons (hB.typing.wfc ((param_alike hB hSo hC hT hk).wfP vars v))
        (ih _ rest)
  | oneWay hb' => simp [hb'] at hb

/-- The values of the parameters of a quantifier none of which is of `S.oneWay` relate to values of
the parameters of its encoding. -/
theorem params_fwd_det {b : Bool} (hb : b = true) {ps ps' : List Param} {ks : List Kind}
    {Γ : Id → Option Kind} (h : ParamsOk S N Te b Γ ps ps' ks) :
    ∀ vars vars' vs, O.params_have_types Ps (.Env tys vars) vs ps = true →
      ∃ vs', O.params_have_types P (.Env tys' vars') vs' ps' = true ∧
        Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
  have hO := hB.sound
  have hTP := hB.typing
  induction h with
  | nil =>
    intro vars vars' vs hv
    cases vs with
    | nil =>
      have w : O.WF (.params_have_types P (.Env tys' vars') [] []) := by wf_leaf
      exact ⟨[], by rw [hO.params_have_types _ _ _ _ w], .tupleNil⟩
    | cons v vs =>
      have w : O.WF (.params_have_types Ps (.Env tys vars) (v :: vs) []) := by wf_leaf
      rw [hO.params_have_types _ _ _ _ w] at hv
      cases hv
  | @cons _ x _ _ _ _ _ _ hk _ ih =>
    intro vars vars' vs hv
    obtain ⟨u, us, rfl, g1, g2⟩ := (params_parts hO hTP _ _ _ _ _ vs).1 hv
    obtain ⟨u', g1', r1⟩ := (param_alike hB hSo hC hT hk).fwd vars vars' u g1
    obtain ⟨us', g2', r2⟩ := ih _ (.Binding x u' :: vars') us g2
    exact ⟨u' :: us', (params_parts hO hTP _ _ _ _ _ _).2 ⟨_, _, rfl, g1', g2'⟩, .tupleCons r1 r2⟩
  | oneWay hb' => simp [hb'] at hb

end

/-- Questions whose definitions are the same with all answers that agree with determination, in
two programs, are determined alike. -/
theorem det_of_same {q q' : Question}
    (h : ∀ qa qa', O.Consistent qa → O.Consistent qa' → O.rhsWith qa q = O.rhsWith qa' q') :
    ∃ β, O.Det q β ∧ O.Det q' β := by
  have c := Oracle.consistent_detAnswer (O := O)
  refine ⟨O.rhsWith O.detAnswer q', Oracle.Det.step fun qa hqa => h qa _ hqa c,
    Oracle.Det.step fun qa hqa => (h _ qa c hqa).symm.trans (h _ _ c c)⟩

/-- The extensional equalities of values that relate, of the kinds that the input compares, are
determined alike in both programs. -/
theorem ext_det (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) {k : Kind} (hc : CmpExt S k) {a a' b b' : Value}
    (ha : Rel O P N R E T0 S k a a') (hb : Rel O P N R E T0 S k b b') :
    ∃ β, O.DetC SQ (.ext_equal Ps a b) β ∧ O.DetC SQ (.ext_equal P a' b') β :=
  let ⟨β, d1, d2⟩ := det_of_same (ext_alike hB hSo hF hc ha hb)
  ⟨β, hB.typing.detC_of_det d1, hB.typing.detC_of_det d2⟩

/-- **The hypotheses of the determination of encodings**, from what the theorems assume of the
programs. -/
theorem Base.hyps (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) : Hyps O Ps P N R E T0 S := by
  have hO := hB.sound
  have hTP := hB.typing
  have hC := hF.2.2.2
  have up : ∀ {q : Question}, ¬q.IsExt → O.answer q = true → O.DetC SQ q true :=
    fun hq h => hTP.true_detC _ hq h
  refine ⟨fun {Te tys tys' ps ps' ks _} hT hk vars vars' => ⟨fun vs' => ?_, fun vs hv => ?_,
    fun vs' hv => ?_⟩, fun {Te tys tys' ps} hT hps vars vars' => ⟨fun vs' => ?_, ?_, ?_,
    fun vs hv => ?_, fun vs' hv => ?_⟩, fun hc _ _ _ _ ha hb => ext_det hB hSo hF hc ha hb⟩
  · exact params_wfP hB hSo hC hT rfl hk vars' vs'
  · obtain ⟨vs', h1, h2⟩ := params_fwd_det hB hSo hC hT rfl hk vars vars' vs (hTP.detC _ _ hv)
    exact ⟨vs', up (by simp [Question.IsExt]) h1, h2⟩
  · obtain ⟨vs, h1, h2⟩ := params_back hB hSo hC hT rfl hk vars vars' vs' (hTP.detC _ _ hv)
    exact ⟨vs, up (by simp [Question.IsExt]) h1, h2⟩
  · exact hTP.wfc (params_inhab_wf hO (hB.elemsP hT) ps hps vars' vs')
  · obtain ⟨vs, hvs⟩ := params_inhab_det hO (hB.elemsS hT) ps hps vars
    exact ⟨vs, hTP.detC_of_det hvs⟩
  · obtain ⟨vs', hvs⟩ := params_inhab_det hO (hB.elemsP hT) ps hps vars'
    exact ⟨vs', hTP.detC_of_det hvs⟩
  · exact pht_len hO Ps _ vs ps (hTP.detC _ _ hv)
  · exact pht_len hO P _ vs' ps (hTP.detC _ _ hv)

/-- **The hypotheses of the converse of determination**: the input's typings of the parameters of
quantifiers are determined. -/
theorem Base.hypsB (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) : HypsB O Ps N T0 S :=
  ⟨fun hT hk vars vs => params_wfS hB hSo hF.2.2.2 hT rfl hk vars vs,
    fun hT hps vars vs => hB.typing.wfc (params_inhab_wf hB.sound (hB.elemsS hT) _ hps vars vs)⟩

end Inox.AsmConverse
