/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.AsmPartial
import all Inox.Semantics

@[expose] public section


/-!
# Questions of the input are determined as their encodings

The converse of `Inox/AsmConverse.lean` and `Inox/AsmPartial.lean`: a question of the encoded
program that determination answers `β` has questions of the input, of which it is an encoding, that
determination answers `β` (`detBack`).

The induction goes on determination in the encoded program. At a step, the answers of the encoded
program are those of the step (`stepAnswers`), and those of the input any answers that agree with
its determination. These are the properties of the forward proof (`StepProps`) for `!β`: a truth
of the encoded program that the step doesn't give its default `!β` has truths of the input that
the input's answers give alike, so these give a truth of the input `β`, its default for `!β`, or
the step's answer. So the forward lemmas apply as they are, and give that the input's definition
of a question has `β` where the encoded one has it.

What this needs beyond `Hyps` (`HypsB`): the typings of the parameters of the input's quantifiers
are determined, as `Hyps` says of the encoded program's.
-/

namespace Inox.AsmConverse

open Inox.Semantics Inox.Encoded Inox.QEquiv Inox.Classes Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

variable (O Ps N T0 S) in
/-- What the converse assumes beyond `Hyps`: the input's typings of the parameters of quantifiers
are determined. -/
structure HypsB : Prop where
  params : ∀ {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} {ps ps' : List Param}
    {ks : List Kind} {Γp : Id → Option Kind}, TysAt O N S.quant Te T0 tys tys' → ParamsOk S N Te true Γp ps ps' ks →
    ∀ (vars : List Binding) (vs : List Value),
      ∃ β, O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) β
  unused : ∀ {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} {ps : List Param},
    TysAt O N S.quant Te T0 tys tys' → (∀ p ∈ ps, Inhab S Te (Inox.Typing.paramTy p)) →
    ∀ (vars : List Binding) (vs : List Value),
      ∃ β, O.DetC SQ (.params_have_types Ps (.Env tys vars) vs ps) β

variable (O Ps P N R E T0 S) in
/-- The motive of the induction: a question of the encoded program determined `γ`, whose
equivalent questions are encodings of questions determined `γ`. -/
def MotB (r' : Question) (γ : Bool) : Prop :=
  O.DetC SQ r' γ ∧ ∀ r1', SQ r' r1' → ∀ r1, QRel O Ps P N R E T0 S r1 r1' → O.DetC SQ r1 γ

variable (O Ps P N R E T0 S) in
/-- That determination of the encoded program goes back to the input. -/
def DetBack : Prop :=
  ∀ q' β, O.DetC SQ q' β → ∀ q, QRel O Ps P N R E T0 S q q' → O.DetC SQ q β

theorem qrel_aux' {r r' : Question} (h : QRel O Ps P N R E T0 S r r') : qaux r' = false := by
  cases h <;> rfl

theorem dflt_qrel {r r' : Question} (h : QRel O Ps P N R E T0 S r r') (β fa : Bool) :
    dflt (!β) fa r = !dflt β fa r' := by
  cases h <;> cases fa <;> simp [dflt]

theorem sim_neg_fin {β a : Bool} (h : Sim (!β) a β) : a = β := by
  rcases h with e | e
  · simpa using e
  · exact e.symm

/-- The properties of the forward proof, for `!β`, of the answers of the input that agree with its
determination and of the answers of a step of the encoded program. -/
theorem stepPropsB (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
    (hHB : HypsB O Ps N T0 S)
    {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
    (hM : ∀ r γ, Ec r γ → MotB O Ps P N R E T0 S r γ) (β fa : Bool) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) :
    StepProps O Ps P N R E T0 S qa (stepAnswers O Ec β fa) (!β) fa := by
  have hs := stepAnswers_spec hrhs hE β fa
  refine ⟨⟨hs.1, fun r γ hx hd => ?_⟩, hqa.1, fun {r r'} hq => ?_, fun _ hd => hqa.2 _ _ hd,
    fun {_ _ _ _ _ _ _} hT hk {vars vs} h => ?_, fun {_ _ _ _} hT hps {vars vs} h => ?_⟩
  · by_cases hn : ∃ r0 γ0, SQ r0 r ∧ Ec r0 γ0
    · obtain ⟨r0, γ0, h0, he⟩ := hn
      rw [← hs.1 _ _ h0, hs.2.1 _ _ he]
      exact Oracle.DetC.classFun sq_equivalence hrhs (hM r0 γ0 he).1 h0 hd
    · exact stepAnswers_aux hrhs hE β fa hn hx hd
  · by_cases hn : ∃ r0 γ0, SQ r0 r' ∧ Ec r0 γ0
    · obtain ⟨r0, γ0, h0, he⟩ := hn
      refine .inr ?_
      rw [← hs.1 _ _ h0, hs.2.1 _ _ he]
      exact (hqa.2 _ _ ((hM r0 γ0 he).2 r' h0 r hq)).symm
    · rw [stepAnswers_truth hrhs hE β fa hn (qrel_aux' hq), dflt_qrel hq β fa]
      cases qa r <;> cases dflt β fa r' <;> simp
  · obtain ⟨γ, hγ⟩ := hHB.params hT hk vars vs
    rw [hqa.2 _ _ hγ] at h
    subst h; exact hγ
  · obtain ⟨γ, hγ⟩ := hHB.unused hT hps vars vs
    rw [hqa.2 _ _ hγ] at h
    subst h; exact hγ

section Main
variable {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true) (hR : O.Respects) (hH : Hyps O Ps P N R E T0 S)
  (hHB : HypsB O Ps N T0 S)
include hB hSo hF hasms hR hH hHB

/-- **Determination goes back from the encoded program**, with total functions. -/
theorem detC_back (hFt : ftOf Ps = .TotalFunctions) (hFt' : ftOf P = .TotalFunctions) :
    DetBack O Ps P N R E T0 S := by
  intro q' β h
  have hrhs := hB.typing.rhs_sq
  have key := Oracle.DetC.induct (S := SQ) (MotB O Ps P N R E T0 S) ?_ h
  · exact fun q hq => key.2 q' (Or.inl rfl) q hq
  rintro q' β ⟨Ec, hEc, hcf, hst⟩
  refine ⟨Oracle.DetC.closed ⟨Ec, fun r γ e => (hEc r γ e).1, hcf, hst⟩, fun q1' hq1' q1 hqr => ?_⟩
  apply Oracle.DetC.closed
  refine ⟨O.DetC SQ, fun _ _ h => h,
    fun r r' γ γ' hs d d' => Oracle.DetC.classFun sq_equivalence hrhs d hs d', fun qa hres hag => ?_⟩
  have hqa : O.ConsistentC qa := ⟨hres, hag⟩
  have hsp := stepAnswers_spec hrhs hcf β (faOf q1)
  have h2 := hst _ hsp.1 hsp.2.1
  rw [hrhs q' q1' _ hq1' hsp.1] at h2
  have hs := qrel_sim hB hSo hF hasms hFt hFt' hR hH hqr
    (stepPropsB hrhs hHB hcf hEc β (faOf q1) hqa)
  rw [h2] at hs
  exact sim_neg_fin hs

end Main

/-! ## Partial functions -/

variable (O Ps P N R E T0 S) in
open Classical in
/-- The defaults of a step of the encoded program that shows that a quantifier with partial
functions holds, given the answers `qa` of the input: an assumption holds where its failing is
answered `true` and an assumption of the input holds of which it is an encoding, and nothing else
fails. -/
noncomputable def dTB (Ec : Question → Bool → Prop) (qa : Question → Bool) (r' : Question) : Bool :=
  if qtag r' = 13 then
    decide (InE Ec (partner r') true ∧
      ∃ r1' r1, SQ r' r1' ∧ QRel O Ps P N R E T0 S r1 r1' ∧ qa r1 = true)
  else if qtag r' = 14 then false
  else dflt true true r'

theorem dTB_sq (Ec : Question → Bool → Prop) (qa : Question → Bool) {r r' : Question}
    (h : SQ r r') : dTB O Ps P N R E T0 S Ec qa r = dTB O Ps P N R E T0 S Ec qa r' := by
  unfold dTB
  rw [sq_tag h]
  split
  · refine decide_eq_decide.2 (and_congr (inE_sq (partner_sq h)) ?_)
    exact ⟨fun ⟨r1, r1', h1, h2, h3⟩ => ⟨r1, r1', sq_equivalence.trans (sq_equivalence.symm h) h1, h2, h3⟩,
      fun ⟨r1, r1', h1, h2, h3⟩ => ⟨r1, r1', sq_equivalence.trans h h1, h2, h3⟩⟩
  · split
    · rfl
    · exact dflt_sq true true h

theorem dTB_eq (Ec : Question → Bool → Prop) (qa : Question → Bool) {q : Question}
    (h : qtag q ≠ 13) (h' : qtag q ≠ 14) :
    dTB O Ps P N R E T0 S Ec qa q = dflt true true q := by
  simp [dTB, h, h']

/-- The answers of the input to the questions of which a question of the encoded program that a
step's relation answers is an encoding. -/
theorem motB_inE {Ec : Question → Bool → Prop}
    (hM : ∀ r γ, Ec r γ → MotB O Ps P N R E T0 S r γ) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {r r' : Question} {γ : Bool} (h : InE Ec r' γ)
    (hq : QRel O Ps P N R E T0 S r r') : qa r = γ := by
  obtain ⟨r0, h0, e⟩ := h
  exact hqa.2 _ _ ((hM r0 γ e).2 r' h0 r hq)

section PairsB
variable (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
  {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
  (hM : ∀ r γ, Ec r γ → MotB O Ps P N R E T0 S r γ) {qa : Question → Bool}
  (hqa : O.ConsistentC qa)
include hrhs hE hM hqa

open Classical in
/-- Where the input stops, a step of the encoded program to falsify a quantifier stops. -/
theorem pairsB_dB :
    AsmPairs O P N R E T0 S Stops
      (Inox.FMono.asmW qa Ps) (Inox.FMono.asmW (stepAnswersD O Ec (dB Ec)) P) := by
  intro Te Γ p p' kp u hp hkp env env' hEv
  have qh := asm_qrel (Ps := Ps) hp hkp hEv
  have qf := asm_qrel_fails (Ps := Ps) hp hkp hEv
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  rw [asmW_as, asmW_as]
  refine stops_dB (Ih := InE Ec (.assumption_holds P (capture env' _) _))
    (If := InE Ec (.assumption_fails P (capture env' _) _))
    (fun γ h => ⟨motB_inE hM hqa h qh, stepD_class hrhs hE hd h⟩)
    (fun γ h => ⟨motB_inE hM hqa h qf, stepD_class hrhs hE hd h⟩)
    (fun hn hx => ?_) (fun hn hf => ?_) (fun hn => ?_)
  · rw [stepD_noclass hrhs hE hd hn rfl] at hx
    simp only [dB, qtag, partner, ite_true] at hx
    exact of_decide_eq_true hx
  · rw [stepD_noclass hrhs hE hd hn rfl]
    simp only [dB, qtag, partner, ite_true]
    exact decide_eq_true hf
  · rw [stepD_noclass hrhs hE hd hn rfl]
    rfl

open Classical in
/-- Where a step of the encoded program to falsify a quantifier says that an assumption holds, the
input says so where it doesn't say that it fails. -/
theorem holdsB_dB {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind}
    {u : Bool} (hp : Encodes N S Te true Γ p p' kp u) (hkp : TruthKind kp p u true)
    (env env' : Env) (hEv : EnvAlike O P N R E T0 S Te Γ env env')
    (hx : stepAnswersD O Ec (dB Ec) (.assumption_holds P (capture env' p') p') = true) :
    qaHolds qa (.assumption_holds Ps (capture env p) p) = true := by
  have qh := asm_qrel (Ps := Ps) hp hkp hEv
  have qf := asm_qrel_fails (Ps := Ps) hp hkp hEv
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  simp only [qaHolds, qtag, partner, ite_true]
  by_cases hi : ∃ γ, InE Ec (.assumption_holds P (capture env' p') p') γ
  · obtain ⟨γ, hγ⟩ := hi
    rw [stepD_class hrhs hE hd hγ] at hx
    subst hx
    rw [motB_inE hM hqa hγ qh]; rfl
  · rw [stepD_noclass hrhs hE hd hi rfl] at hx
    have hf : InE Ec (.assumption_fails P (capture env' p') p') false := by
      simp only [dB, qtag, partner, ite_true] at hx
      exact of_decide_eq_true hx
    rw [motB_inE hM hqa hf qf]; simp

open Classical in
/-- Where a step of the encoded program that a quantifier holds stops, the input stops. -/
theorem pairsB_dT :
    AsmPairs O P N R E T0 S (fun a b => Stops b a)
      (Inox.FMono.asmW qa Ps)
      (Inox.FMono.asmW (stepAnswersD O Ec (dTB O Ps P N R E T0 S Ec qa)) P) := by
  intro Te Γ p p' kp u hp hkp env env' hEv
  have qh := asm_qrel (Ps := Ps) hp hkp hEv
  have qf := asm_qrel_fails (Ps := Ps) hp hkp hEv
  have hd := fun r r' (h : SQ r r') => dTB_sq (O := O) (Ps := Ps) (P := P) (N := N) (R := R)
    (E := E) (T0 := T0) (S := S) Ec qa h
  rw [asmW_as, asmW_as]
  refine stops_dT (Ih := InE Ec (.assumption_holds P (capture env' _) _))
    (If := InE Ec (.assumption_fails P (capture env' _) _))
    (fun γ h => ⟨motB_inE hM hqa h qh, stepD_class hrhs hE hd h⟩)
    (fun γ h => ⟨motB_inE hM hqa h qf, stepD_class hrhs hE hd h⟩)
    (fun hn hx => ?_) (fun hn hf ha => ?_) (fun hn => ?_)
  · rw [stepD_noclass hrhs hE hd hn rfl] at hx
    simp only [dTB, qtag, partner, ite_true] at hx
    exact (of_decide_eq_true hx).1
  · rw [stepD_noclass hrhs hE hd hn rfl]
    simp only [dTB, qtag, partner, ite_true]
    exact decide_eq_true ⟨hf, _, _, .inl rfl, qh, ha⟩
  · rw [stepD_noclass hrhs hE hd hn rfl]
    rfl

end PairsB

section InstB
variable (hrhs : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q')
  (hHB : HypsB O Ps N T0 S)
  {Ec : Question → Bool → Prop} (hE : ClassFun SQ Ec)
  (hM : ∀ r γ, Ec r γ → MotB O Ps P N R E T0 S r γ) {qa : Question → Bool}
  (hqa : O.ConsistentC qa)
  {inv bi eq b1 b2 : Id} (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
  (hF : Funs O Ps P N T0 S) (hasms : S.asms = true)
include hrhs hHB hE hM hqa hB hSo hF hasms

/-- An encoded instance of a quantifier, with the answers of a step of the encoded program to
falsify it, where the instance of the input has a value that holds where it has one and ends. -/
theorem instB_false (hFw : EndsFwd O Ps P N R E T0 S)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) (hk : k = .bool ∨ k = .prop)
    {tys tys' : List TypeBinding} {vars vars' cv cv' : List Binding}
    (hEv : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    (g1 : Inox.Local.Agree e cv vars) (g2 : Inox.Local.Agree e' cv' vars')
    (hv : ∀ n r, eval_with O qa Ps true n (.Env tys cv) e = .Ok r →
      value_holds_with O qa Ps r = true)
    (ht : ∃ n, eval_with O qa Ps true n (.Env tys cv) e ≠ .OutOfFuel) :
    (∀ n r', eval_with O (stepAnswersD O Ec (dB Ec)) P true n (.Env tys' cv') e' = .Ok r' →
      value_holds_with O (stepAnswersD O Ec (dB Ec)) P r' = true) ∧
    ∃ n, eval_with O (stepAnswersD O Ec (dB Ec)) P true n (.Env tys' cv') e' ≠ .OutOfFuel := by
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  have hP1 := stepPropsB hrhs hHB hE hM false true hqa
  have hc : ∀ q, qtag q ≠ 13 → stepAnswersD O Ec (dB Ec) q = stepAnswers O Ec false true q :=
    fun q hq => stepD_congr hrhs hE hd (fun _ _ => dflt_sq false true) (dB_eq Ec hq)
  obtain ⟨n0, hn0⟩ := ht
  rw [Inox.Local.eval_with_local g1, ← Inox.FMono.feval_with] at hn0
  refine ⟨fun n r' hr' => ?_, ?_⟩
  · rw [Inox.Local.eval_with_local g2] at hr'
    obtain ⟨r, m, er, hRr⟩ := eval_back hB hSo hF hasms
      (fun hp hkp env env' hEv h => holdsB_dB hrhs hE hM hqa hp hkp env env' hEv h) he hEv hr'
    rw [← Inox.FMono.feval_with] at er
    have e0 := ends_ok hB.sound (asmW_le_holds qa Ps) hn0 (m := m) (fun n' hn' => by
      rcases Inox.FMono.feval_mono_allA (G := noGraph) hB.sound (Asm.Le.refl _) hn' e _ with h | h
      · rw [er] at h; cases h
      · rw [h, er])
    rw [Inox.FMono.feval_with, ← Inox.Local.eval_with_local g1] at e0
    have h' := hv n0 r e0
    have := Sim.down (val_sim hasms hP1 hRr hk true) (by simpa [valT] using h')
    simpa [valT, holds_congr hc] using this
  · obtain ⟨m, hm⟩ := hFw _ _ (pairsB_dB hrhs hE hM hqa) he _ _ hEv n0 hn0
    refine ⟨m, ?_⟩
    rw [Inox.FMono.feval_with, ← Inox.Local.eval_with_local g2] at hm
    exact hm

/-- An instance of a quantifier of the input whose encodings hold with the answers of a step of the
encoded program and end with those for its end. -/
theorem instB_true (hBk : EndsBack O Ps P N R E T0 S)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool}
    (he : Encodes N S Te true Γ e e' k u) (hk : k = .bool ∨ k = .prop)
    {tys tys' : List TypeBinding} {vars vars' cv cv' : List Binding}
    (hEv : EnvAlike O P N R E T0 S Te Γ (.Env tys vars) (.Env tys' vars'))
    (g1 : Inox.Local.Agree e cv vars) (g2 : Inox.Local.Agree e' cv' vars')
    (hv' : ∀ n r', eval_with O (stepAnswers O Ec true true) P true n (.Env tys' cv') e' = .Ok r' →
      value_holds_with O (stepAnswers O Ec true true) P r' = true)
    (ht' : ∃ n, eval_with O (stepAnswersD O Ec (dTB O Ps P N R E T0 S Ec qa)) P true n
      (.Env tys' cv') e' ≠ .OutOfFuel) :
    (∀ n r, eval_with O qa Ps true n (.Env tys cv) e = .Ok r →
      value_holds_with O qa Ps r = true) ∧
    ∃ n, eval_with O qa Ps true n (.Env tys cv) e ≠ .OutOfFuel := by
  have hP0 := stepPropsB hrhs hHB hE hM true true hqa
  refine ⟨fun n r hr => ?_, ?_⟩
  · obtain ⟨r', m, hRr, ev⟩ := eval1_down hB hSo hF hasms hP0 rfl he hEv g1 g2 hr
    have := hv' m r' (ev m (Int.le_refl m))
    simpa [valT] using Sim.up (val_sim hasms hP0 hRr hk true) (by simpa [valT] using this)
  · obtain ⟨n, hn⟩ := ht'
    rw [Inox.Local.eval_with_local g2, ← Inox.FMono.feval_with] at hn
    obtain ⟨m, hm⟩ := hBk _ _ (pairsB_dT hrhs hE hM hqa) he _ _ hEv n hn
    refine ⟨m, ?_⟩
    rw [Inox.FMono.feval_with, ← Inox.Local.eval_with_local g1] at hm
    exact hm

/-- A quantifier of the input whose encodings a step of the encoded program falsifies is
falsified. -/
theorem forallB_false (hFt : ftOf Ps = .PartialFunctions) (hFt' : ftOf P = .PartialFunctions)
    (hH : Hyps O Ps P N R E T0 S) (hFw : EndsFwd O Ps P N R E T0 S)
    {t t' : Expr} (hf : isForall t = true) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true)
    (hX : O.rhsWith (stepAnswersD O Ec (dB Ec)) (.prop_holds P (.Env tys' vq') t') = false) :
    O.rhsWith qa (.prop_holds Ps (.Env tys vq) t) = false := by
  have hd := fun r r' (h : SQ r r') => dB_sq Ec h
  have hP1 := stepPropsB hrhs hHB hE hM false true hqa
  have hc : ∀ q, qtag q ≠ 13 → stepAnswersD O Ec (dB Ec) q = stepAnswers O Ec false true q :=
    fun q hq => stepD_congr hrhs hE hd (fun _ _ => dflt_sq false true) (dB_eq Ec hq)
  apply Bool.eq_false_iff.2
  intro h
  suffices hs : O.rhsWith (stepAnswersD O Ec (dB Ec)) (.prop_holds P (.Env tys' vq') t') = true by
    rw [hX] at hs; cases hs
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hEv, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  cases he
  case forall_ hkb hcb hk hb hub hb2 =>
    obtain rfl := hcb (.inl rfl)
    obtain rfl := hb2 (.inr rfl)
    rename_i ps ps' body body' ks kb
    have P3 := hH.params (tys := tys) (tys' := tys') hEv.1 hk
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps' (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt] at h
    rw [rhs_forall_holds_p hFt']
    intro vs' hvs'
    rw [hc _ (by simp [qtag])] at hvs'
    obtain ⟨vs, hd0, hRv⟩ := P3.2.2 vs' (detC_of_cons hP1 rfl (P3.1 vs') hvs')
    obtain ⟨bs, hbs, hv, ht⟩ := h vs (hqa.2 _ _ hd0)
    obtain ⟨bs', hbs', -, -⟩ := rel_bind_app vars vars' hRv hbs
    rw [← (paramsOk_ids hk).1] at hbs'
    have hE' := used_alike hk hEv hRv hbs hbs'
    exact ⟨bs', hbs', instB_false hrhs hHB hE hM hqa hB hSo hF hasms hFw hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv ht⟩
  case forallUnused hps hkb hcb hb hub =>
    obtain rfl := hcb (.inl rfl)
    rename_i ps body body' kb
    have U := hH.unused (tys := tys) (tys' := tys') hEv.1 hps
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt] at h
    rw [rhs_forall_holds_p hFt']
    intro vs' hvs'
    rw [hc _ (by simp [qtag])] at hvs'
    have hd' := detC_of_cons hP1 rfl (U.1 vs') hvs'
    obtain ⟨vs, hd0⟩ := U.2.1
    obtain ⟨bs, hbs, hv, ht⟩ := h vs (hqa.2 _ _ hd0)
    obtain ⟨bs', hbs'⟩ := bind_len (param_ids ps) vs' (by rw [param_ids_len, U.2.2.2.2 vs' hd'])
    have hE' := unused_alike hEv hbs hbs'
    exact ⟨bs', hbs', instB_false hrhs hHB hE hM hqa hB hSo hF hasms hFw hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv ht⟩
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals simp [isForall] at hf

/-- A quantifier of the input whose encodings a step of the encoded program shows to hold, with
the answers for the end of their instances, holds. -/
theorem forallB_true (hFt : ftOf Ps = .PartialFunctions) (hFt' : ftOf P = .PartialFunctions)
    (hH : Hyps O Ps P N R E T0 S) (hBk : EndsBack O Ps P N R E T0 S)
    {t t' : Expr} (hf : isForall t = true) {tys tys' : List TypeBinding} {vq vq' : List Binding}
    (hx : ExprAt O P N R E T0 S t t' tys tys' vq vq' true)
    (hX : O.rhsWith (stepAnswers O Ec true true) (.prop_holds P (.Env tys' vq') t') = true)
    (hT : O.rhsWith (stepAnswersD O Ec (dTB O Ps P N R E T0 S Ec qa))
      (.prop_holds P (.Env tys' vq') t') = true) :
    O.rhsWith qa (.prop_holds Ps (.Env tys vq) t) = true := by
  have hd := fun r r' (h : SQ r r') => dTB_sq (O := O) (Ps := Ps) (P := P) (N := N) (R := R)
    (E := E) (T0 := T0) (S := S) Ec qa h
  have hP0 := stepPropsB hrhs hHB hE hM true true hqa
  have hc : ∀ q, qtag q ≠ 13 → qtag q ≠ 14 →
      stepAnswersD O Ec (dTB O Ps P N R E T0 S Ec qa) q = stepAnswers O Ec true true q :=
    fun q hq hq' => stepD_congr hrhs hE hd (fun _ _ => dflt_sq true true) (dTB_eq Ec qa hq hq')
  obtain ⟨Te, Γ, k, u, vars, vars', he, hk, hEv, h1, h2⟩ := hx
  simp only [ite_true] at hk
  subst hk
  cases he
  case forall_ hkb hcb hk hb hub hb2 =>
    obtain rfl := hcb (.inl rfl)
    obtain rfl := hb2 (.inr rfl)
    rename_i ps ps' body body' ks kb
    have P3 := hH.params (tys := tys) (tys' := tys') hEv.1 hk
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps' (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt'] at hX hT
    rw [rhs_forall_holds_p hFt]
    intro vs hvs
    obtain ⟨vs', hd', hRv⟩ := P3.2.1 vs (hP0.paramsT hEv.1 hk hvs)
    have hq := hP0.cons.2 _ _ rfl hd'
    obtain ⟨bs', hbs', hv', -⟩ := hX vs' hq
    obtain ⟨bs2, hbs2, -, ht'⟩ := hT vs' (by rw [hc _ (by simp [qtag]) (by simp [qtag])]; exact hq)
    rw [hbs'] at hbs2
    cases hbs2
    obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by
      rw [← (paramsOk_ids hk).1, bind_all_len hbs', rel_tuple_len hRv])
    have hE' := used_alike hk hEv hRv hbs hbs'
    exact ⟨bs, hbs, instB_true hrhs hHB hE hM hqa hB hSo hF hasms hBk hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv' ht'⟩
  case forallUnused hps hkb hcb hb hub =>
    obtain rfl := hcb (.inl rfl)
    rename_i ps body body' kb
    have U := hH.unused (tys := tys) (tys' := tys') hEv.1 hps
      (cvars tys vq (.Forall ps (.BooleanLiteral true)))
      (cvars tys' vq' (.Forall ps (.BooleanLiteral true)))
    rw [rhs_forall_holds_p hFt'] at hX hT
    rw [rhs_forall_holds_p hFt]
    intro vs hvs
    have hd0 := hP0.paramsU hEv.1 hps hvs
    obtain ⟨vs', hd'⟩ := U.2.2.1
    have hq := hP0.cons.2 _ _ rfl hd'
    obtain ⟨bs', hbs', hv', -⟩ := hX vs' hq
    obtain ⟨bs2, hbs2, -, ht'⟩ := hT vs' (by rw [hc _ (by simp [qtag]) (by simp [qtag])]; exact hq)
    rw [hbs'] at hbs2
    cases hbs2
    obtain ⟨bs, hbs⟩ := bind_len (param_ids ps) vs (by rw [param_ids_len, U.2.2.2.1 vs hd0])
    have hE' := unused_alike hEv hbs hbs'
    exact ⟨bs, hbs, instB_true hrhs hHB hE hM hqa hB hSo hF hasms hBk hb
      (kind_truth' hb (hkb.strict (.inr rfl))) hE' (agree_inst (tys := tys) hbs h1)
      (agree_inst (tys := tys') hbs' h2) hv' ht'⟩
  all_goals (try cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)
  all_goals simp [isForall] at hf

end InstB

section MainB
variable {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (hasms : S.asms = true) (hR : O.Respects) (hH : Hyps O Ps P N R E T0 S)
  (hHB : HypsB O Ps N T0 S)
include hB hSo hF hasms hR hH hHB

/-- **Determination goes back from the encoded program, with partial functions**, where the
encoding keeps the end of evaluations. -/
theorem detC_back_p (hFt : ftOf Ps = .PartialFunctions) (hFt' : ftOf P = .PartialFunctions)
    (hFw : EndsFwd O Ps P N R E T0 S) (hBk : EndsBack O Ps P N R E T0 S) :
    DetBack O Ps P N R E T0 S := by
  intro q' β h
  have hrhs := hB.typing.rhs_sq
  have key := Oracle.DetC.induct (S := SQ) (MotB O Ps P N R E T0 S) ?_ h
  · exact fun q hq => key.2 q' (Or.inl rfl) q hq
  rintro q' β ⟨Ec, hEc, hcf, hst⟩
  refine ⟨Oracle.DetC.closed ⟨Ec, fun r γ e => (hEc r γ e).1, hcf, hst⟩, fun q1' hq1' q1 hqr => ?_⟩
  apply Oracle.DetC.closed
  refine ⟨O.DetC SQ, fun _ _ h => h,
    fun r r' γ γ' hs d d' => Oracle.DetC.classFun sq_equivalence hrhs d hs d', fun qa hres hag => ?_⟩
  have hqa : O.ConsistentC qa := ⟨hres, hag⟩
  have hall : ∀ d, (∀ r r', SQ r r' → d r = d r') → O.rhsWith (stepAnswersD O Ec d) q1' = β := by
    intro d hd
    have hsp := stepAnswersD_spec hrhs hcf hd
    have := hst _ hsp.1 hsp.2.1
    rwa [hrhs q' q1' _ hq1' hsp.1] at this
  have hP := stepPropsB hrhs hHB hcf hEc β (faOf q1) hqa
  have h2 := hall (dflt β (faOf q1)) (fun _ _ => dflt_sq β (faOf q1))
  have h2' : O.rhsWith (stepAnswers O Ec β (faOf q1)) q1' = β := h2
  have fin : ∀ {a}, Sim (!β) a (O.rhsWith (stepAnswers O Ec β (faOf q1)) q1') → a = β := by
    intro a hs; rw [h2'] at hs; exact sim_neg_fin hs
  cases hqr with
  | holds hx => exact fin (truth_sim hB hSo hF hasms hP rfl hx true)
  | fails hx => exact fin (truth_sim hB hSo hF hasms hP rfl hx false)
  | asm_holds hx => exact fin (asm_sim hB hSo hF hasms hR hP rfl hx true)
  | asm_fails hx => exact fin (asm_sim hB hSo hF hasms hR hP rfl hx false)
  | @prop_holds t t' tys tys' vq vq' hx =>
    cases hf : isForall t
    · simp only [faOf, hf] at hP fin
      exact fin (prop_sim hB hSo hF hasms hH hP hf hx true)
    · cases β
      · exact forallB_false hrhs hHB hcf hEc hqa hB hSo hF hasms hFt hFt' hH hFw hf hx
          (hall (dB Ec) (fun _ _ => dB_sq Ec))
      · exact forallB_true hrhs hHB hcf hEc hqa hB hSo hF hasms hFt hFt' hH hBk hf hx
          (hall (dflt true true) (fun _ _ => dflt_sq true true))
          (hall _ (fun _ _ => dTB_sq Ec qa))
  | @prop_fails t t' tys tys' vq vq' hx =>
    cases hf : isForall t
    · exact fin (prop_sim hB hSo hF hasms hH hP hf hx false)
    · exact fin (forall_fails_sim hH hP hf hx)

/-- **Determination goes back from the encoded program**, for programs with the same function
types, where the encoding keeps the end of evaluations if they are partial. -/
theorem detBack (hFt : ftOf P = ftOf Ps)
    (hEnds : ftOf Ps = .PartialFunctions →
      EndsFwd O Ps P N R E T0 S ∧ EndsBack O Ps P N R E T0 S) :
    DetBack O Ps P N R E T0 S := by
  cases h : ftOf Ps
  · rw [h] at hFt
    obtain ⟨hFw, hBk⟩ := hEnds h
    exact detC_back_p hB hSo hF hasms hR hH hHB h hFt hFw hBk
  · rw [h] at hFt
    exact detC_back hB hSo hF hasms hR hH hHB h hFt

end MainB

end Inox.AsmConverse
