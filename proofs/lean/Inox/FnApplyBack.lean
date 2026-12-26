/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnTypedBack
public import Inox.FnApply
public import Inox.AsmConverse
import all Inox.Semantics

@[expose] public section


/-!
# Encoded functions have the values of functions of the input, in both directions

The hypotheses of `Inox/FnTypedBack.lean` for functions that relate. Where the bodies of functions
have assumptions of propositions, it takes that both programs determine them alike: that a question of
the input is determined if and only if the encoded one is (`DetEnc` and `DetBack`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.AsmConverse

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

variable (O Ps P N R E T0 S) in
/-- Where a question of the encoded program is determined, those of the input that it encodes are
determined alike: the converse of `DetEnc`. -/
def DetBack : Prop := ∀ q' β, O.DetC QEquiv.SQ q' β →
  ∀ q, QRel O Ps P N R E T0 S q q' → O.DetC QEquiv.SQ q β

variable (O Ps P N R E T0 S) in
/-- The answers `qa` of the input and `qa'` of the encoded program say of the same assumptions that
they hold. -/
def AsmsAlike (qa qa' : Question → Bool) : Prop :=
  ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {kp : Kind} {u : Bool},
    Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
    ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
      qa (.assumption_holds Ps (capture env p) p) = qa' (.assumption_holds P (capture env' p') p')

/-- The most hopeful answers of programs that determine assumptions alike agree. -/
theorem hopeful_alike (h1 : DetEnc O Ps P N R E T0 S) (h2 : DetBack O Ps P N R E T0 S) :
    AsmsAlike O Ps P N R E T0 S O.hopeful O.hopeful := fun hp hkp _ _ hE => by
  have q := asm_qrel (Ps := Ps) hp hkp hE
  unfold Oracle.hopeful
  exact decide_eq_decide.2 (not_congr ⟨fun h => h1 _ _ h _ q, fun h => h2 _ _ h _ q⟩)

/-- So do the most doubtful ones. -/
theorem doubtful_alike (h1 : DetEnc O Ps P N R E T0 S) (h2 : DetBack O Ps P N R E T0 S) :
    AsmsAlike O Ps P N R E T0 S O.doubtful O.doubtful := fun hp hkp _ _ hE => by
  have q := asm_qrel (Ps := Ps) hp hkp hE
  unfold Oracle.doubtful
  exact decide_eq_decide.2 ⟨fun h => h1 _ _ h _ q, fun h => h2 _ _ h _ q⟩

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (ht : S.totalFns = true) {ks : List Kind} {k : Kind} {f f' : Value} {vs vs' : List Value}
  (hf : Rel O P N R E T0 S (.fn ks k) f f')
  (hR : Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) {qa qa' : Question → Bool}
include hB hSo hF ht hf hR

/-- The value of a function relates to that of a function that it relates to, for answers `qa'`
that say of the assumptions that `qa` says hold that they do. -/
theorem apply_fwd_asm (hsim : S.asms = true → ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
      {p p' : Expr} {kp : Kind} {u : Bool}, Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        qa (.assumption_holds Ps (capture env p) p) = true →
        qa' (.assumption_holds P (capture env' p') p') = true)
    {n : Int} {v : Value} (h : apply_with O qa Ps true n f vs = .Ok v) :
    ∃ v' m, Rel O P N R E T0 S k v v' ∧ apply_with O qa' P true m f' vs' = .Ok v' := by
  have h := apply_more (qa := qa) (qa' := holdsOnly qa) (fun _ _ h => h) h
  rw [← fapply_with] at h
  obtain ⟨v', m, hr, e⟩ := rel_apply (A := Inox.FMono.asmW (holdsOnly qa) Ps)
    (A2 := Inox.FMono.asmW qa' P) hB hSo hF
    ⟨fun _ _ _ _ _ _ _ hr => by simp [Inox.FMono.asmW] at hr, fun ha _ _ _ _ _ _ _ hp hcl hkp env env' hT hΓ r hr => by
      have ha : S.asms = true := by simpa using ha
      obtain ⟨rfl, hh⟩ := asmW_holdsOnly hr
      obtain rfl := hcl ha
      have := hsim ha hp hkp env env' ⟨hT, hΓ⟩ hh
      simp [Inox.FMono.asmW, this], nofun, nofun⟩ ht hf hR h
  exact ⟨v', m, hr, by rw [← fapply_with]; exact e m (Int.le_refl _)⟩

/-- A function has a value, at some fuel, where one that it relates to does, for answers `qa` that say of the
assumptions that `qa'` says hold that they do. -/
theorem apply_back_asm (hsim : S.asms = true → ∀ {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}
      {p p' : Expr} {kp : Kind} {u : Bool}, Encodes N S Te true Γ p p' kp u → TruthKind kp p u true →
      ∀ env env', EnvAlike O P N R E T0 S Te Γ env env' →
        qa' (.assumption_holds P (capture env' p') p') = true →
        qa (.assumption_holds Ps (capture env p) p) = true)
    {n : Int} {v' : Value} (h : apply_with O qa' P true n f' vs' = .Ok v') :
    ∃ v m, apply_with O qa Ps true m f vs = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  have h := apply_more (qa := qa') (qa' := holdsOnly qa') (fun _ _ h => h) h
  rw [← fapply_with] at h
  obtain ⟨v, m, e, hr⟩ := rel_apply_back (A := Inox.FMono.asmW (holdsOnly qa) Ps)
    (A' := Inox.FMono.asmW (holdsOnly qa') P) (A2 := allHold) hB hSo hF
    ⟨fun _ _ _ _ _ _ _ hr => by simp [Inox.FMono.asmW] at hr,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr => by
        obtain ⟨rfl, -⟩ := asmW_holdsOnly hr; rfl, nofun, nofun⟩
    ⟨fun _ _ _ _ hr => by simp [Inox.FMono.asmW] at hr,
      fun _ _ r hr => by obtain ⟨rfl, -⟩ := asmW_holdsOnly hr; rfl⟩
    ⟨fun _ _ _ _ _ _ r hr => by simp [Inox.FMono.asmW] at hr,
      fun ha Te cl Γ p p' kp u hp _ hcl hkp env env' hT hΓ r hr => by
        have ha : S.asms = true := by simpa using ha
        obtain ⟨rfl, hh⟩ := asmW_holdsOnly hr
        obtain rfl := hcl ha
        have := hsim ha hp hkp env env' ⟨hT, hΓ⟩ hh
        exact ⟨true, by simp [Inox.FMono.asmW, holdsOnly, this]⟩⟩ ht hf hR h
  rw [fapply_with] at e
  exact ⟨v, m, apply_more (qa := holdsOnly qa) (qa' := qa) (fun _ _ h => h) e, hr⟩
end

/-- Functions that relate have values that relate, for the answers of the typing of functions. -/
theorem apply_alike_det (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true)
    (hD : S.asms = true → DetEnc O Ps P N R E T0 S) {ks : List Kind}
    {k : Kind} {f f' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f') :
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f' := by
  refine ⟨fun vs vs' hR n r e qa hqa => ?_, fun vs vs' hR qa hqa n r' e => ?_⟩
  · obtain ⟨r', m, hr, e'⟩ := apply_fwd_asm hB hSo hF ht hf hR (qa' := qa)
      (fun ha _ _ _ _ _ _ hp hkp _ _ hE h => hqa.2 _ _ (asm_encoded (hD ha) hp hkp hE
        (by simpa only [Oracle.doubtful, decide_eq_true_eq] using h))) e
    exact ⟨m, r', e', hr⟩
  · obtain ⟨r, m, e1, hr⟩ := apply_back_asm hB hSo hF ht hf hR (qa := O.hopeful)
      (fun ha _ _ _ _ _ _ hp hkp _ _ hE h => by
        simp only [Oracle.hopeful, decide_eq_true_eq]
        intro hd
        rw [hqa.2 _ _ (asm_encoded (hD ha) hp hkp hE hd)] at h
        cases h) e
    exact ⟨m, r, e1, hr⟩

/-- Functions that relate correspond in both directions. -/
theorem applyBack (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true)
    (hD : S.asms = true → DetEnc O Ps P N R E T0 S ∧ DetBack O Ps P N R E T0 S)
    {ks : List Kind} {k : Kind} {f f' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f') :
    FnTyping.ApplyBack O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f' := by
  refine ⟨fun vs vs' hR n r e => ?_, fun vs vs' hR n r' e => ?_⟩
  · obtain ⟨r', m, hr, e'⟩ := apply_fwd_asm hB hSo hF ht hf hR (qa' := O.hopeful)
      (fun ha _ _ _ _ _ _ hp hkp _ _ hE h => by
        rwa [← hopeful_alike (hD ha).1 (hD ha).2 hp hkp _ _ hE]) e
    exact ⟨m, r', e', hr⟩
  · obtain ⟨r, m, e1, -⟩ := apply_back_asm hB hSo hF ht hf hR (qa := O.doubtful)
      (fun ha _ _ _ _ _ _ hp hkp _ _ hE h => by
        rwa [doubtful_alike (hD ha).1 (hD ha).2 hp hkp _ _ hE]) e
    exact ⟨m, r, e1⟩

/-- `applyBack` for functions and arguments that relate up to equivalence. -/
theorem applyBack_ev (hT : O.Answered) (hR : O.Respects)
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyBack O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f') {ks : List Kind} {k : Kind} {f f' : Value}
    (hf : RelE O P N R E T0 S (.fn ks k) f f') :
    FnTyping.ApplyBack O Ps P
      (fun vs vs' => RelE O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (RelE O P N R E T0 S k) f f' := by
  obtain ⟨g', hg, hE⟩ := hf
  have h := ha _ _ _ _ hg
  refine ⟨fun vs vs' hv n r e => ?_, fun vs vs' hv n r' e => ?_⟩
  · obtain ⟨ws', hv, hE'⟩ := relE_tuple hv
    obtain ⟨m, r', e1, hr⟩ := h.hope _ _ hv n r e
    obtain ⟨r2, e2, hr2⟩ := (Inox.QEquiv.apply_rr' hR hT.hopeful_consistentC.1 (P := P) (gd := true)
      hE hE' m).ok e1
    exact ⟨m, r2, e2, r', hr, hr2⟩
  · obtain ⟨ws', hv, hE'⟩ := relE_tuple hv
    obtain ⟨r2, e2, -⟩ := (Inox.QEquiv.apply_rr' hR hT.doubtful_consistentC.1 (P := P) (gd := true)
      (Inox.Equivalent.eqv_symm hE) (Inox.Equivalent.values_symm' hE') n).ok e
    exact h.doubt _ _ hv n r2 e2

end Inox.Encoded
