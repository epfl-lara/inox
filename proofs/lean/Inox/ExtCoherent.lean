/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Founded
import all Inox.Semantics

@[expose] public section


/-!
# Answers to extensional equalities that match the values of the functions

Guarded evaluation reads the oracle's answers to the assumptions of propositions, so the values of
a closure depend on these answers, and where an assumption is neither determined to hold nor to
fail, the extensional equality of the closure to another one may not be determined either. A
sound oracle may then answer it against the values that the closures have with its own answers.

Each sound oracle has a sound variant, with the same answers but to extensional equalities that
aren't well-founded, whose answers to all extensional equalities are those that their definitions
give with its answers (`Oracle.Sound.extCoherent`): the definition of an extensional equality
reads the answers to extensional equalities only positively (`rhs_ext_mono`), so the greatest
fixed point of these definitions gives them. The proofs about certificates take this variant,
whose determined answers are those of the oracle. So two values that go on without an end, such as
streams, are equal there wherever nothing tells them apart (`Oracle.ExtCoherent.greatest`), and a
difference of them that a solution determines is one that some of their parts have.
-/

namespace Inox.Semantics

variable {O : Oracle}

/-- `qa'` answers as `qa` does, but possibly `true` to more extensional equalities. -/
def ExtLe (qa qa' : Question → Bool) : Prop :=
  (∀ q, ¬q.IsExt → qa q = qa' q) ∧
    ∀ P a b, qa (.ext_equal P a b) = true → qa' (.ext_equal P a b) = true

theorem ExtLe.guard {qa qa' : Question → Bool} (h : ExtLe qa qa') : AgreeGuard qa qa' :=
  ⟨fun _ _ _ => h.1 _ (by simp [Question.IsExt]), fun _ _ _ => h.1 _ (by simp [Question.IsExt])⟩

theorem all_ext_equal_with_mono {qa qa' : Question → Bool} (h : ExtLe qa qa') (P : Program) :
    ∀ xs ys, all_ext_equal_with O qa P xs ys = true → all_ext_equal_with O qa' P xs ys = true
  | [], [], _ => by simp [all_ext_equal_with]
  | [], _ :: _, hr => by simp [all_ext_equal_with] at hr
  | _ :: _, [], hr => by simp [all_ext_equal_with] at hr
  | x :: xs, y :: ys, hr => by
    simp only [all_ext_equal_with, Bool.and_eq_true] at hr ⊢
    exact ⟨h.2 _ _ _ hr.1, all_ext_equal_with_mono h P xs ys hr.2⟩

theorem ext_member_with_mono {qa qa' : Question → Bool} (h : ExtLe qa qa') (P : Program)
    (v : Value) : ∀ xs, ext_member_with O qa P xs v = true → ext_member_with O qa' P xs v = true
  | [], hr => by simp [ext_member_with] at hr
  | x :: xs, hr => by
    simp only [ext_member_with, Bool.or_eq_true] at hr ⊢
    exact hr.imp (h.2 _ _ _) (ext_member_with_mono h P v xs)

theorem ext_subset_with_mono {qa qa' : Question → Bool} (h : ExtLe qa qa') (P : Program)
    (ys : List Value) :
    ∀ xs, ext_subset_with O qa P xs ys = true → ext_subset_with O qa' P xs ys = true
  | [], _ => by simp [ext_subset_with]
  | x :: xs, hr => by
    simp only [ext_subset_with, Bool.and_eq_true] at hr ⊢
    exact ⟨ext_member_with_mono h P x ys hr.1, ext_subset_with_mono h P ys xs hr.2⟩

/-- The definition of an extensional equality reads the answers to extensional equalities only
positively, and evaluation reads none of them. -/
theorem rhs_ext_mono {qa qa' : Question → Bool} (h : ExtLe qa qa') (P : Program) (a b : Value)
    (hr : O.rhsWith qa (.ext_equal P a b) = true) : O.rhsWith qa' (.ext_equal P a b) = true := by
  have hap : ∀ n f vs, apply_with O qa P true n f vs = apply_with O qa' P true n f vs :=
    fun n f vs => apply_with_congr' (fun _ => h.guard) n f vs
  have hty : ∀ env vs ts, qa (.have_types P env vs ts) = qa' (.have_types P env vs ts) :=
    fun _ _ _ => h.1 _ (by simp [Question.IsExt])
  have hph : ∀ env t, qa (.prop_holds P env t) = qa' (.prop_holds P env t) :=
    fun _ _ => h.1 _ (by simp [Question.IsExt])
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases a <;> cases b <;> simp only [Oracle.rhsWith] at hr ⊢ <;> try exact hr
  case ClosureV.ClosureV =>
    cases eq
    · exact hr
    · simp only [hap, hty, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_true] at hr ⊢
      intro vs
      rcases hr vs with h1 | h1 | ⟨n, x, y, ⟨h2, h3⟩, h4⟩
      · exact .inl h1
      · exact .inr (.inl fun n x => by rw [← hap, ← hap]; exact h1 n x)
      · exact .inr (.inr ⟨n, x, y, ⟨h2, h3⟩,
          h.2 _ _ _ h4⟩)
  case TupleV.TupleV => exact all_ext_equal_with_mono h _ _ _ hr
  case SetV.SetV =>
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨ext_subset_with_mono h _ _ _ hr.1, ext_subset_with_mono h _ _ _ hr.2⟩
  split at hr
  · revert hr
    split <;> (try split) <;> simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, hph] <;> exact id
  · simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨hr.1, all_ext_equal_with_mono h _ _ _ hr.2⟩

section Gfp

variable (O)

/-- The extensional equalities that answers which answer equivalent questions alike don't
determine. -/
def ExtOpen (q : Question) : Prop := q.IsExt ∧ ¬O.WFC q

open Classical in
/-- The oracle's answers, but `true` to the extensional equalities of `S` that aren't
well-founded, and `false` to the others. -/
noncomputable def extAns (S : Question → Prop) (q : Question) : Bool :=
  if ExtOpen O q then decide (S q) else O.answer q

/-- Extensional equalities that aren't well-founded and whose definitions hold with the answers
`true` to them. -/
def ExtPost (S : Question → Prop) : Prop :=
  ∀ q, S q → ExtOpen O q ∧ O.rhsWith (extAns O S) q = true

/-- The greatest such set. -/
def extGfp (q : Question) : Prop := ∃ S, ExtPost O S ∧ S q

variable {O}

theorem extAns_le {S S' : Question → Prop} (h : ∀ q, S q → S' q) :
    ExtLe (extAns O S) (extAns O S') := by
  refine ⟨fun q hq => ?_, fun P a b ha => ?_⟩
  · have : ¬ExtOpen O q := fun h => hq h.1
    simp only [extAns, this, ite_false]
  · unfold extAns at ha ⊢
    split at ha
    · simp only [decide_eq_true_eq] at ha
      simp only [*, ite_true, decide_eq_true_eq]
    · simp only [*, ite_false]

theorem rhs_extAns_mono {S S' : Question → Prop} (h : ∀ q, S q → S' q) {q : Question}
    (hq : q.IsExt) (hr : O.rhsWith (extAns O S) q = true) : O.rhsWith (extAns O S') q = true := by
  cases q <;> simp only [Question.IsExt] at hq
  exact rhs_ext_mono (extAns_le h) _ _ _ hr

theorem extPost_gfp : ExtPost O (extGfp O) := by
  rintro q ⟨S, hS, hq⟩
  obtain ⟨ho, hr⟩ := hS q hq
  exact ⟨ho, rhs_extAns_mono (fun r hr => ⟨S, hS, hr⟩) ho.1 hr⟩

/-- The answers of the greatest fixed point. -/
noncomputable def extCoh (O : Oracle) : Question → Bool := extAns O (extGfp O)

theorem extCoh_rest {q : Question} (hq : ¬q.IsExt) : extCoh O q = O.answer q := by
  have : ¬ExtOpen O q := fun h => hq h.1
  simp only [extCoh, extAns, this, ite_false]

/-- Equivalent questions are both extensional equalities or neither. -/
theorem sq_isExt {r r' : Question} (h : QEquiv.SQ r r') : r.IsExt ↔ r'.IsExt := by
  rcases h with rfl | h
  · exact Iff.rfl
  induction h with
  | step h => cases h <;> simp [Question.IsExt]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

section
variable (hT : O.Answered)
include hT

theorem wfc_sq {r r' : Question} (h : QEquiv.SQ r r') (hw : O.WFC r) : O.WFC r' :=
  let ⟨β, hd⟩ := hw
  ⟨β, hd.inv hT.rhs_sq h⟩

theorem extOpen_sq {r r' : Question} (h : QEquiv.SQ r r') : ExtOpen O r ↔ ExtOpen O r' :=
  ⟨fun ⟨hx, hw⟩ => ⟨(sq_isExt h).1 hx, fun hw' => hw (wfc_sq hT (QEquiv.sq_equivalence.symm h) hw')⟩,
    fun ⟨hx, hw⟩ => ⟨(sq_isExt h).2 hx, fun hw' => hw (wfc_sq hT h hw')⟩⟩

/-- The answers of the greatest fixed point are those that determination by answers that answer
equivalent questions alike gives. -/
theorem extCoh_detC : ∀ r γ, O.DetC QEquiv.SQ r γ → extCoh O r = γ := by
  intro r γ h
  have : ¬ExtOpen O r := fun ho => ho.2 ⟨γ, h⟩
  simp only [extCoh, extAns, this, ite_false]
  exact hT.detC r γ h

/-- The answers with `true` to the open extensional equalities of a set closed under the
equivalence of questions answer equivalent questions alike. -/
theorem extAns_respecting {S : Question → Prop}
    (hS : ∀ r r', QEquiv.SQ r r' → S r → S r') : Respecting QEquiv.SQ (extAns O S) := by
  intro r r' h
  unfold extAns
  by_cases ho : ExtOpen O r
  · have ho' := (extOpen_sq hT h).1 ho
    rw [ite_eq_left ho, ite_eq_left ho']
    exact decide_eq_decide.2 ⟨hS r r' h, hS r' r (QEquiv.sq_equivalence.symm h)⟩
  · have ho' : ¬ExtOpen O r' := fun h' => ho ((extOpen_sq hT h).2 h')
    rw [ite_eq_right ho, ite_eq_right ho']
    exact hT.respecting r r' h

/-- The greatest fixed point is closed under the equivalence of questions. -/
theorem extGfp_sq {r r' : Question} (h : QEquiv.SQ r r') (hr : extGfp O r) : extGfp O r' := by
  let S' : Question → Prop := fun q => ∃ r0, extGfp O r0 ∧ QEquiv.SQ r0 q
  have hS' : ∀ q q', QEquiv.SQ q q' → S' q → S' q' :=
    fun q q' hq ⟨r0, h0, hs⟩ => ⟨r0, h0, QEquiv.sq_equivalence.trans hs hq⟩
  have hle : ∀ q, extGfp O q → S' q := fun q hq => ⟨q, hq, QEquiv.sq_equivalence.refl q⟩
  have hpost : ExtPost O S' := by
    rintro q ⟨r0, h0, hs⟩
    obtain ⟨ho, hrhs⟩ := extPost_gfp _ h0
    refine ⟨(extOpen_sq hT hs).1 ho, ?_⟩
    rw [← hT.rhs_sq r0 q _ hs (extAns_respecting hT hS')]
    exact rhs_extAns_mono hle ho.1 hrhs
  exact ⟨S', hpost, ⟨r, hr, h⟩⟩

/-- The answers of the greatest fixed point answer equivalent questions alike. -/
theorem extCoh_respecting : Respecting QEquiv.SQ (extCoh O) :=
  extAns_respecting hT fun _ _ h hr => extGfp_sq hT h hr

end

/-- The answers of the greatest fixed point are those of the definitions of the extensional
equalities. -/
theorem extCoh_coherent (hT : O.Answered) (P : Program) (a b : Value) :
    extCoh O (.ext_equal P a b) = O.rhsWith (extCoh O) (.ext_equal P a b) := by
  by_cases hw : O.WFC (.ext_equal P a b)
  · obtain ⟨β, h⟩ := hw
    obtain ⟨E, hE, _, hs⟩ := h.unfold
    rw [extCoh_detC hT _ _ h,
      hs _ (extCoh_respecting hT) fun r γ e => extCoh_detC hT r γ (hE r γ e)]
  · have ho : ExtOpen O (.ext_equal P a b) := ⟨trivial, hw⟩
    by_cases hg : extGfp O (.ext_equal P a b)
    · have hv : extCoh O (.ext_equal P a b) = true := by
        simp only [extCoh, extAns, ho, ite_true, decide_eq_true_eq]; exact hg
      rw [hv]; exact (extPost_gfp _ hg).2.symm
    · have hv : extCoh O (.ext_equal P a b) = false := by
        simp only [extCoh, extAns, ho, ite_true, decide_eq_false_iff_not]; exact hg
      rw [hv]
      cases hr : O.rhsWith (extCoh O) (.ext_equal P a b)
      · rfl
      · -- adding the question to the greatest fixed point keeps it one
        exfalso
        let S' : Question → Prop := fun r => extGfp O r ∨ r = .ext_equal P a b
        have hle : ∀ r, extGfp O r → S' r := fun r h => .inl h
        have hS' : ExtPost O S' := by
          rintro r (hr' | rfl)
          · obtain ⟨ho', hr''⟩ := extPost_gfp _ hr'
            exact ⟨ho', rhs_extAns_mono hle ho'.1 hr''⟩
          · exact ⟨ho, rhs_extAns_mono hle trivial hr⟩
        exact hg ⟨S', hS', .inr rfl⟩

open Classical in
/-- The answers `qa`, and `true` to the questions of `S`. -/
noncomputable def orAns (qa : Question → Bool) (S : Question → Prop) (q : Question) : Bool :=
  qa q || decide (S q)

theorem orAns_iff {qa : Question → Bool} {S : Question → Prop} {q : Question} :
    orAns qa S q = true ↔ qa q = true ∨ S q := by simp [orAns]

theorem orAns_le {qa : Question → Bool} {S S' : Question → Prop} (h : ∀ q, S q → S' q)
    (hS : ∀ q, S' q → q.IsExt) : ExtLe (orAns qa S) (orAns qa S') := by
  refine ⟨fun q hq => ?_, fun P a b ha => orAns_iff.2 ((orAns_iff.1 ha).imp_right (h _))⟩
  have h2 : ¬S' q := fun h => hq (hS _ h)
  have h1 : ¬S q := fun hs => h2 (h _ hs)
  simp only [orAns, h1, h2]

/-- The extensional equalities whose definitions hold with the answers `true` to them hold in the
greatest fixed point: those that aren't well-founded are in it, and the others are determined to hold, by
the induction that determines them. -/
theorem extCoh_greatest (hT : O.Answered) {S : Question → Prop} (hx : ∀ q, S q → q.IsExt)
    (hS : ∀ q, S q → O.rhsWith (orAns (extCoh O) S) q = true) {q : Question} (hq : S q) :
    extCoh O q = true := by
  -- the questions equivalent to those of `S`
  let S' : Question → Prop := fun q => ∃ r0, S r0 ∧ QEquiv.SQ r0 q
  have hx' : ∀ q, S' q → q.IsExt := fun q ⟨r0, h0, hs⟩ => (sq_isExt hs).1 (hx _ h0)
  have hcl : ∀ q q', QEquiv.SQ q q' → S' q → S' q' :=
    fun q q' hq ⟨r0, h0, hs⟩ => ⟨r0, h0, QEquiv.sq_equivalence.trans hs hq⟩
  have hresp : Respecting QEquiv.SQ (orAns (extCoh O) S') := by
    intro r r' h
    have h2 : S' r ↔ S' r' := ⟨hcl _ _ h, hcl _ _ (QEquiv.sq_equivalence.symm h)⟩
    simp only [orAns, extCoh_respecting hT r r' h]
    rw [decide_eq_decide.2 h2]
  have hS' : ∀ q, S' q → O.rhsWith (orAns (extCoh O) S') q = true := by
    rintro q ⟨r0, h0, hs⟩
    rw [← hT.rhs_sq r0 q _ hs hresp]
    have hle := orAns_le (qa := extCoh O) (S := S) (S' := S')
      (fun q hq => ⟨q, hq, QEquiv.sq_equivalence.refl q⟩) hx'
    have hr := hS r0 h0
    have hi := hx r0 h0
    cases r0 <;> simp only [Question.IsExt] at hi
    exact rhs_ext_mono hle _ _ _ hr
  have hdet : ∀ q β, O.DetC QEquiv.SQ q β → S' q → β = true := by
    intro q β h
    refine (Oracle.DetC.induct (S := QEquiv.SQ)
      (fun q β => O.DetC QEquiv.SQ q β ∧ (S' q → β = true)) ?_ h).2
    rintro q β ⟨E, hE, hf, hs⟩
    refine ⟨Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩, fun hq => ?_⟩
    rw [← hS' q hq]
    refine (hs _ hresp fun r γ e => ?_).symm
    by_cases hr : S' r
    · rw [(hE r γ e).2 hr]; exact orAns_iff.2 (.inr hr)
    · simp only [orAns, hr, decide_false, Bool.or_false]
      exact extCoh_detC hT r γ (hE r γ e).1
  have hopen : ∀ q, S' q → ¬ExtOpen O q → extCoh O q = true := by
    intro q hq ho
    have hw : O.WFC q := Classical.byContradiction fun hw => ho ⟨hx' q hq, hw⟩
    obtain ⟨β, h⟩ := hw
    rw [extCoh_detC hT q β h, hdet q β h hq]
  have hq' : S' q := ⟨q, hq, QEquiv.sq_equivalence.refl q⟩
  by_cases ho : ExtOpen O q
  · let S2 : Question → Prop := fun r => extGfp O r ∨ S' r ∧ ExtOpen O r
    have he : orAns (extCoh O) S' = extAns O S2 := by
      funext r
      by_cases hr : ExtOpen O r
      · rw [Bool.eq_iff_iff, orAns_iff]
        simp only [extCoh, extAns, hr, ite_true, S2, and_true, decide_eq_true_eq]
      · by_cases hs : S' r
        · have h1 := hopen r hs hr
          have h2 : O.answer r = true := by simpa only [extCoh, extAns, hr, ite_false] using h1
          simp only [orAns, h1, Bool.true_or, extAns, hr, ite_false, h2]
        · simp only [orAns, extCoh, extAns, hr, hs, ite_false, decide_false, Bool.or_false]
    have hpost : ExtPost O S2 := by
      rintro r (hr | ⟨hr, hro⟩)
      · obtain ⟨ho', hr'⟩ := extPost_gfp _ hr
        exact ⟨ho', rhs_extAns_mono (fun _ h => .inl h) ho'.1 hr'⟩
      · exact ⟨hro, he ▸ hS' r hr⟩
    simp only [extCoh, extAns, ho, ite_true, decide_eq_true_eq]
    exact ⟨S2, hpost, .inr ⟨hq', ho⟩⟩
  · exact hopen q hq' ho

end Gfp

/-- The oracle's answers to the extensional equalities are the greatest ones that their definitions
give. -/
structure Oracle.ExtCoherent (O : Oracle) : Prop where
  /-- The answers are those of the definitions. -/
  out : ∀ P a b, O.answer (.ext_equal P a b) = O.rhsWith O.answer (.ext_equal P a b)
  /-- Extensional equalities whose definitions hold with the answers `true` to them hold. -/
  greatest : ∀ S : Question → Prop, (∀ q, S q → q.IsExt) →
    (∀ q, S q → O.rhsWith (orAns O.answer S) q = true) → ∀ q, S q → O.answer q = true

end Inox.Semantics

namespace Inox.Semantics

variable {O : Oracle}

/-- The variant of `Oracle.Sound.extCoherent`: the oracle with the answers of the greatest fixed
point of the definitions of the extensional equalities that aren't well-founded. -/
noncomputable def Oracle.extVariant (O : Oracle) : Oracle := O.withAnswers (extCoh O)

theorem Oracle.extVariant_answer {q : Question} (hq : ¬q.IsExt) :
    O.extVariant.answer q = O.answer q := by
  rw [Oracle.extVariant, Oracle.answer_withAnswers, extCoh_rest hq]

theorem Oracle.Answered.extVariant (hT : O.Answered) : O.extVariant.Answered where
  rhs_sq := by rw [Oracle.extVariant, Oracle.rhsWith_withAnswers]; exact hT.rhs_sq
  respecting := by rw [Oracle.extVariant, Oracle.answer_withAnswers]; exact extCoh_respecting hT
  detC := by
    rw [Oracle.extVariant, Oracle.answer_withAnswers, Oracle.detC_withAnswers]
    exact extCoh_detC hT
  true_detC q hq h := by
    rw [Oracle.extVariant_answer hq] at h
    rw [Oracle.extVariant, Oracle.detC_withAnswers]
    exact hT.true_detC q hq h

theorem Oracle.extVariant_typingWF {P : Program} (hT : O.TypingWF P) :
    O.extVariant.TypingWF P where
  toAnswered := hT.toAnswered.extVariant
  admits_iff := hT.admits_iff
  noOpaque_partial := hT.noOpaque_partial

/-- The variant is sound. -/
theorem Oracle.Answered.extVariant_sound (hT : O.Answered) (hO : O.SoundRest) :
    O.extVariant.Sound :=
  hT.extVariant.toSound (Oracle.soundRest_withAnswers hO _)

theorem Oracle.extVariant_sound (hO : O.Sound) {P : Program} (hT : O.TypingWF P) :
    O.extVariant.Sound := hT.toAnswered.extVariant_sound hO.toSoundRest

/-- The variant answers the extensional equalities as their definitions do, `true` wherever it can. -/
theorem Oracle.Answered.extVariant_extCoherent (hT : O.Answered) : O.extVariant.ExtCoherent := by
  refine ⟨fun P a b => ?_, fun S hx hS q hq => ?_⟩
  · rw [Oracle.extVariant, Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
    exact extCoh_coherent hT P a b
  · rw [Oracle.extVariant, Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers] at hS
    rw [Oracle.extVariant, Oracle.answer_withAnswers]
    exact extCoh_greatest hT hx hS hq

theorem Oracle.extVariant_extCoherent {P : Program} (hT : O.TypingWF P) :
    O.extVariant.ExtCoherent := hT.toAnswered.extVariant_extCoherent

theorem Oracle.extVariant_respects (hR : O.Respects) : O.extVariant.Respects := by
  have hh : ∀ P env p, O.extVariant.assumption_holds P env p = O.assumption_holds P env p :=
    fun P env p => Oracle.extVariant_answer (q := .assumption_holds P env p) (by simp [Question.IsExt])
  have hf : ∀ P env p, O.extVariant.assumption_fails P env p = O.assumption_fails P env p :=
    fun P env p => Oracle.extVariant_answer (q := .assumption_fails P env p) (by simp [Question.IsExt])
  refine ⟨hR.value_eq, hR.set_contains, hR.subset, hR.bag_get, hR.map_get, hR.resolve, hR.resolve_all, fun P env p env2 q => ?_,
    hR.admits⟩
  have := hR.assumption P env p env2 q
  simp only [respects_assumption] at this ⊢
  rw [hh, hh, hf, hf]
  exact this

end Inox.Semantics
