/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QClass
import all Inox.Semantics

@[expose] public section


/-!
# Moving determination along a map of questions

A map `φ` of questions, such as the one that asks of a program `P'` what a question asks of `P`,
keeps what determination by answers that respect an equivalence `S` gives, on the questions of a
class `G` closed under `S`, when the definition of each question of `G` reads the answers of its
image as it reads those of the question: with answers that agree, through `φ`, on the questions of
`G` and on those that determination answers `false` in both programs (`Oracle.DetC.transfer`).
The induction is on the determination of the question, one unfolding of its definition at a time.
-/

namespace Inox.Semantics

variable {O : Oracle} {S : Question → Question → Prop}

/-- A question that determination answers `false`, and its image by `φ` too. -/
def BothFalse (O : Oracle) (S : Question → Question → Prop) (φ : Question → Question)
    (r : Question) : Prop :=
  O.DetC S r false ∧ O.DetC S (φ r) false

/-- Answers that agree through `φ` with `qa'` on the questions of `G` and on those that are
determined `false` with their images. -/
def AgreeVia (O : Oracle) (S : Question → Question → Prop) (φ : Question → Question)
    (G : Question → Prop) (qa qa' : Question → Bool) : Prop :=
  (∀ r, G r → qa r = qa' (φ r)) ∧ (∀ r, BothFalse O S φ r → qa r = false ∧ qa' (φ r) = false)

/-- The questions of a class whose definitions read answers that agree through `φ` alike. -/
def ReadsAlike (O : Oracle) (S : Question → Question → Prop) (φ : Question → Question)
    (G G0 : Question → Prop) : Prop :=
  ∀ q, G0 q → ∀ qa qa', Respecting S qa → Respecting S qa' → AgreeVia O S φ G qa qa' →
    O.rhsWith qa q = O.rhsWith qa' (φ q)

/-- The questions equivalent to one of `G0`. -/
def SClosure (S : Question → Question → Prop) (G0 : Question → Prop) (q : Question) : Prop :=
  ∃ q0, S q0 q ∧ G0 q0

section
variable (hS : Equivalence S)
  (hrhs : ∀ q q' qa, S q q' → Respecting S qa → O.rhsWith qa q = O.rhsWith qa q')
  {φ : Question → Question} (hφ : ∀ r r', S r r' → S (φ r) (φ r'))

include hS in
theorem SClosure.closed {G0 : Question → Prop} {r r' : Question} (h : S r r')
    (hr : SClosure S G0 r) : SClosure S G0 r' :=
  let ⟨q0, h0, hg⟩ := hr; ⟨q0, hS.trans h0 h, hg⟩

include hrhs hφ in
/-- What the questions of `G0` read alike, those equivalent to them read alike. -/
theorem ReadsAlike.closure {G G0 : Question → Prop} (h : ReadsAlike O S φ G G0) :
    ReadsAlike O S φ G (SClosure S G0) := by
  rintro q ⟨q0, h0, hg⟩ qa qa' hqa hqa' hag
  rw [← hrhs _ _ qa h0 hqa, h q0 hg qa qa' hqa hqa' hag, hrhs _ _ qa' (hφ _ _ h0) hqa']

include hS hrhs hφ in
/-- **Determination along `φ`.** A question of a class `G` closed under `S`, whose questions read
answers that agree through `φ` alike, is determined as its image is. -/
theorem Oracle.DetC.transfer {G : Question → Prop} (hG : ∀ r r', S r r' → G r → G r')
    (hsem : ReadsAlike O S φ G G) {q : Question} {β : Bool} (h : O.DetC S q β) (hq : G q) :
    O.DetC S (φ q) β := by
  have key := Oracle.DetC.induct (S := S)
    (fun q β => O.DetC S q β ∧ (G q → O.DetC S (φ q) β)) ?_ h
  · exact key.2 hq
  rintro q β ⟨E, hE, hf, hs⟩
  refine ⟨Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩, fun hq => ?_⟩
  -- The image is determined with all the answers that determination gives.
  refine Oracle.DetC.closed ⟨O.DetC S, fun _ _ h => h,
    fun r r' γ γ' hr e e' => Oracle.DetC.classFun hS hrhs e hr e', fun qa' hqa' he' => ?_⟩
  -- Answers to the questions of `q` that agree with `E`, and else with `qa'` through `φ`.
  let E' : Question → Bool → Prop := fun r γ => (G r ∨ BothFalse O S φ r) ∧ qa' (φ r) = γ
  have hf' : ClassFun S E' := fun r r' γ γ' hr ⟨_, e⟩ ⟨_, e'⟩ =>
    e.symm.trans ((hqa' _ _ (hφ r r' hr)).trans e')
  obtain ⟨hres, hl, hr⟩ := classAnswers_spec hS hf hf' (fun r r' β γ hrr e ⟨hb, e'⟩ => by
    rcases hb with hg | ⟨hb1, hb2⟩
    · have hd := (hE r β e).2 (hG r' r (hS.symm hrr) hg)
      rw [← e', ← hqa' _ _ (hφ r r' hrr)]
      exact (he' _ _ hd).symm
    · rw [Oracle.DetC.classFun hS hrhs (hE r β e).1 hrr hb1, ← e']
      exact (he' _ _ hb2).symm)
  have hag : AgreeVia O S φ G (classAnswers S E E') qa' :=
    ⟨fun r hg => hr r _ ⟨.inl hg, rfl⟩, fun r hb =>
      ⟨(hr r _ ⟨.inr hb, rfl⟩).trans (he' _ _ hb.2), he' _ _ hb.2⟩⟩
  rw [← hsem q hq _ qa' hres hqa' hag]
  exact hs _ hres hl

include hS hrhs hφ in
/-- **Determination at a question whose definition reads as that of a determined one.** Where the
definition of `q'` reads answers that agree through `φ` as that of a question `q` determined `β`
reads them, `q'` is determined `β`: the questions that `q` reads are moved by `φ` as in
`Oracle.DetC.transfer`, but `q'` itself needn't be the image of `q`, such as a question about another
value with the same reads. -/
theorem Oracle.DetC.transfer_top {G : Question → Prop} (hG : ∀ r r', S r r' → G r → G r')
    (hsem : ReadsAlike O S φ G G) {q q' : Question} {β : Bool} (h : O.DetC S q β)
    (htop : ∀ qa qa', Respecting S qa → Respecting S qa' → AgreeVia O S φ G qa qa' →
      O.rhsWith qa q = O.rhsWith qa' q') :
    O.DetC S q' β := by
  obtain ⟨E, hE, hf, hs⟩ := h.unfold
  refine Oracle.DetC.closed ⟨O.DetC S, fun _ _ h => h,
    fun r r' γ γ' hr e e' => Oracle.DetC.classFun hS hrhs e hr e', fun qa' hqa' he' => ?_⟩
  let E' : Question → Bool → Prop := fun r γ => (G r ∨ BothFalse O S φ r) ∧ qa' (φ r) = γ
  have hf' : ClassFun S E' := fun r r' γ γ' hr ⟨_, e⟩ ⟨_, e'⟩ =>
    e.symm.trans ((hqa' _ _ (hφ r r' hr)).trans e')
  obtain ⟨hres, hl, hr⟩ := classAnswers_spec hS hf hf' (fun r r' β γ hrr e ⟨hb, e'⟩ => by
    rcases hb with hg | ⟨hb1, hb2⟩
    · have hd := Oracle.DetC.transfer hS hrhs hφ hG hsem (hE r β e) (hG r' r (hS.symm hrr) hg)
      rw [← e', ← hqa' _ _ (hφ r r' hrr)]
      exact (he' _ _ hd).symm
    · rw [Oracle.DetC.classFun hS hrhs (hE r β e) hrr hb1, ← e']
      exact (he' _ _ hb2).symm)
  have hag : AgreeVia O S φ G (classAnswers S E E') qa' :=
    ⟨fun r hg => hr r _ ⟨.inl hg, rfl⟩, fun r hb =>
      ⟨(hr r _ ⟨.inr hb, rfl⟩).trans (he' _ _ hb.2), he' _ _ hb.2⟩⟩
  rw [← htop _ qa' hres hqa' hag]
  exact hs _ hres hl

end

end Inox.Semantics
