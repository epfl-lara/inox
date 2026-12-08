/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# Well-founded questions

`Oracle.Sound` states the equation of a question of types or truth only where the question is
well-founded (`Oracle.WF`): where its definition determines its answer (`Oracle.Det`), from the
answers of the questions it consults as far as its answer depends on them (`Oracle.detStep`), and
so on in finitely many steps. `Oracle.Det` is the least relation closed under these steps
(`Oracle.Det.closed`), and a fixed point of them (`Oracle.Det.unfold`), with its induction
principle (`Oracle.Det.induct`).

Determination gives each well-founded question one answer (`Oracle.Det.functional`), a sound
oracle gives that answer (`Oracle.Sound.det`), and every oracle that is sound on the functions
that aren't questions has answers that make it sound (`Oracle.exists_sound`).
-/

namespace Inox.Semantics

variable {O : Oracle}

/-- A relation that gives each question at most one answer. -/
def Functional (D : Question → Bool → Prop) : Prop := ∀ q β β', D q β → D q β' → β = β'

/-- A step of the determination of answers, from a relation below `D`. -/
def Oracle.step (O : Oracle) (D : Question → Bool → Prop) (q : Question) (β : Bool) : Prop :=
  ∃ E : Question → Bool → Prop, (∀ q β, E q β → D q β) ∧ Functional E ∧ O.detStep E q β

theorem Oracle.step_mono {D D' : Question → Bool → Prop} (h : ∀ q β, D q β → D' q β)
    {q : Question} {β : Bool} : O.step D q β → O.step D' q β
  | ⟨E, hE, hf, hs⟩ => ⟨E, fun q β e => h q β (hE q β e), hf, hs⟩

theorem Oracle.Det.induct (M : Question → Bool → Prop) (hM : ∀ q β, O.step M q β → M q β)
    {q : Question} {β : Bool} (h : O.Det q β) : M q β :=
  h M fun q β ⟨E, hE, hf, hs⟩ => hM q β ⟨E, hE, hf, hs⟩

theorem Oracle.Det.closed {q : Question} {β : Bool} (h : O.step O.Det q β) : O.Det q β :=
  fun D hD => hD q β (by
    obtain ⟨E, hE, hf, hs⟩ := h
    exact ⟨E, fun r γ e => hE r γ e D hD, hf, hs⟩)

theorem Oracle.Det.unfold {q : Question} {β : Bool} (h : O.Det q β) : O.step O.Det q β :=
  Oracle.Det.induct (O.step O.Det)
    (fun _ _ hs => Oracle.step_mono (fun _ _ => Oracle.Det.closed) hs) h

theorem Oracle.Det.wf {q : Question} {β : Bool} (h : O.Det q β) : O.WF q := ⟨β, h⟩

/-- Answers that agree with every answer of `E` and `E'`, where these agree. -/
noncomputable def combine (E E' : Question → Bool → Prop) (r : Question) : Bool :=
  open Classical in
  if h : ∃ γ, E r γ then h.choose else if h' : ∃ γ, E' r γ then h'.choose else false

theorem combine_left {E E' : Question → Bool → Prop} (hf : Functional E) {r γ} (h : E r γ) :
    combine E E' r = γ := by
  have he : ∃ γ, E r γ := ⟨γ, h⟩
  unfold combine; rw [dite_eq_left_of_eq_true (eq_true he)]
  exact hf _ _ _ he.choose_spec h

theorem combine_right {E E' : Question → Bool → Prop} (hf' : Functional E')
    (hagree : ∀ r γ γ', E r γ → E' r γ' → γ = γ') {r γ} (h : E' r γ) :
    combine E E' r = γ := by
  unfold combine
  split
  · next he => exact hagree _ _ _ he.choose_spec h
  · next he =>
    have he' : ∃ γ, E' r γ := ⟨γ, h⟩
    rw [dite_eq_left_of_eq_true (eq_true he')]
    exact hf' _ _ _ he'.choose_spec h

/-- Determination gives a question at most one answer. -/
theorem Oracle.Det.functional : Functional O.Det := by
  intro q β β' h
  revert β'
  refine Oracle.Det.induct (fun q β => ∀ β', O.Det q β' → β = β') ?_ h
  rintro q β ⟨E, hE, hf, hs⟩ β' h'
  obtain ⟨E', hE', hf', hs'⟩ := h'.unfold
  have hagree : ∀ r γ γ', E r γ → E' r γ' → γ = γ' := fun r γ γ' e e' => hE r γ e γ' (hE' r γ' e')
  have h1 := hs (combine E E') fun r γ e => combine_left hf e
  have h2 := hs' (combine E E') fun r γ e => combine_right hf' hagree e
  exact h1.symm.trans h2

/-- A question whose answers the questions it consults determine. -/
theorem Oracle.Det.step {q : Question} {β : Bool} (h : O.detStep O.Det q β) : O.Det q β :=
  Oracle.Det.closed ⟨O.Det, fun _ _ e => e, Oracle.Det.functional, h⟩

/-- A question whose definition gives its answer without consulting any. -/
theorem Oracle.Det.leaf {q : Question} {β : Bool} (h : O.detStep (fun _ _ => False) q β) :
    O.Det q β :=
  Oracle.Det.closed ⟨_, fun _ _ e => e.elim, fun _ _ _ e => e.elim, h⟩

/-! ## The definitions of the questions, with the oracle's answers -/

@[simp] theorem value_holds_with_answer (P : Program) (v : Value) :
    value_holds_with O O.answer P v = value_holds O P v := by
  cases v <;> rfl

@[simp] theorem all_hold_with_answer (P : Program) (env : Env) (es : List Expr) :
    all_hold_with O O.answer P env es = all_hold O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [all_hold_with, all_hold, ih]; rfl

@[simp] theorem some_holds_with_answer (P : Program) (env : Env) (es : List Expr) :
    some_holds_with O O.answer P env es = some_holds O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [some_holds_with, some_holds, ih]; rfl

@[simp] theorem all_ext_equal_with_answer (P : Program) (xs ys : List Value) :
    all_ext_equal_with O O.answer P xs ys = all_ext_equal O P xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x rest ih => cases ys <;> simp only [all_ext_equal_with, all_ext_equal, ih] <;> rfl

theorem with_answer_eqs :
    value_holds_with O O.answer = value_holds O ∧ all_hold_with O O.answer = all_hold O ∧
      some_holds_with O O.answer = some_holds O ∧ all_ext_equal_with O O.answer = all_ext_equal O :=
  ⟨by funext; simp, by funext; simp, by funext; simp, by funext; simp⟩

/-- The definition of a question with the oracle's answers, as `Oracle.Sound` states it. -/
macro "answer_rhs" h:ident : tactic => `(tactic| (
  simp only [Oracle.rhsWith] at $h:ident
  try rw [with_answer_eqs.1] at $h:ident
  try rw [with_answer_eqs.2.1] at $h:ident
  try rw [with_answer_eqs.2.2.1] at $h:ident
  try rw [with_answer_eqs.2.2.2] at $h:ident))

/-- A sound oracle answers each well-founded question as its definition does. -/
theorem Oracle.Sound.answer (hO : O.Sound) {q : Question} (hq : O.WF q) :
    O.answer q = O.rhsWith O.answer q := by
  cases q <;> simp only [Oracle.rhsWith] <;>
    (try rw [with_answer_eqs.1]) <;> (try rw [with_answer_eqs.2.1]) <;>
    (try rw [with_answer_eqs.2.2.1]) <;> (try rw [with_answer_eqs.2.2.2])
  all_goals first
    | exact hO.has_type _ _ _ _ hq
    | exact hO.holds _ _ _ hq
    | exact hO.invariant_holds _ _ _ _ _ hq
    | exact hO.function_has_type _ _ _ _ _ hq
    | exact hO.pi_has_type _ _ _ _ _ hq
    | exact hO.function_terminates _ _ _ _ hq
    | exact hO.pi_terminates _ _ _ _ hq
    | exact hO.sigma_has_type _ _ _ _ _ hq
    | exact hO.have_types _ _ _ _ hq
    | exact hO.params_have_types _ _ _ _ hq
    | exact hO.all_have_type _ _ _ _ hq
    | exact hO.bag_has_type _ _ _ _ hq
    | exact hO.map_has_type _ _ _ _ _ hq
    | exact hO.prop_holds _ _ _ hq
    | exact hO.ext_equal _ _ _ hq

/-- An oracle that is sound on the functions that aren't questions, and answers each
well-founded question as its definition does, is sound. -/
theorem Oracle.Sound.of_answer (hO : O.SoundRest)
    (h : ∀ q, O.WF q → O.answer q = O.rhsWith O.answer q) : O.Sound :=
  { hO with
    has_type := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    holds := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    invariant_holds := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    function_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    pi_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    function_terminates := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    pi_terminates := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    sigma_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    have_types := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    params_have_types := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    all_have_type := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    bag_has_type := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    map_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    prop_holds := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    ext_equal := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e }

/-- A sound oracle gives each well-founded question the answer that determination gives it. -/
theorem Oracle.Sound.det (hO : O.Sound) {q : Question} {β : Bool} (h : O.Det q β) :
    O.answer q = β := by
  have := Oracle.Det.induct (fun q β => O.Det q β ∧ O.answer q = β) ?_ h
  · exact this.2
  rintro q β ⟨E, hE, hf, hs⟩
  have hd : O.Det q β :=
    Oracle.Det.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
  exact ⟨hd, (hO.answer hd.wf).trans (hs O.answer fun r γ e => (hE r γ e).2)⟩

/-- Two sound oracles that agree on the functions that aren't questions agree on the well-founded
questions. -/
theorem Oracle.Sound.unique {O' : Oracle} (hO : O.Sound) (hO' : O'.Sound)
    (hrest : O'.rhsWith = O.rhsWith) {q : Question} (hq : O.WF q) : O.answer q = O'.answer q := by
  obtain ⟨β, h⟩ := hq
  have h' : O'.Det q β := by
    unfold Oracle.Det Oracle.detStep at *
    rw [hrest]; exact h
  rw [hO.det h, hO'.det h']

/-! ## Existence -/

set_option smartUnfolding false in
/-- The definitions of the questions don't depend on the oracle's answers, since evaluation asks
no question: the kernel sees it by unfolding them. -/
theorem Oracle.rhsWith_withAnswers (qa : Question → Bool) :
    (O.withAnswers qa).rhsWith = O.rhsWith := by
  delta Oracle.rhsWith
  with_unfolding_all rfl

@[simp] theorem Oracle.answer_withAnswers (qa : Question → Bool) :
    (O.withAnswers qa).answer = qa := by
  funext q
  cases q <;> rfl

theorem Oracle.det_withAnswers (qa : Question → Bool) :
    (O.withAnswers qa).Det = O.Det := by
  unfold Oracle.Det Oracle.detStep
  rw [Oracle.rhsWith_withAnswers]

set_option smartUnfolding false in
theorem Oracle.soundRest_withAnswers (hO : O.SoundRest) (qa : Question → Bool) :
    (O.withAnswers qa).SoundRest := by
  cases hO
  constructor <;> with_unfolding_all assumption

/-- The answers that determination gives, and `false` to the questions that aren't well-founded. -/
noncomputable def Oracle.detAnswer (O : Oracle) (q : Question) : Bool :=
  open Classical in
  if h : ∃ β, O.Det q β then h.choose else false

theorem Oracle.detAnswer_eq {q : Question} {β : Bool} (h : O.Det q β) : O.detAnswer q = β := by
  have he : ∃ β, O.Det q β := ⟨β, h⟩
  unfold Oracle.detAnswer; rw [dite_eq_left_of_eq_true (eq_true he)]
  exact Oracle.Det.functional _ _ _ he.choose_spec h

/-- Every oracle that is sound on the functions that aren't questions, with the answers that
determination gives, is sound. -/
theorem Oracle.sound_detAnswer (hO : O.SoundRest) : (O.withAnswers O.detAnswer).Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO _) ?_
  intro q hq
  rw [Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.det_withAnswers] at h
  obtain ⟨E, hE, _, hs⟩ := h.unfold
  rw [Oracle.detAnswer_eq h]
  exact (hs _ fun r γ e => Oracle.detAnswer_eq (hE r γ e)).symm

/-- An oracle that is sound on the functions that aren't questions has answers to the questions
that make it sound. -/
theorem Oracle.exists_sound (hO : O.SoundRest) :
    ∃ qa : Question → Bool, (O.withAnswers qa).Sound :=
  ⟨_, Oracle.sound_detAnswer hO⟩

end Inox.Semantics
