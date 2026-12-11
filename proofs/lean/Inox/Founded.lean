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

attribute [simp] prim_has_type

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

/-- Questions of the same definition have the same determined answers. -/
theorem Oracle.Det.of_rhs {q q' : Question} {β : Bool} (h : O.Det q β)
    (e : ∀ qa, O.rhsWith qa q' = O.rhsWith qa q) : O.Det q' β :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.Det.closed ⟨E, hE, hf, fun qa hqa => (e qa).trans (hs qa hqa)⟩

/-- Determination is preserved along a map of questions that commutes with their definitions:
where the definition of `f q` is that of `q` with the questions it consults mapped by `f`, for the
questions `q` of `S`, and `f` leaves the others alone. -/
theorem Oracle.Det.map (f : Question → Question) (S : Question → Prop)
    (hfix : ∀ q, ¬ S q → f q = q)
    (hcomm : ∀ q, S q → ∀ qa, O.rhsWith qa (f q) = O.rhsWith (qa ∘ f) q)
    {q : Question} {β : Bool} (h : O.Det q β) : S q → O.Det (f q) β := by
  suffices O.Det q β ∧ (S q → O.Det (f q) β) from this.2
  refine Oracle.Det.induct (fun q β => O.Det q β ∧ (S q → O.Det (f q) β)) ?_ h
  rintro q β ⟨E, hE, hf, hs⟩
  refine ⟨Oracle.Det.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩, fun hq => ?_⟩
  have hE' : ∀ r γ, E r γ → O.Det (f r) γ := fun r γ e => by
    by_cases hr : S r
    · exact (hE r γ e).2 hr
    · rw [hfix r hr]; exact (hE r γ e).1
  refine Oracle.Det.closed ⟨fun r' γ => ∃ r, f r = r' ∧ E r γ,
    fun r' γ ⟨r, hr, e⟩ => hr ▸ hE' r γ e,
    fun r' γ γ' ⟨r, hr, e⟩ ⟨r2, hr2, e2⟩ =>
      Oracle.Det.functional _ _ _ (hr ▸ hE' r γ e) (hr2 ▸ hE' r2 γ' e2), fun qa hqa => ?_⟩
  rw [hcomm q hq qa]
  exact hs (qa ∘ f) fun r γ e => hqa (f r) γ ⟨r, rfl, e⟩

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

@[simp] theorem value_fails_with_answer (P : Program) (v : Value) :
    value_fails_with O O.answer P v = value_fails O P v := by
  cases v <;> rfl

@[simp] theorem some_fails_with_answer (P : Program) (env : Env) (es : List Expr) :
    some_fails_with O O.answer P env es = some_fails O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [some_fails_with, some_fails, ih]; rfl

@[simp] theorem all_fail_with_answer (P : Program) (env : Env) (es : List Expr) :
    all_fail_with O O.answer P env es = all_fail O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [all_fail_with, all_fail, ih]; rfl

@[simp] theorem all_ext_equal_with_answer (P : Program) (xs ys : List Value) :
    all_ext_equal_with O O.answer P xs ys = all_ext_equal O P xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x rest ih => cases ys <;> simp only [all_ext_equal_with, all_ext_equal, ih] <;> rfl

theorem have_shapes_with_answer (P : Program) (env : Env) (vs : List Value) (ts : List Ty) :
    have_shapes_with O O.answer P env vs ts = have_shapes O P env vs ts := by
  induction vs generalizing ts with
  | nil => cases ts <;> rfl
  | cons v rest ih => cases ts <;> simp only [have_shapes_with, have_shapes, ih] <;> rfl

theorem all_have_shape_with_answer (P : Program) (env : Env) (vs : List Value) (t : Ty) :
    all_have_shape_with O O.answer P env vs t = all_have_shape O P env vs t := by
  induction vs with
  | nil => rfl
  | cons v rest ih => simp only [all_have_shape_with, all_have_shape, ih]; rfl

theorem bag_has_shape_with_answer (P : Program) (env : Env) (xs : List BagEntry) (t : Ty) :
    bag_has_shape_with O O.answer P env xs t = bag_has_shape O P env xs t := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x; simp only [bag_has_shape_with, bag_has_shape, ih]; rfl

theorem map_has_shape_with_answer (P : Program) (env : Env) (xs : List MapEntry)
    (t u : Ty) : map_has_shape_with O O.answer P env xs t u = map_has_shape O P env xs t u := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x; simp only [map_has_shape_with, map_has_shape, ih]; rfl

theorem with_answer_shapes :
    have_shapes_with O O.answer = have_shapes O ∧ all_have_shape_with O O.answer = all_have_shape O ∧
      bag_has_shape_with O O.answer = bag_has_shape O ∧
      map_has_shape_with O O.answer = map_has_shape O :=
  ⟨by funext; simp [have_shapes_with_answer], by funext; simp [all_have_shape_with_answer],
    by funext; simp [bag_has_shape_with_answer], by funext; simp [map_has_shape_with_answer]⟩

theorem with_answer_eqs :
    value_holds_with O O.answer = value_holds O ∧ all_hold_with O O.answer = all_hold O ∧
      some_holds_with O O.answer = some_holds O ∧ all_ext_equal_with O O.answer = all_ext_equal O :=
  ⟨by funext; simp, by funext; simp, by funext; simp, by funext; simp⟩

theorem with_answer_eqs' :
    value_fails_with O O.answer = value_fails O ∧ some_fails_with O O.answer = some_fails O ∧
      all_fail_with O O.answer = all_fail O :=
  ⟨by funext; simp, by funext; simp, by funext; simp⟩

/-- The definition of a question with the oracle's answers, as `Oracle.Sound` states it. -/
macro "answer_rhs" h:ident : tactic => `(tactic| (
  simp only [Oracle.rhsWith] at $h:ident
  try rw [with_answer_eqs.1] at $h:ident
  try rw [with_answer_eqs.2.1] at $h:ident
  try rw [with_answer_eqs.2.2.1] at $h:ident
  try rw [with_answer_eqs.2.2.2] at $h:ident
  try rw [with_answer_eqs'.1] at $h:ident
  try rw [with_answer_eqs'.2.1] at $h:ident
  try rw [with_answer_eqs'.2.2] at $h:ident
  try rw [with_answer_shapes.1] at $h:ident
  try rw [with_answer_shapes.2.1] at $h:ident
  try rw [with_answer_shapes.2.2.1] at $h:ident
  try rw [with_answer_shapes.2.2.2] at $h:ident))

/-- A sound oracle answers each well-founded question as its definition does. -/
theorem Oracle.Sound.answer (hO : O.Sound) {q : Question} (hq : O.WF q) :
    O.answer q = O.rhsWith O.answer q := by
  cases q <;> simp only [Oracle.rhsWith] <;>
    (try rw [with_answer_eqs.1]) <;> (try rw [with_answer_eqs.2.1]) <;>
    (try rw [with_answer_eqs.2.2.1]) <;> (try rw [with_answer_eqs.2.2.2]) <;>
    (try rw [with_answer_eqs'.1]) <;> (try rw [with_answer_eqs'.2.1]) <;>
    (try rw [with_answer_eqs'.2.2]) <;> (try rw [with_answer_shapes.1]) <;>
    (try rw [with_answer_shapes.2.1]) <;> (try rw [with_answer_shapes.2.2.1]) <;>
    (try rw [with_answer_shapes.2.2.2])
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
    | exact hO.prop_fails _ _ _ hq
    | exact hO.fails _ _ _ hq
    | exact hO.ext_equal _ _ _ hq
    | exact hO.has_shape _ _ _ _ hq
    | exact hO.function_has_shape _ _ _ _ _ hq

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
    prop_fails := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    fails := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    ext_equal := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    has_shape := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    function_has_shape := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e }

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

/-! ## Well-foundedness of particular questions -/

/-- Answers that agree with determination. -/
def Oracle.Consistent (O : Oracle) (qa : Question → Bool) : Prop := ∀ r γ, O.Det r γ → qa r = γ

theorem Oracle.Sound.consistent (hO : O.Sound) : O.Consistent O.answer := fun _ _ h => hO.det h

theorem Oracle.consistent_detAnswer : O.Consistent O.detAnswer :=
  fun _ _ h => Oracle.detAnswer_eq h

/-- A question is well-founded when all answers that agree with determination give its definition
the same value. -/
theorem Oracle.WF.intro {q : Question}
    (h : ∀ qa, O.Consistent qa → O.rhsWith qa q = O.rhsWith O.detAnswer q) : O.WF q :=
  ⟨_, Oracle.Det.step fun qa hqa => h qa hqa⟩

/-- A question whose definition consults no answer is well-founded. -/
theorem Oracle.WF.leaf {q : Question} (h : ∀ qa qa' : Question → Bool,
    O.rhsWith qa q = O.rhsWith qa' q) : O.WF q :=
  Oracle.WF.intro fun qa _ => h qa _

/-- The well-founded question that a well-founded question consults: where changing the answer
of `r` changes the value of the definition of `q`, with answers that agree with determination. -/
theorem Oracle.Det.sub {q : Question} {β : Bool} (h : O.Det q β) {qa : Question → Bool}
    (hqa : O.Consistent qa) {r : Question} {qa' : Question → Bool}
    (hqa' : ∀ r', r' ≠ r → qa' r' = qa r') (hne : O.rhsWith qa' q ≠ O.rhsWith qa q) : O.WF r := by
  obtain ⟨E, hE, _, hs⟩ := h.unfold
  apply Classical.byContradiction
  intro hr
  have hnr : ∀ γ, ¬ E r γ := fun γ e => hr ⟨γ, hE r γ e⟩
  have h1 := hs qa fun r' γ e => hqa r' γ (hE r' γ e)
  have h2 := hs qa' fun r' γ e => by
    have : r' ≠ r := fun e' => hnr γ (e' ▸ e)
    rw [hqa' r' this]; exact hqa r' γ (hE r' γ e)
  exact hne (h2.trans h1.symm)

theorem Oracle.WF.sub {q : Question} (h : O.WF q) {qa : Question → Bool}
    (hqa : O.Consistent qa) {r : Question} {qa' : Question → Bool}
    (hqa' : ∀ r', r' ≠ r → qa' r' = qa r') (hne : O.rhsWith qa' q ≠ O.rhsWith qa q) : O.WF r :=
  let ⟨_, hd⟩ := h; hd.sub hqa hqa' hne

open Classical in
/-- The answers `qa` with the answer of `r` flipped. -/
noncomputable def flipAt (qa : Question → Bool) (r : Question) (r' : Question) : Bool :=
  if r' = r then !qa r else qa r'

theorem flipAt_ne {qa : Question → Bool} {r : Question} : ∀ r', r' ≠ r → flipAt qa r r' = qa r' :=
  fun _ h => by simp [flipAt, h]

@[simp] theorem flipAt_self {qa : Question → Bool} {r : Question} : flipAt qa r r = !qa r := by
  simp [flipAt]

/-- A well-founded question consults well-founded questions: the answer of `r` matters to the
answer of `q`, given the answers of a sound oracle. -/
theorem Oracle.Sound.wf_sub (hO : O.Sound) {q : Question} (h : O.WF q) (r : Question)
    (hne : O.rhsWith (flipAt O.answer r) q ≠ O.rhsWith O.answer q) : O.WF r :=
  h.sub hO.consistent flipAt_ne hne

/-- Answers that agree with determination agree on a well-founded question. -/
theorem Oracle.WF.agree {r : Question} (h : O.WF r) {qa qa' : Question → Bool}
    (hqa : O.Consistent qa) (hqa' : O.Consistent qa') : qa r = qa' r :=
  let ⟨_, hd⟩ := h; (hqa _ _ hd).trans (hqa' _ _ hd).symm

/-- A question whose definition consults only the well-founded questions `ws` is well-founded:
`wf_of [w₁, …]` rewrites the answers of the questions of `w₁ : O.WF r₁`, … -/
macro "wf_of " "[" ws:term,* "]" : tactic => `(tactic|
  exact Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    $[rw [(($ws : Oracle.WF _ _)).agree hqa Oracle.consistent_detAnswer]];*)

/-- Discharges the well-foundedness of a question whose definition consults no answer. -/
macro "wf_leaf" : tactic => `(tactic| exact Oracle.WF.leaf fun _ _ => rfl)

/-- A well-founded question has the answer of a sound oracle as its determined answer. -/
theorem Oracle.Sound.det_answer (hO : O.Sound) {q : Question} (hw : O.WF q) :
    O.Det q (O.answer q) :=
  let ⟨_, hd⟩ := hw; (hO.det hd).symm ▸ hd

theorem Oracle.Sound.det_true (hO : O.Sound) {q : Question} (hw : O.WF q)
    (h : O.answer q = true) : O.Det q true :=
  h ▸ hO.det_answer hw

/-! ## Well-foundedness of typing questions -/

/-- Answers that agree with determination give a determined question its answer. -/
theorem Oracle.Det.agree {r : Question} {β : Bool} (h : O.Det r β) {qa : Question → Bool}
    (hqa : O.Consistent qa) : qa r = β := hqa _ _ h

theorem wf_params_cons {P : Program} {env : Env} {v : Value} {rest : List Value} {x : Id}
    {t : Ty} {ps : List Param} {β : Bool} (h1 : O.Det (.has_type P env v t) β)
    (h2 : β = true → O.WF (.params_have_types P (env_bind env x v) rest ps)) :
    O.WF (.params_have_types P env (v :: rest) (.Param x t :: ps)) :=
  Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [h1.agree hqa, h1.agree Oracle.consistent_detAnswer]
    cases β
    · rfl
    · rw [(h2 rfl).agree hqa Oracle.consistent_detAnswer]

theorem wf_have_types_cons {P : Program} {env : Env} {v : Value} {rest : List Value}
    {t : Ty} {ts : List Ty} {β : Bool} (h1 : O.Det (.has_type P env v t) β)
    (h2 : β = true → O.WF (.have_types P env rest ts)) :
    O.WF (.have_types P env (v :: rest) (t :: ts)) :=
  Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [h1.agree hqa, h1.agree Oracle.consistent_detAnswer]
    cases β
    · rfl
    · rw [(h2 rfl).agree hqa Oracle.consistent_detAnswer]

theorem wf_refinement {P : Program} {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr}
    {β : Bool} (h1 : O.Det (.has_type P env v u) β)
    (h2 : β = true → O.WF (.holds P (env_bind env x v) p)) :
    O.WF (.has_type P env v (.RefinementType x u p)) :=
  Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [h1.agree hqa, h1.agree Oracle.consistent_detAnswer]
    cases β
    · rfl
    · rw [(h2 rfl).agree hqa Oracle.consistent_detAnswer]

/-- The typing of a value of a sort is well-founded where that of its fields and its invariant
are. -/
theorem wf_adt {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {env : Env} {c : Id}
    {tps : List Ty} {vs : List Value} {s : Id} {args : List Ty}
    (h : ∀ c1 s2 fields s3 tparams inv eqf,
      lookup_ctor cs c = .Ok (.Constructor c1 s2 fields) →
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) → s = s2 →
      tps = erase_all (O.resolve_all (env_types env) args) →
      ∃ β, O.Det (.params_have_types (.Program fs cs ss is eq ft)
          (.Env (bind_types tparams args (env_types env)) []) vs fields) β ∧
        (β = true → ∀ f, inv = some f →
          O.WF (.invariant_holds (.Program fs cs ss is eq ft) f args (env_types env)
            (.ADTV c tps vs)))) :
    O.WF (.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args)) :=
  Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    split
    · rename_i c1 s2 fields hc
      split
      · rename_i s3 tparams inv eqf hs
        by_cases hss : s = s2
        · by_cases htp : tps = erase_all (O.resolve_all (env_types env) args)
          · obtain ⟨β, h1, h2⟩ := h c1 s2 fields s3 tparams inv eqf hc hs hss htp
            rw [h1.agree hqa, h1.agree Oracle.consistent_detAnswer]
            cases β
            · simp
            · cases inv with
              | none => rfl
              | some f => simp only []; rw [(h2 rfl f rfl).agree hqa Oracle.consistent_detAnswer]
          · simp [htp]
        · simp [hss]
      · rfl
    · rfl

theorem Oracle.WF.have_types_cons {P : Program} {env : Env} {v : Value} {rest : List Value}
    {t : Ty} {ts : List Ty} (h1 : O.WF (.has_type P env v t))
    (h2 : O.WF (.have_types P env rest ts)) : O.WF (.have_types P env (v :: rest) (t :: ts)) :=
  let ⟨_, d⟩ := h1; wf_have_types_cons d fun _ => h2

theorem Oracle.WF.params_cons {P : Program} {env : Env} {v : Value} {rest : List Value} {x : Id}
    {t : Ty} {ps : List Param} (h1 : O.WF (.has_type P env v t))
    (h2 : O.WF (.params_have_types P (env_bind env x v) rest ps)) :
    O.WF (.params_have_types P env (v :: rest) (.Param x t :: ps)) :=
  let ⟨_, d⟩ := h1; wf_params_cons d fun _ => h2

/-! ## Determined true typings, built from those of their parts -/

theorem Oracle.Det.params_nil {P : Program} {env : Env} :
    O.Det (.params_have_types P env [] []) true := Oracle.Det.leaf fun _ _ => rfl

theorem Oracle.Det.params_cons {P : Program} {env : Env} {v : Value} {rest : List Value}
    {x : Id} {t : Ty} {ps : List Param} (h1 : O.Det (.has_type P env v t) true)
    (h2 : O.Det (.params_have_types P (env_bind env x v) rest ps) true) :
    O.Det (.params_have_types P env (v :: rest) (.Param x t :: ps)) true :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, Bool.and_self]

theorem Oracle.Det.have_types_nil {P : Program} {env : Env} :
    O.Det (.have_types P env [] []) true := Oracle.Det.leaf fun _ _ => rfl

theorem Oracle.Det.have_types_cons {P : Program} {env : Env} {v : Value} {rest : List Value}
    {t : Ty} {ts : List Ty} (h1 : O.Det (.has_type P env v t) true)
    (h2 : O.Det (.have_types P env rest ts) true) :
    O.Det (.have_types P env (v :: rest) (t :: ts)) true :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hqa _ _ h1, hqa _ _ h2, Bool.and_self]

theorem Oracle.Det.bool {P : Program} {env : Env} {b : Bool} :
    O.Det (.has_type P env (.BoolV b) .BooleanType) true := Oracle.Det.leaf fun _ _ => rfl

theorem Oracle.Det.int {P : Program} {env : Env} {n : Int} :
    O.Det (.has_type P env (.IntV n) .IntegerType) true := Oracle.Det.leaf fun _ _ => rfl

theorem Oracle.Det.tparam {P : Program} {env : Env} {v : Value} {x y : Id} {u : Ty}
    {uenv : List TypeBinding} {β : Bool}
    (hl : lookup_type (env_types env) x = some (.TypeBinding y u uenv))
    (h : O.Det (.has_type P (.Env uenv []) v u) β) :
    O.Det (.has_type P env v (.TypeParameter x)) β :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hl, hqa _ _ h]

theorem Oracle.Det.adt {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {env : Env} {c : Id}
    {tps : List Ty} {vs : List Value} {s : Id} {args : List Ty} {c1 s3 : Id}
    {fields : List Param} {tparams : List Id} {inv eqf : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c1 s fields))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf))
    (ht : erase_all (O.resolve_all (env_types env) args) = tps)
    (hp : O.Det (.params_have_types (.Program fs cs ss is eq ft)
      (.Env (bind_types tparams args (env_types env)) []) vs fields) true)
    (hi : ∀ f, inv = some f → O.Det (.invariant_holds (.Program fs cs ss is eq ft) f args
      (env_types env) (.ADTV c tps vs)) true) :
    O.Det (.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args)) true :=
  Oracle.Det.step fun qa hqa => by
    subst ht
    simp only [Oracle.rhsWith, hc, hs, decide_true, Bool.true_and, hqa _ _ hp]
    cases inv with
    | none => rfl
    | some f => simp only [hqa _ _ (hi f rfl)]

/-! ## Determined true shapes, built from those of their parts -/

theorem Oracle.Det.hs_int {P : Program} {env : Env} {n : Int} :
    O.Det (.has_shape P env (.IntV n) .IntegerType) true := Oracle.Det.leaf fun _ _ => rfl

theorem Oracle.Det.hs_bool {P : Program} {env : Env} {b : Bool} :
    O.Det (.has_shape P env (.BoolV b) .BooleanType) true := Oracle.Det.leaf fun _ _ => rfl

/-- Each value has a determined shape of the type at its position. -/
inductive Oracle.DetShapes (O : Oracle) (P : Program) (env : Env) : List Value → List Ty → Prop where
  | nil : O.DetShapes P env [] []
  | cons {v : Value} {t : Ty} {vs : List Value} {ts : List Ty}
      (h : O.Det (.has_shape P env v t) true) (hs : O.DetShapes P env vs ts) :
      O.DetShapes P env (v :: vs) (t :: ts)

theorem have_shapes_with_det {P : Program} {env : Env} {qa : Question → Bool}
    (hqa : ∀ r γ, O.Det r γ → qa r = γ) : ∀ {vs : List Value} {ts : List Ty},
      O.DetShapes P env vs ts →
      have_shapes_with O qa P env vs ts = true
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp only [have_shapes_with, hqa _ _ h, have_shapes_with_det hqa hs, Bool.and_self]

theorem Oracle.Det.hs_ref {P : Program} {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr}
    (h : O.Det (.has_shape P env v u) true) :
    O.Det (.has_shape P env v (.RefinementType x u p)) true :=
  Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ h]

theorem Oracle.Det.hs_tparam {P : Program} {env : Env} {v : Value} {x y : Id} {u : Ty}
    {uenv : List TypeBinding} {β : Bool}
    (hl : lookup_type (env_types env) x = some (.TypeBinding y u uenv))
    (h : O.Det (.has_shape P (.Env uenv []) v u) β) :
    O.Det (.has_shape P env v (.TypeParameter x)) β :=
  Oracle.Det.step fun qa hqa => by
    simp only [Oracle.rhsWith, hl, hqa _ _ h]

theorem Oracle.Det.hs_adt {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {env : Env} {c : Id}
    {tps : List Ty} {vs : List Value} {s : Id} {args : List Ty} {c1 s3 : Id}
    {fields : List Param} {tparams : List Id} {inv eqf : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c1 s fields))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf))
    (ht : erase_all (O.resolve_all (env_types env) args) = tps)
    (hp : O.DetShapes (.Program fs cs ss is eq ft)
      (.Env (bind_types tparams args (env_types env)) []) vs (param_types fields)) :
    O.Det (.has_shape (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args)) true :=
  Oracle.Det.step fun qa hqa => by
    subst ht
    simp only [Oracle.rhsWith, hc, hs, decide_true, Bool.true_and, have_shapes_with_det hqa hp]

/-- Discharges the well-foundedness of the typing of values at types without questions, and of
lists of these. -/
syntax "wf_tys" : tactic
macro_rules
  | `(tactic| wf_tys) => `(tactic| first | wf_leaf | (apply Oracle.WF.have_types_cons <;> wf_tys) | (apply Oracle.WF.params_cons <;> wf_tys))

/-! ## The well-founded questions that a true answer consults -/

theorem Oracle.Sound.wf_sub' (hO : O.Sound) {q : Question} (hw : O.WF q) (r : Question)
    (hne : O.rhsWith (flipAt O.answer r) q ≠ O.answer q) : O.WF r :=
  hO.wf_sub hw r (by rwa [← hO.answer hw])

section Inversion
variable (hO : O.Sound)
include hO

theorem Oracle.Sound.wf_params_head {P : Program} {env : Env} {v : Value} {rest : List Value}
    {x : Id} {t : Ty} {ps : List Param}
    (hw : O.WF (.params_have_types P env (v :: rest) (.Param x t :: ps)))
    (h : O.params_have_types P env (v :: rest) (.Param x t :: ps) = true) :
    O.WF (.has_type P env v t) := by
  have h' := h
  rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])

theorem Oracle.Sound.wf_params_tail {P : Program} {env : Env} {v : Value} {rest : List Value}
    {x : Id} {t : Ty} {ps : List Param}
    (hw : O.WF (.params_have_types P env (v :: rest) (.Param x t :: ps)))
    (h : O.params_have_types P env (v :: rest) (.Param x t :: ps) = true) :
    O.WF (.params_have_types P (env_bind env x v) rest ps) := by
  have h' := h
  rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])

theorem Oracle.Sound.wf_have_types_head {P : Program} {env : Env} {v : Value}
    {rest : List Value} {t : Ty} {ts : List Ty}
    (hw : O.WF (.have_types P env (v :: rest) (t :: ts)))
    (h : O.have_types P env (v :: rest) (t :: ts) = true) : O.WF (.has_type P env v t) := by
  have h' := h
  rw [hO.have_types _ _ _ _ hw, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])

theorem Oracle.Sound.wf_have_types_tail {P : Program} {env : Env} {v : Value}
    {rest : List Value} {t : Ty} {ts : List Ty}
    (hw : O.WF (.have_types P env (v :: rest) (t :: ts)))
    (h : O.have_types P env (v :: rest) (t :: ts) = true) : O.WF (.have_types P env rest ts) := by
  have h' := h
  rw [hO.have_types _ _ _ _ hw, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])

theorem Oracle.Sound.wf_refinement_base {P : Program} {env : Env} {v : Value} {x : Id}
    {u : Ty} {p : Expr} (hw : O.WF (.has_type P env v (.RefinementType x u p)))
    (h : O.has_type P env v (.RefinementType x u p) = true) : O.WF (.has_type P env v u) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])

theorem Oracle.Sound.wf_refinement_holds {P : Program} {env : Env} {v : Value} {x : Id}
    {u : Ty} {p : Expr} (hw : O.WF (.has_type P env v (.RefinementType x u p)))
    (h : O.has_type P env v (.RefinementType x u p) = true) :
    O.WF (.holds P (env_bind env x v) p) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])

theorem Oracle.Sound.wf_adt_params {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {s : Id} {args : List Ty}
    {c1 s2 : Id} {fields : List Param} {s3 : Id} {tparams : List Id} {inv : Option Id}
    {eqf : Option Id}
    (hw : O.WF (.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args)))
    (h : O.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args) = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c1 s2 fields))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf)) :
    O.WF (.params_have_types (.Program fs cs ss is eq ft)
      (.Env (bind_types tparams args (env_types env)) []) vs fields) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [hc, hs, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by
    simp only [Oracle.rhsWith, hc, hs, flipAt, if_pos, Oracle.answer] at h ⊢
    cases inv <;> simp_all)

theorem Oracle.Sound.wf_adt_inv {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
    {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {s : Id} {args : List Ty}
    {c1 s2 : Id} {fields : List Param} {s3 : Id} {tparams : List Id} {f : Id}
    {eqf : Option Id}
    (hw : O.WF (.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args)))
    (h : O.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args) = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c1 s2 fields))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams (some f) eqf)) :
    O.WF (.invariant_holds (.Program fs cs ss is eq ft) f args (env_types env)
      (.ADTV c tps vs)) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [hc, hs, Bool.and_eq_true] at h'
  have hi := h'.2.2
  have hp := h'.2.1
  exact hO.wf_sub' hw _ (by
    simp only [Oracle.rhsWith, hc, hs, flipAt, if_pos, Oracle.answer] at h ⊢
    simp_all)

theorem Oracle.Sound.wf_refinement_holds' {P : Program} {env : Env} {v : Value} {x : Id}
    {u : Ty} {p : Expr} (hw : O.WF (.has_type P env v (.RefinementType x u p)))
    (h : O.has_type P env v u = true) : O.WF (.holds P (env_bind env x v) p) := by
  have e := hO.has_type _ _ _ _ hw
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h, e])

theorem Oracle.Sound.wf_have_types_tail' {P : Program} {env : Env} {v : Value}
    {rest : List Value} {t : Ty} {ts : List Ty}
    (hw : O.WF (.have_types P env (v :: rest) (t :: ts)))
    (h : O.has_type P env v t = true) : O.WF (.have_types P env rest ts) := by
  have e := hO.have_types _ _ _ _ hw
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h, e])

theorem Oracle.Sound.wf_params_tail' {P : Program} {env : Env} {v : Value} {rest : List Value}
    {x : Id} {t : Ty} {ps : List Param}
    (hw : O.WF (.params_have_types P env (v :: rest) (.Param x t :: ps)))
    (h : O.has_type P env v t = true) :
    O.WF (.params_have_types P (env_bind env x v) rest ps) := by
  have e := hO.params_have_types _ _ _ _ hw
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h, e])

theorem Oracle.Sound.wf_function_has_type {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {As : List Ty} {B : Ty}
    (hw : O.WF (.has_type P env (.ClosureV ps body cenv) (.FunctionType As B)))
    (h : O.has_type P env (.ClosureV ps body cenv) (.FunctionType As B) = true) :
    O.WF (.function_has_type P env (.ClosureV ps body cenv) As B) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h])

theorem Oracle.Sound.wf_function_terminates {P : Program} {env : Env} {ps : List Param}
    {body : Expr} {cenv : Env} {As : List Ty} {B : Ty}
    (hw : O.WF (.has_type P env (.ClosureV ps body cenv) (.FunctionType As B)))
    (h : O.has_type P env (.ClosureV ps body cenv) (.FunctionType As B) = true) :
    O.WF (.function_terminates P env (.ClosureV ps body cenv) As) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h])

open Classical in
/-- The typing of the result of a function value applied to arguments of its types is
well-founded, where its typing is. -/
theorem Oracle.Sound.wf_apply_result {P : Program} {env : Env} {f : Value} {As : List Ty}
    {B : Ty} (hw : O.WF (.function_has_type P env f As B))
    (h : O.function_has_type P env f As B = true) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P n f vs = .Ok r) : O.WF (.has_type P env r B) := by
  have e := hO.function_has_type _ _ _ _ _ hw
  have hr : O.has_type P env r B = true := by
    rw [e] at h
    have := of_decide_eq_true h vs n r
    simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at this
    exact this.2.2
  refine hO.wf_sub' hw _ ?_
  simp only [Oracle.rhsWith, Oracle.answer]
  rw [h]
  intro hc
  have := of_decide_eq_true hc vs n r
  simp [flipAt, ha, hvs, hr, Oracle.answer] at this

theorem Oracle.Sound.wf_map_head {P : Program} {env : Env} {k w : Value} {xs : List MapEntry}
    {u t : Ty} (hw : O.WF (.map_has_type P env (.MapEntry k w :: xs) u t))
    (h : O.map_has_type P env (.MapEntry k w :: xs) u t = true) :
    O.WF (.has_type P env k u) ∧ O.WF (.has_type P env w t) := by
  have h' := h
  rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h])⟩

theorem Oracle.Sound.wf_map_tail {P : Program} {env : Env} {k w : Value} {xs : List MapEntry}
    {u t : Ty} (hw : O.WF (.map_has_type P env (.MapEntry k w :: xs) u t))
    (h : O.map_has_type P env (.MapEntry k w :: xs) u t = true) :
    O.WF (.map_has_type P env xs u t) := by
  have h' := h
  rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h])

theorem Oracle.Sound.wf_bag_tail {P : Program} {env : Env} {x : Value} {m : Int}
    {xs : List BagEntry} {t : Ty} (hw : O.WF (.bag_has_type P env (.BagEntry x m :: xs) t))
    (h : O.bag_has_type P env (.BagEntry x m :: xs) t = true) :
    O.WF (.bag_has_type P env xs t) := by
  have h' := h
  rw [hO.bag_has_type _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1.1, h'.1.2, h'.2, h])

/-- A determined true typing of parameters determines that of the first and of the rest. -/
theorem Oracle.Sound.det_params_cons {P : Program} {env : Env} {v : Value} {rest : List Value}
    {x : Id} {t : Ty} {ps : List Param}
    (h : O.Det (.params_have_types P env (v :: rest) (.Param x t :: ps)) true) :
    O.Det (.has_type P env v t) true ∧
      O.Det (.params_have_types P (env_bind env x v) rest ps) true := by
  have hw := h.wf
  have ht : O.params_have_types P env (v :: rest) (.Param x t :: ps) = true := hO.det h
  have h' := ht
  rw [hO.params_have_types _ _ _ _ hw, Bool.and_eq_true] at h'
  exact ⟨hO.det_true (hO.wf_params_head hw ht) h'.1, hO.det_true (hO.wf_params_tail hw ht) h'.2⟩

/-- A determined true typing of values determines that of the first and of the rest. -/
theorem Oracle.Sound.det_have_types_cons {P : Program} {env : Env} {v : Value}
    {rest : List Value} {t : Ty} {ts : List Ty}
    (h : O.Det (.have_types P env (v :: rest) (t :: ts)) true) :
    O.Det (.has_type P env v t) true ∧ O.Det (.have_types P env rest ts) true := by
  have hw := h.wf
  have ht : O.have_types P env (v :: rest) (t :: ts) = true := hO.det h
  have h' := ht
  rw [hO.have_types _ _ _ _ hw, Bool.and_eq_true] at h'
  exact ⟨hO.det_true (hO.wf_have_types_head hw ht) h'.1,
    hO.det_true (hO.wf_have_types_tail hw ht) h'.2⟩

end Inversion

/-! ## Oracles whose true answers are determined

An oracle is sound on the questions whose definition determines their answer, and answers the
others arbitrarily. The checkers that read programs of the input take the typing and the truth of
the input as determined (`TypingWF`): the oracle answers `true` only where the definition of the
question determines that answer. With soundness, its true answers are then exactly the determined
ones, as for the oracle of determined answers (`Oracle.typingWF_detAnswer`). -/

/-- The oracle answers `true` only to well-founded questions. -/
def Oracle.TypingWF (O : Oracle) (_P : Program) : Prop :=
  ∀ q, O.answer q = true → O.WF q

theorem Oracle.TypingWF.wf {P : Program} (hT : O.TypingWF P) {q : Question}
    (h : O.answer q = true) : O.WF q := hT q h

theorem Oracle.TypingWF.has_type {P : Program} (hT : O.TypingWF P) {Q : Program} {env : Env}
    {v : Value} {T : Ty} (h : O.has_type Q env v T = true) : O.WF (.has_type Q env v T) :=
  hT _ h

/-- A true answer of such an oracle is determined. -/
theorem Oracle.TypingWF.det {P : Program} (hT : O.TypingWF P) (hO : O.Sound) {q : Question}
    (h : O.answer q = true) : O.Det q true := hO.det_true (hT q h) h

/-- A question whose definition holds wherever the true answers of such an oracle do is
determined true. -/
theorem Oracle.TypingWF.det_of_rhs {P : Program} (hT : O.TypingWF P) (hO : O.Sound)
    {q : Question} (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa q = true) : O.Det q true :=
  Oracle.Det.step fun qa hqa => h qa fun r hr => hqa _ _ (hT.det hO hr)

/-! ## The definitions of the typing questions consult the answers only positively -/

theorem Oracle.rhs_has_type_mono {qa qa' : Question → Bool} (hm : ∀ r, qa r = true → qa' r = true)
    {P : Program} {env : Env} {v : Value} {t : Ty}
    (h : O.rhsWith qa (.has_type P env v t) = true) : O.rhsWith qa' (.has_type P env v t) = true := by
  cases t <;> simp only [Oracle.rhsWith] at h ⊢ <;> (try exact h) <;> (repeat' split) <;>
    ((try simp only [Bool.and_eq_true, decide_eq_true_eq] at h)
     (try obtain ⟨⟨rfl, rfl⟩, h⟩ := h)
     (try simp_all [Bool.and_eq_true])
     (try (obtain ⟨⟨rfl, rfl⟩, -, h3⟩ := h; exact hm _ h3)))

theorem Oracle.rhs_holds_mono {qa qa' : Question → Bool} (hm : ∀ r, qa r = true → qa' r = true)
    {P : Program} {env : Env} {p : Expr}
    (h : O.rhsWith qa (.holds P env p) = true) : O.rhsWith qa' (.holds P env p) = true := by
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
  obtain ⟨fuel, w, h1, h2⟩ := h
  refine ⟨fuel, w, h1, ?_⟩
  cases w <;> simp_all [value_holds_with]

theorem Oracle.rhs_list_mono {qa qa' : Question → Bool} (hm : ∀ r, qa r = true → qa' r = true)
    {q : Question}
    (hq : (∃ P env vs ts, q = .have_types P env vs ts) ∨ (∃ P env vs ps, q = .params_have_types P env vs ps) ∨
      (∃ P env vs t, q = .all_have_type P env vs t) ∨ (∃ P env xs t, q = .bag_has_type P env xs t) ∨
      (∃ P env xs t u, q = .map_has_type P env xs t u))
    (h : O.rhsWith qa q = true) : O.rhsWith qa' q = true := by
  rcases hq with ⟨P, env, vs, ts, rfl⟩ | ⟨P, env, vs, ts, rfl⟩ | ⟨P, env, vs, ts, rfl⟩ |
    ⟨P, env, vs, ts, rfl⟩ | ⟨P, env, vs, ts, u, rfl⟩ <;>
    simp only [Oracle.rhsWith] at h ⊢ <;> (repeat' split) <;> simp_all [Bool.and_eq_true]
/-- Upward: a question whose definition consults answers only positively, and holds with the
answers of such an oracle, is answered `true`. -/
theorem Oracle.TypingWF.up_pos {P' : Program} (hT : O.TypingWF P') (hO : O.Sound) {q : Question}
    (hmono : ∀ qa qa' : Question → Bool, (∀ r, qa r = true → qa' r = true) →
      O.rhsWith qa q = true → O.rhsWith qa' q = true)
    (h : O.rhsWith O.answer q = true) : O.answer q = true :=
  hO.det (hT.det_of_rhs hO fun qa hqa => hmono _ _ hqa h)

theorem Oracle.TypingWF.has_type_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {v : Value} {t : Ty}
    (h : O.rhsWith O.answer (.has_type P env v t) = true) : O.has_type P env v t = true :=
  hT.up_pos hO (fun _ _ hm => Oracle.rhs_has_type_mono hm) h

theorem Oracle.TypingWF.holds_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {p : Expr}
    (h : O.rhsWith O.answer (.holds P env p) = true) : O.holds P env p = true :=
  hT.up_pos hO (fun _ _ hm => Oracle.rhs_holds_mono hm) h

theorem Oracle.TypingWF.have_types_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {ts : List Ty}
    (h : O.rhsWith O.answer (.have_types P env vs ts) = true) : O.have_types P env vs ts = true :=
  hT.up_pos hO (fun _ _ hm => Oracle.rhs_list_mono hm (.inl ⟨_, _, _, _, rfl⟩)) h

theorem Oracle.TypingWF.params_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {ps : List Param}
    (h : O.rhsWith O.answer (.params_have_types P env vs ps) = true) :
    O.params_have_types P env vs ps = true :=
  hT.up_pos hO (fun _ _ hm => Oracle.rhs_list_mono hm (.inr (.inl ⟨_, _, _, _, rfl⟩))) h

theorem Oracle.TypingWF.all_have_type_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {t : Ty}
    (h : O.rhsWith O.answer (.all_have_type P env vs t) = true) :
    O.all_have_type P env vs t = true :=
  hT.up_pos hO (fun _ _ hm => Oracle.rhs_list_mono hm (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h

theorem Oracle.TypingWF.bag_has_type_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {xs : List BagEntry} {t : Ty}
    (h : O.rhsWith O.answer (.bag_has_type P env xs t) = true) :
    O.bag_has_type P env xs t = true :=
  hT.up_pos hO (fun _ _ hm =>
    Oracle.rhs_list_mono hm (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))))) h

theorem Oracle.TypingWF.map_has_type_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {xs : List MapEntry} {t u : Ty}
    (h : O.rhsWith O.answer (.map_has_type P env xs t u) = true) :
    O.map_has_type P env xs t u = true :=
  hT.up_pos hO (fun _ _ hm =>
    Oracle.rhs_list_mono hm (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩))))) h

/-- Proves a typing question `true` from its definition, with the answers of the oracle: the
upward counterpart of rewriting with the equation of `Oracle.Sound`, which needs no
well-foundedness, the definitions of typing consulting the answers only positively. -/
macro "up_typing" : tactic => `(tactic| (
  first
  | refine Oracle.TypingWF.has_type_up (by assumption) (by assumption) ?_
  | refine Oracle.TypingWF.holds_up (by assumption) (by assumption) ?_
  | refine Oracle.TypingWF.have_types_up (by assumption) (by assumption) ?_
  | refine Oracle.TypingWF.params_up (by assumption) (by assumption) ?_
  | refine Oracle.TypingWF.all_have_type_up (by assumption) (by assumption) ?_
  | refine Oracle.TypingWF.bag_has_type_up (by assumption) (by assumption) ?_
  | refine Oracle.TypingWF.map_has_type_up (by assumption) (by assumption) ?_
  simp only [Oracle.rhsWith, Oracle.answer, value_holds_with_answer]))

/-- Upward: a params typing whose definition holds wherever the true answers do is true. -/
theorem Oracle.TypingWF.up_params {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {ps : List Param}
    (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa (.params_have_types P env vs ps) = true) :
    O.params_have_types P env vs ps = true := hO.det (hT.det_of_rhs hO h)

/-- Upward: a typing whose definition holds wherever the true answers do is true. -/
theorem Oracle.TypingWF.up_has_type {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {v : Value} {T : Ty}
    (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa (.has_type P env v T) = true) :
    O.has_type P env v T = true := hO.det (hT.det_of_rhs hO h)

theorem Oracle.TypingWF.det_has_type {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {v : Value} {T : Ty} (h : O.has_type P env v T = true) :
    O.Det (.has_type P env v T) true := hT.det hO h

theorem Oracle.TypingWF.det_have_types {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {Ts : List Ty}
    (h : O.have_types P env vs Ts = true) : O.Det (.have_types P env vs Ts) true := hT.det hO h

theorem Oracle.TypingWF.det_params {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {ps : List Param}
    (h : O.params_have_types P env vs ps = true) : O.Det (.params_have_types P env vs ps) true :=
  hT.det hO h

theorem Oracle.Sound.has_type_of_det (hO : O.Sound) {P : Program} {env : Env} {v : Value} {T : Ty}
    {β : Bool} (h : O.Det (.has_type P env v T) β) : O.has_type P env v T = β := hO.det h

theorem Oracle.Sound.have_types_of_det (hO : O.Sound) {P : Program} {env : Env}
    {vs : List Value} {Ts : List Ty} {β : Bool} (h : O.Det (.have_types P env vs Ts) β) :
    O.have_types P env vs Ts = β := hO.det h

theorem Oracle.Sound.params_of_det (hO : O.Sound) {P : Program} {env : Env}
    {vs : List Value} {ps : List Param} {β : Bool} (h : O.Det (.params_have_types P env vs ps) β) :
    O.params_have_types P env vs ps = β := hO.det h

theorem Oracle.TypingWF.up_have_types {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {Ts : List Ty}
    (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa (.have_types P env vs Ts) = true) :
    O.have_types P env vs Ts = true := hO.det (hT.det_of_rhs hO h)

theorem Oracle.TypingWF.up_all_have_type {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {vs : List Value} {t : Ty}
    (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa (.all_have_type P env vs t) = true) :
    O.all_have_type P env vs t = true := hO.det (hT.det_of_rhs hO h)

theorem Oracle.TypingWF.up_map_has_type {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {es : List MapEntry} {t u : Ty}
    (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa (.map_has_type P env es t u) = true) :
    O.map_has_type P env es t u = true := hO.det (hT.det_of_rhs hO h)

theorem Oracle.TypingWF.up_holds {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {p : Expr}
    (h : ∀ qa : Question → Bool, (∀ r, O.answer r = true → qa r = true) →
      O.rhsWith qa (.holds P env p) = true) :
    O.holds P env p = true := hO.det (hT.det_of_rhs hO h)

/-- A predicate that evaluates to `true` holds. -/
theorem Oracle.Sound.holds_of_eval_true (hO : O.Sound) {P : Program} {env : Env} {p : Expr}
    {fuel} (h : eval O P fuel env p = .Ok (.BoolV true)) : O.holds P env p = true :=
  show O.answer (.holds P env p) = true from
  hO.det (Oracle.Det.leaf (q := .holds P env p) (β := true) fun qa _ => by
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    exact ⟨fuel, .BoolV true, by simp [h, value_holds_with]⟩)

theorem Oracle.Sound.int_typed (hO : O.Sound) {P : Program} {env : Env} {i : Int} :
    O.has_type P env (.IntV i) .IntegerType = true := hO.has_type_of_det Oracle.Det.int

theorem Oracle.Sound.bool_typed (hO : O.Sound) {P : Program} {env : Env} {b : Bool} :
    O.has_type P env (.BoolV b) .BooleanType = true := hO.has_type_of_det Oracle.Det.bool

theorem Oracle.TypingWF.have_types_cons_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {v : Value} {rest : List Value} {t : Ty} {ts : List Ty}
    (h1 : O.has_type P env v t = true) (h2 : O.have_types P env rest ts = true) :
    O.have_types P env (v :: rest) (t :: ts) = true :=
  hO.have_types_of_det (Oracle.Det.have_types_cons (hT.det hO h1) (hT.det hO h2))

theorem Oracle.TypingWF.params_cons_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h1 : O.has_type P env v t = true)
    (h2 : O.params_have_types P (env_bind env x v) rest ps = true) :
    O.params_have_types P env (v :: rest) (.Param x t :: ps) = true :=
  hO.params_of_det (Oracle.Det.params_cons (hT.det hO h1) (hT.det hO h2))

theorem Oracle.TypingWF.refinement_up {P' : Program} (hT : O.TypingWF P') (hO : O.Sound)
    {P : Program} {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr}
    (h1 : O.has_type P env v u = true) (h2 : O.holds P (env_bind env x v) p = true) :
    O.has_type P env v (.RefinementType x u p) = true :=
  hT.up_has_type hO fun qa hqa => by
    simp only [Oracle.rhsWith, hqa (.has_type _ _ _ _) h1, hqa (.holds _ _ _) h2, Bool.and_self]

/-- The oracle of determined answers answers `true` only where the answer is determined. -/
theorem Oracle.typingWF_detAnswer (P : Program) :
    (O.withAnswers O.detAnswer).TypingWF P := by
  intro q h
  simp only [Oracle.WF, Oracle.det_withAnswers]
  have hq : O.detAnswer q = true := by cases q <;> exact h
  unfold Oracle.detAnswer at hq
  split at hq
  · next h' => exact h'
  · cases hq

macro "twf" : tactic => `(tactic| first | wf_leaf | (apply Oracle.TypingWF.wf (by assumption); assumption))

end Inox.Semantics
