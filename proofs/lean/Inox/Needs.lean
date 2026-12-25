/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ApplyTyping
public import Inox.SortTyping
import all Inox.Semantics

@[expose] public section


/-!
# Induction on the questions that a true answer needs

A question determined to hold needs others to hold: the typing of a function that of its values, and the
typing of a value of a datatype that of its fields. Determination is a least fixpoint, so there is an
induction on these (`needs_induct`), also where they are about values that aren't parts of one another, as
the values of a function that a datatype holds aren't parts of the datatype.
-/

namespace Inox.Encoded
open Inox.Semantics

variable {O : Oracle}

/-- The definition of `q` holds only if `r` does, whatever the answers to the questions equivalent to `r` are
and with some answers to the others that agree with determination. -/
def Needs (O : Oracle) (q r : Question) : Prop :=
  ∃ qa, O.ConsistentC qa ∧ ∀ qa', Respecting QEquiv.SQ qa' →
    (∀ q', ¬QEquiv.SQ r q' → qa' q' = qa q') → O.rhsWith qa' q = true → qa' r = true

/-- The questions that `q` needs, and those that these need. -/
inductive NeedsAll (O : Oracle) : Question → Question → Prop where
  | one {q r : Question} (h : Needs O q r) : NeedsAll O q r
  | head {q r r' : Question} (h : Needs O q r) (hr : NeedsAll O r r') : NeedsAll O q r'

theorem NeedsAll.tail {q r r' : Question} (h : NeedsAll O q r) (hr : Needs O r r') : NeedsAll O q r' := by
  induction h with
  | one h => exact .head h (.one hr)
  | head h _ ih => exact .head h (ih hr)

/-- A property of the questions determined to hold, by that of those that they need. -/
theorem needs_induct (hT : O.Answered) {X : Question → Prop}
    (hX : ∀ q, O.DetC QEquiv.SQ q true → (∀ r, NeedsAll O q r → X r) → X q) {q : Question}
    (h : O.DetC QEquiv.SQ q true) : X q := by
  have hS := QEquiv.sq_equivalence
  let Y : Question → Prop := fun q => X q ∧ ∀ r, NeedsAll O q r → X r
  have key : O.DetC QEquiv.SQ q true ∧ (true = true → ∀ q', QEquiv.SQ q q' → Y q') := by
    refine Oracle.DetC.induct
      (fun q β => O.DetC QEquiv.SQ q β ∧ (β = true → ∀ q', QEquiv.SQ q q' → Y q')) ?_ h
    rintro q β ⟨E, hE, hf, hs⟩
    have hd : O.DetC QEquiv.SQ q β := .closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
    refine ⟨hd, ?_⟩
    rintro rfl q' hq
    -- what the question needs is of the step
    have need : ∀ r, Needs O q' r → Y r := by
      rintro r ⟨qa, hqa, hk⟩
      refine Classical.byContradiction fun hn => ?_
      classical
      let qa' : Question → Bool := fun q' => if QEquiv.SQ r q' then false else qa q'
      have hr : Respecting QEquiv.SQ qa' := fun q1 q2 h12 => by
        have e : QEquiv.SQ r q1 ↔ QEquiv.SQ r q2 :=
          ⟨fun h1 => hS.trans h1 h12, fun h2 => hS.trans h2 (hS.symm h12)⟩
        by_cases h1 : QEquiv.SQ r q1
        · simp only [qa', h1, e.1 h1, ite_true]
        · simp only [qa', h1, (iff_false_left h1).1 e, ite_false]
          exact hqa.1 q1 q2 h12
      have he : ∀ r1 γ, E r1 γ → qa' r1 = γ := fun r1 γ e => by
        by_cases h1 : QEquiv.SQ r r1
        · simp only [qa', h1, ite_true]
          cases γ
          · rfl
          · exact absurd ((hE r1 true e).2 rfl r (hS.symm h1)) hn
        · simp only [qa', h1, ite_false]
          exact hqa.2 r1 γ (hE r1 γ e).1
      have := hk qa' hr (fun q' h => by simp only [qa', h, ite_false])
        ((hT.rhs_sq q q' qa' hq hr).symm.trans (hs qa' hr he))
      simp [qa', hS.refl r] at this
    have all : ∀ r, NeedsAll O q' r → X r := fun r hr => by
      cases hr with
      | one h => exact (need r h).1
      | head h h2 => exact (need _ h).2 r h2
    exact ⟨hX q' (hd.inv hT.rhs_sq hq) all, all⟩
  exact (key.2 rfl q (hS.refl q)).1

/-- What needs a question needs those that are equivalent to it. -/
theorem Needs.sq {q r r' : Question} (h : Needs O q r) (hr : QEquiv.SQ r r') : Needs O q r' := by
  obtain ⟨qa, hqa, hk⟩ := h
  exact ⟨qa, hqa, fun qa' hR hag h => (hR _ _ hr).symm.trans (hk qa' hR (fun q' hn => hag q' fun h' =>
    hn (QEquiv.sq_equivalence.trans hr h')) h)⟩

theorem NeedsAll.sq {q r r' : Question} (h : NeedsAll O q r) (hr : QEquiv.SQ r r') : NeedsAll O q r' := by
  induction h with
  | one h => exact .one (h.sq hr)
  | head h _ ih => exact .head h (ih hr)

/-- Questions among which are those that they need, and those equivalent to them. -/
structure NeedsClosed (O : Oracle) (Z : Question → Prop) : Prop where
  needs : ∀ {q r}, Z q → Needs O q r → Z r
  sq : ∀ {q r}, Z q → QEquiv.SQ q r → Z r

theorem NeedsClosed.true : NeedsClosed O fun _ => True := ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- The question itself, up to equivalence, and those that it needs. -/
theorem NeedsClosed.all (q : Question) : NeedsClosed O (NeedsAll O q) := ⟨.tail, .sq⟩

/-- A question whose definition reads that of another as a conjunct needs it. -/
theorem Needs.of_rhs (hT : O.Answered) {q r : Question}
    (h : ∀ qa' : Question → Bool, O.rhsWith qa' q = true → qa' r = true) : Needs O q r :=
  ⟨O.answer, hT.consistentC, fun qa' _ _ => h qa'⟩

section
variable (hT : O.Answered) {Q : Program} {env : Env}
include hT

/-- The typing of a value at a refinement needs that at the type that it refines. -/
theorem needs_refine {v : Value} {x : Id} {t : Ty} {p : Expr} :
    Needs O (.has_type Q env v (.RefinementType x t p)) (.has_type Q env v t) :=
  .of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact h.1

theorem needs_params_head {v : Value} {vs : List Value} {x : Id} {t : Ty} {ps : List Param} :
    Needs O (.params_have_types Q env (v :: vs) (.Param x t :: ps)) (.has_type Q env v t) :=
  .of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact h.1

theorem needs_params_tail {v : Value} {vs : List Value} {x : Id} {t : Ty} {ps : List Param} :
    Needs O (.params_have_types Q env (v :: vs) (.Param x t :: ps))
      (.params_have_types Q (env_bind env x v) vs ps) :=
  .of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact h.2

theorem needs_tuple {vs : List Value} {ts : List Ty} :
    Needs O (.has_type Q env (.TupleV vs) (.TupleType ts)) (.have_types Q env vs ts) :=
  .of_rhs hT fun qa' h => by simpa only [Oracle.rhsWith] using h

theorem needs_head {v : Value} {vs : List Value} {t : Ty} {ts : List Ty} :
    Needs O (.have_types Q env (v :: vs) (t :: ts)) (.has_type Q env v t) :=
  .of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact h.1

theorem needs_tail {v : Value} {vs : List Value} {t : Ty} {ts : List Ty} :
    Needs O (.have_types Q env (v :: vs) (t :: ts)) (.have_types Q env vs ts) :=
  .of_rhs hT fun qa' h => by
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact h.2

/-- The typing of a value of a datatype needs that of its fields. -/
theorem needs_adt {s c : Id} {args tys : List Ty} {tps : List Id} {I : Option Id}
    {ps : List Param} {vs : List Value} (hs : SortDef Q s tps I) (hc : CtorDef Q c s ps) :
    Needs O (.has_type Q (.Env [] []) (.ADTV c tys vs) (.ADTType s args))
      (.params_have_types Q (.Env (bind_types tps args []) []) vs ps) :=
  .of_rhs hT fun qa' h => by
    rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
    obtain ⟨s3, eqf, hss⟩ := hs
    obtain ⟨c1, hcc⟩ := hc
    simp only [Oracle.rhsWith, hss, hcc, env_types, Bool.and_eq_true] at h
    exact h.2.1

/-- The typing of a function needs that of its values. -/
theorem needs_fn {f : Value} {ts : List Ty} {u : Ty} :
    Needs O (.has_type Q env f (.FunctionType ts u)) (.function_has_type Q env f ts u) :=
  .of_rhs hT fun qa' h => by
    cases f <;> simp only [Oracle.rhsWith, Bool.and_eq_true, Bool.false_eq_true] at h
    exact h.1.2

omit hT in
/-- The typing of a value is equivalent only to such questions. -/
theorem sq_has_type {q q' : Question} (h : QEquiv.SQ q q') :
    (∃ Q env v t, q = .has_type Q env v t) ↔ ∃ Q env v t, q' = .has_type Q env v t := by
  rcases h with rfl | h
  · rfl
  induction h with
  | step h => cases h <;> simp
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The typing of the values of a function needs that of its value at arguments of its types, with any
answers that agree with determination. -/
theorem needs_result (hO : O.Sound) {f : Value} {ts : List Ty} {u : Ty} {qa : Question → Bool} (hqa : O.ConsistentC qa)
    {vs : List Value} {n : Int} {r : Value} (ha : apply_with O qa Q true n f vs = .Ok r)
    (hv : O.have_types Q env vs ts = true) :
    Needs O (.function_has_type Q env f ts u) (.has_type Q env r u) := by
  refine ⟨qa, hqa, fun qa' _ hag h => ?_⟩
  have hn : ∀ a, a.IsAsm → ¬QEquiv.SQ (.has_type Q env r u) a := fun a ha h =>
    absurd ((sq_isAsm h).2 ha) (by simp [Question.IsAsm])
  have ha' : apply_with O qa' Q true n f vs = .Ok r := by
    rw [apply_with_congr' (qa' := qa) (fun _ =>
      ⟨fun P e p => hag _ (hn _ (by simp [Question.IsAsm])),
        fun P e p => hag _ (hn _ (by simp [Question.IsAsm]))⟩)]
    exact ha
  simp only [Oracle.rhsWith, decide_eq_true_eq] at h
  have h := h vs n r
  have e : qa' (.have_types Q env vs ts) = true := by
    rw [hag _ fun h => by simpa using (sq_has_type h).1 ⟨_, _, _, _, rfl⟩]
    exact hqa.2 _ _ (hT.det_have_types hO hv)
  simp only [ha', e, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

end

end Inox.Encoded
