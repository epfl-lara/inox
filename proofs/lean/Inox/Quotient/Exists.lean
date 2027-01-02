/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EquivSymm
public import Inox.Intended
public import Inox.Quotient.Disciplined
import all Inox.Semantics

@[expose] public section


/-!
# Oracles whose function values obey the discipline

`ReadDiscipline` asks that the function values that the oracle admits obey the discipline of a
program with quotients. The discipline reads the oracle: the types of representations and the truth
of assumptions are answers. `disciplinedAnswers` is a choice of the closures to admit that doesn't
hang on itself: those that obey the discipline whatever closures the oracle admits, as do all the
closures equivalent to them. The oracle that admits them has the properties that the theorems take
of theirs, and its function values obey the discipline, for every program and rules
(`exists_disciplined`).

It may admit fewer closures than obey its own discipline. It admits exactly these where the
discipline doesn't hang on the closures that the oracle admits, and treats equivalent closures alike
(`disciplinedAnswers_iff`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv

/-- A program other than `P`. -/
def otherProgram : Program → Program
  | .Program fs cs ss is fe _ => .Program (.FunDef "" [] [] [] .UnitType .UnitLiteral :: fs) cs ss is fe
      .PartialFunctions

theorem otherProgram_ne (P : Program) : otherProgram P ≠ P := by
  obtain ⟨fs, cs, ss, is, fe, ft⟩ := P
  intro h
  simp only [otherProgram, Program.Program.injEq] at h
  have := congrArg List.length h.1
  simp at this

/-- The answers `a` admit equivalent closures alike, and all closures in a program other than `P`,
which the theorems on typing ask of some program. -/
structure Admission (P : Program) (a : Program → Ty → Value → Bool) : Prop where
  closed : EquivClosed a
  other : ∀ T v, a (otherProgram P) T v = true

theorem Admission.typingWF {P : Program} {a : Program → Ty → Value → Bool} (h : Admission P a) :
    (admitting a).TypingWF (otherProgram P) := (admitting_typingWF h.closed h.other).toTypingWF

theorem Admission.sound {P : Program} {a : Program → Ty → Value → Bool} (h : Admission P a) :
    (admitting a).Sound := admitting_sound h.closed

/-- The oracle that admits the closures of `a` answers alike on equivalent values. -/
theorem Admission.respects {P : Program} {a : Program → Ty → Value → Bool} (h : Admission P a) :
    (admitting a).Respects :=
  admitting_respects h.closed

section
variable (E : Bool → Id → Bool) (D : Oracle → Rules) (P : Program)
  (Rep : Oracle → Id → List Ty → Value → Prop)
  (Te : Oracle → List TypeBinding → List TypeBinding → Prop)

/-- The discipline of the oracle that admits the closures of `a`. -/
def DisciplinedWith (a : Program → Ty → Value → Bool) (T : Ty) (v : Value) : Prop :=
  Disciplined E (D (admitting a)) (admitting a) P (Rep (admitting a)) (Te (admitting a)) T v

open Classical in
/-- In `P`, the closures that obey the discipline whatever closures the oracle admits, as do those
equivalent to them, by a chain of equivalences. In other programs, all closures. -/
noncomputable def disciplinedAnswers (P' : Program) (T : Ty) (v : Value) : Bool :=
  decide (P' = P → ∀ a, Admission P a → ∀ w, (∃ vs, equiv_chain v vs w = true) →
    DisciplinedWith E D P Rep Te a T w)

theorem disciplinedAnswers_closed : EquivClosed (disciplinedAnswers E D P Rep Te) := by
  intro P' T v w h
  have e : ∀ u, (∃ vs, equiv_chain v vs u = true) ↔ ∃ vs, equiv_chain w vs u = true :=
    fun u => equiv_chain_class h u
  refine decide_eq_decide.2 ⟨fun H hP a ha u hu => H hP a ha u ((e u).2 hu),
    fun H hP a ha u hu => H hP a ha u ((e u).1 hu)⟩

theorem disciplinedAnswers_ok : Admission P (disciplinedAnswers E D P Rep Te) where
  closed := disciplinedAnswers_closed E D P Rep Te
  other T v := by simp [disciplinedAnswers, otherProgram_ne]

/-- The oracle that admits the closures of `disciplinedAnswers`. -/
noncomputable def disciplinedOracle : Oracle := admitting (disciplinedAnswers E D P Rep Te)

theorem disciplinedOracle_typingWF : (disciplinedOracle E D P Rep Te).TypingWF (otherProgram P) :=
  (disciplinedAnswers_ok E D P Rep Te).typingWF

theorem disciplinedOracle_sound : (disciplinedOracle E D P Rep Te).Sound :=
  (disciplinedAnswers_ok E D P Rep Te).sound

theorem disciplinedOracle_respects : (disciplinedOracle E D P Rep Te).Respects :=
  (disciplinedAnswers_ok E D P Rep Te).respects

/-- The closures that the oracle admits in `P` obey the discipline of the oracle. -/
theorem disciplinedOracle_admits {T : Ty} {v : Value}
    (h : (disciplinedOracle E D P Rep Te).admits P T v = true) :
    Disciplined E (D (disciplinedOracle E D P Rep Te)) (disciplinedOracle E D P Rep Te) P
      (Rep (disciplinedOracle E D P Rep Te)) (Te (disciplinedOracle E D P Rep Te)) T v := by
  rw [disciplinedOracle, admitting_admits] at h
  simp only [disciplinedAnswers, decide_eq_true_eq] at h
  exact h trivial _ (disciplinedAnswers_ok E D P Rep Te) v ⟨[], by simp [equiv_chain, Equivalent.eqv_refl]⟩

/-- For every program and every rules, some oracle with the properties that the theorems ask has
function values that obey the discipline. -/
theorem exists_disciplined (hr : ∀ O tys, Te O tys tys) : ∃ O : Oracle, O.Sound ∧
    (∃ P', O.TypingWF P') ∧ O.Respects ∧ ReadDiscipline E (D O) O P (Rep O) (Te O) :=
  ⟨disciplinedOracle E D P Rep Te, disciplinedOracle_sound E D P Rep Te,
    ⟨_, disciplinedOracle_typingWF E D P Rep Te⟩, disciplinedOracle_respects E D P Rep Te, discipline_of_disciplined (hr _)
      fun _ _ _ h => disciplinedOracle_admits E D P Rep Te h⟩

/-- Where the discipline doesn't hang on the closures that the oracle admits, and treats equivalent
closures alike, the oracle admits exactly those that obey its discipline. -/
theorem disciplinedAnswers_iff {T : Ty}
    (hi : ∀ a a', Admission P a → Admission P a' → ∀ v,
      DisciplinedWith E D P Rep Te a T v → DisciplinedWith E D P Rep Te a' T v)
    (hq : ∀ a, Admission P a → ∀ v w, equiv_value v w = true →
      DisciplinedWith E D P Rep Te a T v → DisciplinedWith E D P Rep Te a T w) (v : Value) :
    (disciplinedOracle E D P Rep Te).admits P T v = true ↔
      Disciplined E (D (disciplinedOracle E D P Rep Te)) (disciplinedOracle E D P Rep Te) P
        (Rep (disciplinedOracle E D P Rep Te)) (Te (disciplinedOracle E D P Rep Te)) T v := by
  refine ⟨disciplinedOracle_admits E D P Rep Te, fun h => ?_⟩
  rw [disciplinedOracle, admitting_admits]
  simp only [disciplinedAnswers, decide_eq_true_eq]
  refine fun _ a ha w ⟨vs, hw⟩ => hi _ a (disciplinedAnswers_ok E D P Rep Te) ha w ?_
  have step : ∀ v w, (equiv_value v w || equiv_value w v) = true →
      DisciplinedWith E D P Rep Te (disciplinedAnswers E D P Rep Te) T v →
        DisciplinedWith E D P Rep Te (disciplinedAnswers E D P Rep Te) T w := fun v w e =>
    hq _ (disciplinedAnswers_ok E D P Rep Te) v w
      ((Bool.or_eq_true _ _ ▸ e : _ ∨ _).elim id Equivalent.eqv_symm)
  induction vs generalizing v with
  | nil => exact step v w hw h
  | cons u rest ih =>
    simp only [equiv_chain, Bool.and_eq_true] at hw
    exact ih u (step v u hw.1 h) ⟨rest, hw.2⟩ hw.2

end

end Inox.Quotient
