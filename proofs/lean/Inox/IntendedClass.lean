/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QEquiv
import all Inox.Semantics

@[expose] public section


/-!
# The oracle of the semantics answers as the semantics defines

The oracle of the semantics (`Oracle.intended`) answers each question as determination by answers
that answer equivalent questions alike determines it (`Oracle.detCAnswer`). Equivalent questions
have the same definitions under such answers (`QEquiv.rhs_sq`), so these answers answer
equivalent questions alike and answer each question that they determine as its definition does:
the oracle has the properties that the theorems about certificates take of theirs
(`Oracle.intended_sound`, `Oracle.intended_respects`, `Oracle.intended_typingWF`).
-/

namespace Inox.Semantics

open Inox.QEquiv

/-- Equivalent questions have the same definitions under answers that answer them alike. -/
theorem Oracle.base_rhs_sq : ∀ q q' qa, SQ q q' → Respecting SQ qa →
    Oracle.base.rhsWith qa q = Oracle.base.rhsWith qa q' :=
  rhs_sq Oracle.base_soundRest Oracle.base_respects

theorem Oracle.intended_answer :
    Oracle.intended.answer = Oracle.base.detCAnswer SQ := by
  rw [Oracle.intended, Oracle.answer_withAnswers]

/-- The oracle of the semantics admits every closure. -/
theorem Oracle.intended_admits (P : Program) : Oracle.intended.AdmitsAll P := fun _ _ => by
  simp [Oracle.intended, Oracle.withAnswers, Oracle.base, Intended.mkOracle]

/-- The oracle of the semantics answers equivalent questions alike, as determination by answers
that do so determines, and `true` only where that determines `true`. -/
theorem Oracle.intended_typingWF (P : Program) : Oracle.intended.TypingWF P where
  admits_iff := Oracle.admits_iff_of_all (Oracle.intended_admits P)
  rhs_sq := by rw [Oracle.intended, Oracle.rhsWith_withAnswers]; exact Oracle.base_rhs_sq
  respecting := by
    rw [Oracle.intended_answer]
    exact Oracle.detCAnswer_respecting sq_equivalence Oracle.base_rhs_sq
  detC := by
    rw [Oracle.intended_answer, Oracle.intended, Oracle.detC_withAnswers]
    exact fun _ _ h => Oracle.detCAnswer_eq sq_equivalence Oracle.base_rhs_sq h
  true_detC q _ h := by
    rw [Oracle.intended_answer] at h
    rw [Oracle.intended, Oracle.detC_withAnswers]
    unfold Oracle.detCAnswer at h
    split at h
    · next he => exact h ▸ he.choose_spec
    · cases h

/-- The oracle of the semantics answers as the semantics defines. -/
theorem Oracle.intended_sound : Oracle.intended.Sound :=
  (Oracle.intended_typingWF (.Program [] [] [] [] .NoFunctionEquality .TotalFunctions)).toSound
    (Oracle.soundRest_withAnswers Oracle.base_soundRest _)

/-- The oracle of the semantics decides the assumptions of equivalent propositions alike: they
are equivalent questions. -/
theorem Oracle.intended_respects_assumption : ∀ P env p env2 q,
    respects_assumption Oracle.intended P env p env2 q = true := by
  intro P env p env2 q
  have hr := (Oracle.intended_typingWF P).respecting
  simp only [respects_assumption, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases hpq : equiv_value (.PropV p env) (.PropV q env2) = true
  · exact .inr ⟨hr (.assumption_holds P env p) (.assumption_holds P env2 q)
        (.inr (.step (.assumption_holds hpq))),
      hr (.assumption_fails P env p) (.assumption_fails P env2 q)
        (.inr (.step (.assumption_fails hpq)))⟩
  · left; simpa using hpq

/-- The oracle of the semantics answers alike on equivalent values. -/
theorem Oracle.intended_respects : Oracle.intended.Respects :=
  ⟨Oracle.base_respects.value_eq, Oracle.base_respects.set_contains, Oracle.base_respects.subset,
    Oracle.base_respects.bag_get, Oracle.base_respects.map_get, Oracle.base_respects.resolve,
    Oracle.base_respects.resolve_all, Oracle.intended_respects_assumption,
    fun _ _ _ _ => by simp [respects_admits, Oracle.intended, Oracle.withAnswers, Oracle.base, Intended.mkOracle]⟩

/-- An oracle has the three properties that the theorems take of theirs. -/
theorem Oracle.exists_sound_respects :
    ∃ O : Oracle, O.Sound ∧ O.Respects ∧ ∀ P, O.TypingWF P :=
  ⟨_, Oracle.intended_sound, Oracle.intended_respects, Oracle.intended_typingWF⟩

/-- A sound oracle that admits the closures that the oracle of the semantics admits, and lists the
same lambdas of programs, gives each well-founded question the answer of the oracle of the semantics. -/
theorem Oracle.Sound.answer_intended {O : Oracle} (hO : O.Sound)
    (ha : O.admits = Oracle.base.admits) (hl : O.lambdas = Oracle.base.lambdas) {q : Question}
    (hq : O.WF q) : O.answer q = Oracle.intended.answer q := by
  have e : O.rhsWith = Oracle.intended.rhsWith := by
    rw [hO.toSoundRest.eq_base ha hl, Oracle.intended, Oracle.rhsWith_withAnswers,
      Oracle.rhsWith_withAnswers]
  exact hO.unique Oracle.intended_sound e.symm hq

end Inox.Semantics
