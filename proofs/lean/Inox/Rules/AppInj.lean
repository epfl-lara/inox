/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.LamUnfold
import Inox.ClassCodes
import Inox.FEquivalent

/-!
# Function values with the same code apply alike, for the coding by classes

With the coding of function values by the classes of equivalent values (`FunCodes.classes`), two
function values of a type with the same code are closures of one class, and `fapply` gives
results of one class to them, at the same fuel (`Inox.FEquivalent.fapply_same`), which are the
same value of Logos. That is the hypothesis `AppInj` of the rule `Unfold` of lambda
applications, where the graph answers equivalent arguments with equivalent results and the oracle
decides equivalent questions alike (`FRespects`).
-/

set_option linter.unusedVariables false

namespace Inox.Rules

open Inox.Semantics
open Inox.Bridge
open Inox.FEquivalent

variable [FunTyping]

/-- **AppInj, for the coding by classes.** Function values with the same code have results that
are the same values of Logos. -/
theorem appInj_classes {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    (h : FRespects G O P) (s : Sig) : @AppInj _ FunCodes.classes G O P D s := by
  intro T f g _ hf hg htr vs a ⟨n, hn⟩
  cases f
  case ClosureV ps b env =>
    cases T <;> try (simp [HasV] at hf; done)
    cases g <;> try (simp [HasV] at hg; done)
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at htr
    obtain ⟨a', ha', hs⟩ := (fapply_same h (funCode_eq_iff.1 htr)).1 n vs a hn
    exact ⟨n, a', ha', (trV_same D hs).symm⟩
  all_goals (simp [fapplyA] at hn)

end Inox.Rules
