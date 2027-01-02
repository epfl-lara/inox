/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnApply
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.AdmissibleIff
public import Inox.Joined.CollDistinct
public import Inox.Joined.KeptAdmitted
public import Inox.Joined.EvalAdmitsOf
import all Inox.Semantics

@[expose] public section

/-!
# Evaluation keeps the values that the semantics admits

`Keeps O P plain` holds of an oracle that keeps admitted values (`KeepsAdmitted`), for the types
that the semantics types by `TCV` (`HasTyOk`) (`keeps_of_admissible`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- Applying an admissible function to admissible arguments comes to an admissible value, whatever
the answers, where evaluation makes admissible closures. -/
theorem admissible_apply (hO : O.Sound) (hD : DistinctEv O P) [EvalAdmits (.admissible O P) P] :
    ∀ ts u f vs, admissible O P (O.lambdas P) (.FunctionType ts u) f = true →
      admissible O P (O.lambdas P) (.TupleType ts) (.TupleV vs) = true → ∀ qa n r,
        apply_with O qa P true n f vs = .Ok r → admissible O P (O.lambdas P) u r = true := by
  have hI : ∀ {T : Ty} {v : Value}, admissible O P (O.lambdas P) T v = true ↔
      TCVA (.admissible O P) P (erase T) v :=
    fun {_ _} => admissible_iff_tcad hD hO.toSoundRest (askChecked_admissible hD) (askEv_admissible hD)
  intro ts u f vs hf hv qa n r hr
  have hf' := hI.1 hf
  have hv' := hI.1 hv
  simp only [erase] at hf' hv'
  obtain ⟨xs, he, hx⟩ := tcv_tuple hv'
  cases he
  have := collsOk_admissible (P := P) hO (Oracle.soundRest_withAnswers hO.toSoundRest qa)
  exact hI.2 (apply_with_tcv hO qa hf' hx hr)

/-- The type checks of values in a program keep their values, of the types that `has_type` checks as
`TCV` does, where evaluation makes admissible closures. -/
theorem keeps_of_admissible (hO : O.Sound) (hTW : O.Answered) (hD : DistinctEv O P)
    [EvalAdmits (.admissible O P) P] (hF : HasTyFields P) :
    Inox.Encoded.Keeps O P (fun t => HasTyOk (pSs P) t = true ∧ EqCov P (erase t)) := by
  have hI : ∀ {T : Ty} {v : Value}, admissible O P (O.lambdas P) T v = true ↔
      TCVA (.admissible O P) P (erase T) v :=
    fun {_ _} => admissible_iff_tcad hD hO.toSoundRest (askChecked_admissible hD) (askEv_admissible hD)
  have := admitsCaptured_admissible hD
  exact ⟨fun t _ hp vars v h => hI.2 (tcva_of_has_type_nil (A := .admissible O P) hO hTW hF hp.1 hp.2 h),
    fun ts u f vs hf hv qa _ => admissible_apply hO hD ts u f vs hf hv qa⟩

/-- `KeepsAdmitted` of a sound oracle that admits the closures that check and lists the lambdas of the
program, for a program whose bodies type check generically, whose type check is closed, and whose
interpretations declare the types of their lambdas. -/
theorem keepsAdmitted_lamsListed {S : USig} (hO : O.Sound) (hTW : O.Answered) (hA : AdmitsOrOpaque O P)
    (hAe : AdmittedEv O P) (hOe : OpaqueEv O P) (hLL : LamsListed O P S) (hG : GenericWith P S) (hcl : closedTC P = true) (hIP : InterpsWf P)
    (hAs : AsmsAlike O P) : KeepsAdmitted O P :=
  keepsAdmitted_of_checked hO hTW hA hAe hOe (collsOk_admitted hO)
    (evalAdmits_admitted_of hA (evalAdmits_lamsListed hO.toSoundRest
      (distinctEv_of_respecting hO.toSoundRest hTW.respecting) hLL hG hcl hIP)) hAs

/-- `keeps_of_admissible` for such an oracle. -/
theorem keeps_lamsListed {S : USig} (hO : O.Sound) (hTW : O.Answered) (hLL : LamsListed O P S)
    (hG : GenericWith P S) (hcl : closedTC P = true) (hIP : InterpsWf P) (hF : HasTyFields P) :
    Inox.Encoded.Keeps O P (fun t => HasTyOk (pSs P) t = true ∧ EqCov P (erase t)) :=
  have hD : DistinctEv O P := distinctEv_of_respecting hO.toSoundRest hTW.respecting
  have := evalAdmits_lamsListed hO.toSoundRest hD hLL hG hcl hIP
  keeps_of_admissible hO hTW hD hF

end Inox.Joined
