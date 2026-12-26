/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NegInput
public import Inox.Joined.QuotTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# What the solver assumes of the quotients of the input

The solver's assumption of quotients is of the reads of their representations, by read functions or
by selections in place, as in `(a (rep q))` (`QuotientAssumption`): the graph of the input answers
both with the representation of the member that the solver chooses. `InputRead.QuotientsAssumed` is
this assumption of the input and, where its constraints negate quantifiers, of the input that has the variables
of these (`InputRead.negated`): their bodies can't tell the members of a class apart either. `InputRead.CongruentValues` is
the congruence of its function values.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge
open Inox.Quotient (HasQuotients)

/-- What the solver assumes of the quotients of the input `R`, if it has some: of its reads of
representations, by read functions or by selections, also in the bodies of the quantifiers that its constraints
negate, whose variables are then among those of the input (`InputRead.negated`). -/
@[irreducible] def InputRead.QuotientsAssumed (O : Oracle) (R : InputRead) : Prop :=
  let _ : ByResults := ⟨false, [], []⟩
  HasQuotients R.program → R.QuotientsOk O ∧ (negCheck R = true → R.negated.QuotientsOk O)

/-- An input whose sorts have no equality of their own has no quotients. -/
theorem quotientsAssumed_of_none {O : Oracle} {R : InputRead}
    (h : ∀ c, sort_equality R.program c = none) : R.QuotientsAssumed O := by
  unfold InputRead.QuotientsAssumed
  exact fun ⟨c, f, hc⟩ => by rw [h c] at hc; cases hc

/-- The function values of the values `vs` of the variables of the input `R` are congruent, if it has
quotients: they take equivalent arguments to equivalent results. The solver only looks for such values.
It says nothing of an input that has no quotients or no variables of functions. -/
@[irreducible] def InputRead.CongruentValues (O : Oracle) (R : InputRead) (vs : List Value) : Prop :=
  HasQuotients R.program → ∀ v ∈ vs, R.Congruent O v

/-- An input without quotients satisfies it. -/
theorem congruentValues_of_none {O : Oracle} {R : InputRead}
    (h : ∀ c, sort_equality R.program c = none) (vs : List Value) : R.CongruentValues O vs := by
  unfold InputRead.CongruentValues
  exact fun ⟨c, f, hc⟩ => by rw [h c] at hc; cases hc

/-- The congruence of the values doesn't depend on the kinds of the functions that the input is read with. -/
theorem congruentValues_kinds {O : Oracle} {R : InputRead} {sigs reading} {vs : List Value}
    (h : R.CongruentValues O vs) :
    ({ R with sigs := sigs, reading := reading } : InputRead).CongruentValues O vs := by
  unfold InputRead.CongruentValues at h ⊢
  exact fun hq v hv => h hq v hv

/-- The assumption doesn't depend on the kinds of the functions that the input is read with. -/
theorem quotientsAssumed_kinds {O : Oracle} {R : InputRead} {sigs reading}
    (h : R.QuotientsAssumed O) :
    ({ R with sigs := sigs, reading := reading } : InputRead).QuotientsAssumed O := by
  unfold InputRead.QuotientsAssumed at h ⊢
  dsimp only at h ⊢
  intro hq
  have ⟨h, h'⟩ := h hq
  refine ⟨⟨h.quots, h.decided, h.lams, h.lamReads, h.builts⟩, fun hn => ?_⟩
  have h := h' ((@negCheck_kinds ⟨false, [], []⟩ R sigs reading).symm.trans hn)
  rw [@negated_kinds ⟨false, [], []⟩]
  exact ⟨h.quots, h.decided, h.lams, h.lamReads, h.builts⟩

end Inox.Joined
