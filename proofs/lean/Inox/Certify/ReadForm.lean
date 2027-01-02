/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NegInput
public import Inox.Joined.QuotTypes
public import Inox.Joined.CodedLamCheck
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

/-- The assumption covers fewer lambdas. -/
theorem InputRead.QuotientsOk.mono {O : Oracle} {R : InputRead}
    {C C' : List (Id × Ty) → List Param → Expr → List Ty → Ty → Prop} {pc : Bool} (h : R.QuotientsOk O C pc)
    (hC : ∀ Γ ps b ts u, C' Γ ps b ts u → C Γ ps b ts u) : R.QuotientsOk O C' pc where
  quots := h.quots
  decided := h.decided
  unints := h.unints
  lams Γ ps b ts u tys ps1 b1 hc hi hk := h.lams Γ ps b ts u tys ps1 b1 hc hi (hC _ _ _ _ _ hk)
  lamCaps Γ ps b ts u hc hk := h.lamCaps Γ ps b ts u hc (hC _ _ _ _ _ hk)
  lamReads Γ ps b ts u hc hk := h.lamReads Γ ps b ts u hc (hC _ _ _ _ _ hk)
  builts := h.builts
  invs := h.invs
  refs := h.refs

theorem LamCheck.holds_none {R : InputRead} {Γ ps b ts u} : LamCheck.Holds none R Γ ps b ts u := fun _ h => by cases h

/-- What the solver assumes of the quotients of the input `R`, if it has some: of its reads of
representations, by read functions or by selections, also in the bodies of the quantifiers that its constraints
negate, whose variables are then among those of the input (`InputRead.negated`), and of its lambdas that the
query names by codes, those that `K` accepts where it is given, as it is for the quotients that encode bags. -/
@[irreducible] def InputRead.QuotientsAssumed (O : Oracle) (R : InputRead) (K : Option LamCheck := none) : Prop :=
  let _ : ByResults := ⟨false, [], []⟩
  HasQuotients R.program → R.QuotientsOk O (LamCheck.Holds K R) K.isSome ∧
    (negCheck R = true → R.negated.QuotientsOk O (LamCheck.Holds K R.negated) K.isSome)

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
  have h := h.mono (C' := LamCheck.Holds none { R with sigs := sigs, reading := reading })
    fun _ _ _ _ _ _ => LamCheck.holds_none
  refine ⟨⟨h.quots, h.decided, h.unints, h.lams, h.lamCaps, h.lamReads, h.builts, h.invs, h.refs⟩, fun hn => ?_⟩
  have h := h' ((@negCheck_kinds ⟨false, [], []⟩ R sigs reading).symm.trans hn) |>.mono
    (C' := LamCheck.Holds none ({ @InputRead.negated ⟨false, [], []⟩ R with sigs := sigs, reading := reading } : InputRead))
    fun _ _ _ _ _ _ => LamCheck.holds_none
  rw [@negated_kinds ⟨false, [], []⟩]
  exact ⟨h.quots, h.decided, h.unints, h.lams, h.lamCaps, h.lamReads, h.builts, h.invs, h.refs⟩

/-- The congruence of the values doesn't depend on the functions that the input says have refined results. -/
theorem congruentValues_refined {O : Oracle} {R : InputRead} {l : List Id} {a : List (List Param × Expr × List Param)} {vs : List Value}
    (h : R.CongruentValues O vs) : ({ R with refined := l, admLams := a } : InputRead).CongruentValues O vs := by
  unfold InputRead.CongruentValues at h ⊢
  exact h

/-- The assumption doesn't depend on the functions that the input says have refined results, if the check of its
lambdas doesn't. -/
theorem quotientsAssumed_refined {O : Oracle} {R : InputRead} {l : List Id} {a : List (List Param × Expr × List Param)} {K : Option LamCheck}
    (hK : ∀ k, K = some k → ∀ (R : InputRead) l a, k { R with refined := l, admLams := a } = k R)
    (h : R.QuotientsAssumed O K) : ({ R with refined := l, admLams := a } : InputRead).QuotientsAssumed O K := by
  unfold InputRead.QuotientsAssumed at h ⊢
  dsimp only at h ⊢
  intro hq
  have ⟨h, h'⟩ := h hq
  have h := h.mono fun _ _ _ _ _ (hc : LamCheck.Holds K { R with refined := l, admLams := a } _ _ _ _ _) k hk => hK k hk R l a ▸ hc k hk
  refine ⟨⟨h.quots, h.decided, h.unints, h.lams, h.lamCaps, h.lamReads, h.builts, h.invs, h.refs⟩, fun hn => ?_⟩
  have h := h' ((@negCheck_refined ⟨false, [], []⟩ R l a).symm.trans hn) |>.mono fun _ _ _ _ _
    (hc : LamCheck.Holds K { @InputRead.negated ⟨false, [], []⟩ R with refined := l, admLams := a } _ _ _ _ _) k hk =>
      hK k hk (@InputRead.negated ⟨false, [], []⟩ R) l a ▸ hc k hk
  rw [@negated_refined ⟨false, [], []⟩]
  exact ⟨h.quots, h.decided, h.unints, h.lams, h.lamCaps, h.lamReads, h.builts, h.invs, h.refs⟩

end Inox.Joined
