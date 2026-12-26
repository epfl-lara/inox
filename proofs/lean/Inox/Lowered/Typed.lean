/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Kinds
import all Inox.Semantics

@[expose] public section


/-!
# The typed values among those that the lowering relates

`Vals.data` says which constructions the kinds of datatypes have: with quotients, those whose
representation the lowering can choose a member for, which the values that Inox gives a type are
(`Vals.Typed`).
-/

namespace Inox.Lowered
open Inox.Semantics Inox.Bridge

/-- The values of the types of datatypes are among those of their kinds. -/
def Vals.Typed (O : Oracle) (P : Program) (Cd : Vals) : Prop :=
  ∀ env c tps vs s args, O.has_type P env (.ADTV c tps vs) (.ADTType s args) = true →
    Cd.data (.ADTV c tps vs)

/-- A conjunction whose second side is proved from the first. -/
theorem and_from {a b : Prop} (h : a) (k : a → b) : a ∧ b := ⟨h, k h⟩

end Inox.Lowered
