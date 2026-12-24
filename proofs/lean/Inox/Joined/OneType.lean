/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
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
# A value of type-checked closures has one type

The values of `semantics.md` keep the types of their elements, and closures the types of their
parameters and of the type parameters around them. So a value of type-checked closures is one at one
erased type only (`tcv_uniq`): the one that the semantics computes for it (`value_type`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- A value of type-checked closures is one at one erased type only. -/
theorem tcv_uniq {O : Oracle} {P : Program} (hO : O.SoundRest) {T T' : Ty} {v : Value}
    (h : TCV O P T v) (h' : TCV O P T' v) (hT : erase T = T) (hT' : erase T' = T') : T = T' := by
  obtain ⟨gt1, hg1, h1⟩ := checks_of_tcv hO h hT
  obtain ⟨gt2, hg2, h2⟩ := checks_of_tcv hO h' hT'
  obtain ⟨gt, -, hA1, hA2⟩ := hg1.merge hg2
  have e1 := value_type_of_checks _ v (Nat.lt_succ_self _) _
    (value_checks_mono hA1 _ v (Nat.lt_succ_self _) _ h1)
  have e2 := value_type_of_checks _ v (Nat.lt_succ_self _) _
    (value_checks_mono hA2 _ v (Nat.lt_succ_self _) _ h2)
  rw [e1, hT, hT'] at e2
  exact Option.some.inj e2

end Inox.Joined
