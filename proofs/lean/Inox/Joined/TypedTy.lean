/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Joined.EqCov
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Types whose values the semantics makes ones of type-checked closures

`InputRead.clTy` are the types whose values the semantics makes ones of type-checked closures, those
in sets, bags and maps included.
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Types whose values the semantics makes type-checked closures -/

/-- The values that Inox gives the type `T` of the input are of type-checked closures, those in sets,
bags and maps included (`tcv_of_has_type`). -/
def InputRead.clTy (R : InputRead) (T : Ty) : Bool :=
  hasTyFieldsB R.program && HasTyOk R.sorts T && eqCovB R.program (erase T)

theorem clTy_erase {R : InputRead} (T : Ty) : R.clTy (erase T) = R.clTy T := by
  simp only [InputRead.clTy, hasTyOk_erase, erase_erase]

end Inox.Joined
