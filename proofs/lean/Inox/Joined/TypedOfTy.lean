/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.OfTyAll
public import Inox.Joined.TypedEval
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
# Values of type-checked closures are values of their types
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Simplified (OfTy)

/-- A value of `TCVA` at the erasure of a type is a value of that type. -/
theorem ofTy_of_tcv {A : Ask} {P : Program} {T : Ty} {v : Value}
    (h : TCVA A P (erase T) v) : OfTy (pCs P) (pSs P) T v :=
  ofTy_of_tr_erase (Ws := fun _ => False) (tcv_tr h)

end Inox.Joined
