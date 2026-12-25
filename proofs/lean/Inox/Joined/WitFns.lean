/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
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
# Witnesses of function values

A counterexample of a quantifier over function values is a value that Inox gives the type of the
parameter of the quantifier. Where the link applies the function values of a type with the same
erasure through a function `g` of the query (`Link.wa`), of parameters that `ArgOf` types as Inox
does and of a result that `OfTy` types as Inox does, the counterexample is a function value of
the type of `g` as `FunPlain` types it: Inox types the closure and its applications without
refinements alike.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)

theorem erase_all_length : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp only [erase_all, List.length_cons, erase_all_length Ts]

theorem erase_all_ib : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have h1 := h T List.mem_cons_self
    simp only [erase_all, erase_all_ib fun U hU => h U (List.mem_cons_of_mem _ hU)]
    cases T <;> simp_all [intOrBool, erase]

end Inox.Joined
