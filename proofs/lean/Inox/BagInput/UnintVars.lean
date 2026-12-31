/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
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
# Uninterpreted functions as variables of function values

The input of a certificate is read with its uninterpreted functions without type parameters, where no
definition calls them, as variables that hold functions (`Inox.Joined.readInput`). `unintsAsVars` writes the
certificate so, for the reading of what the encoders make of the input (`Inox.Input.readInput`): their
declarations are symbols of variables, of the types that each program declares, and their calls are applications. The checks compare what is
read of it with the input, so nothing is trusted of it.
-/

namespace Inox.BagInput

open Logos (Sexp)
open Inox.Joined (unintsOf calledIn unintApps)

/-- The certificate where the uninterpreted functions that the input is read with as variables are
variables, in the input and in the encoded program, and those without parameters may have no value, as where the input
is read (`Inox.Joined.guardConstants`). -/
def unintsAsVars (certificate : Sexp) : Sexp :=
  match Inox.Joined.guardConstants certificate with
  | .expr items =>
    let definitions := items.flatMap fun
      | .expr (.atom "input" :: rows) => rows.flatMap fun
        | .expr (.atom "definitions" :: ds) => ds
        | _ => []
      | _ => []
    let us := (unintsOf definitions).filter fun (f, _, _) => !calledIn definitions f
    if us.isEmpty then .expr items else
    let names := us.map (·.1)
    let sources := unintsOf (items.flatMap fun
      | .expr (.atom "source-definitions" :: ds) => ds
      | _ => [])
    let us' := us.map fun u => (sources.find? (·.1 == u.1)).getD u
    -- the variables after those of the input, as they are read, of the types that `us` gives
    let symbols (us : List (String × List Sexp × Sexp)) (ss : List Sexp) : List Sexp :=
      let isUnint : Sexp → Bool
        | .expr (.atom f :: .atom "uninterpreted" :: _) => names.contains f
        | _ => false
      ss.filter (!isUnint ·) ++ us.flatMap fun (f, ps, ret) => ss.filterMap fun
        | .expr (.atom g :: .atom "uninterpreted" :: d :: _) => if g != f then none else
          some (.expr [.atom f, .atom "variable", d, d,
            if ps.isEmpty then ret else .expr (.atom "->" :: ps ++ [ret])])
        | _ => none
    let declares : Sexp → Bool
      | .expr [.atom "declare-fun", .atom f, _, _] => names.contains f
      | _ => false
    .expr (items.map fun
      | .expr (.atom "input" :: rows) => .expr (.atom "input" :: rows.map fun
        | .expr (.atom "definitions" :: ds) => .expr (.atom "definitions" :: ds.filter (!declares ·))
        | .expr (.atom "symbols" :: ss) => .expr (.atom "symbols" :: symbols us ss)
        | .expr (.atom "constraint" :: cs) => .expr (.atom "constraint" :: cs.map (unintApps names 1000))
        | r => r)
      | .expr (.atom "source-symbols" :: ss) => .expr (.atom "source-symbols" :: symbols us' ss)
      | .expr (.atom "source-definitions" :: ds) =>
        .expr (.atom "source-definitions" :: ds.filter (!declares ·))
      | i => i)
  | s => s

end Inox.BagInput
