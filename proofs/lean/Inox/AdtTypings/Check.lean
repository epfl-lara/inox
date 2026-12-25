/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Sound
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
# The types of the variables in a program with refined datatypes

Inox types each free variable of the query with a typing of its source,
`((as typing!k T) "free" x)`. Where `T` is a datatype whose fields are refined, as
`(head (! Int :var y :restrict (> y 0)))`, or of a sort with an invariant, the typing says that
the value of `x` has its type in the program whose constructors carry these refinements.

`AdtOk` is the hypothesis of the theorems of the kinds of facts that the values of the query's
variables have their types, over the environment of these variables.
-/

namespace Inox.AdtTypings
open Inox.Semantics Inox.Bridge Logos

/-- The values of the variables `Γ` in the environment `env` have their types in the program
`P`: each value `w` of a variable `x` of type `T` has type `T`, as determined by the oracle. -/
def AdtOk (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T w, Γ.lookup x = some T → lookup_var (env_vars env) x = .Ok w →
    O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) w T) true

/-- `AdtOk`, restricted to variables of non-function types (`∀ As B, T ≠ .FunctionType As B`). -/
def AdtOkNF (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T w, Γ.lookup x = some T → lookup_var (env_vars env) x = .Ok w →
    (∀ As B, T ≠ .FunctionType As B) →
    O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) w T) true

/-- Every `AdtOk` environment satisfies `AdtOkNF`. -/
theorem adtOkNF_of_adtOk {O : Oracle} {P : Program} {Γ : List (Id × Ty)} {env : Env}
    (h : AdtOk O P Γ env) : AdtOkNF O P Γ env :=
  fun x T w hT hw _ => h x T w hT hw

end Inox.AdtTypings
