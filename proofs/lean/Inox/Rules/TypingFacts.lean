/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Model
public import Inox.Joined.TypingGraphTy
import all Inox.Semantics

@[expose] public section


/-!
# The typing symbols in the graph of the intended model

The query assumes each of its free variables of its type, which the checker reads as the call of
the typing symbol of that type on the variable (`(typing.<T> x)`). In the intended model the
typing symbols are interpreted by `typingGS` (`TysGraph`), so that their calls on the terms that
hold lowerings of values of their types are `true` (`Inox.TypedTerms.typingLeaf_ok`).
-/

namespace Inox.Rules

open SmtEval
open Smtm
open Inox.Bridge
open Inox.Semantics
open Inox.Lowered
open Inox.Joined

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [FunTyping] [FunCodes]

/-- The graph interprets each typing symbol `g` of `tys` by `typingGB` of the type `T` at the kind
`k` of its first entry `(g, k, T)`, with the codes `C T` of function values: `opn` says which of them
are also `true` of the function values whose typing isn't determined to fail. -/
def TysGraph (opn : Id → Inox.Joined.Mng) (G : Graph) (D : List Data) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Ty → Codes) (tys : List (Id × LK × Ty)) : Prop :=
  ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) →
    G g = some (typingGB (opn g) D O Ps K (C T) (.Env [] []) k T)

end Inox.Rules
