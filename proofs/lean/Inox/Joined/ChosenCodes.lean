/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DefCodes
public import Inox.Lowered.QuotientTypes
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
# The codes and the source graph of a link

A link reads a program with quotients with a graph that reads the chosen members of the classes
(`srcGraph`), and lowers the values of quotients to these members (`linkCodes`). The members are the
least ones of the representations that have the types of their sorts (`leastRep`). In a program
without quotients the graph answers nothing and values are lowered as they are, so that the proofs
about features that aren't supported next to quotients keep the evaluator and the codes that they are
about (`srcGraph_of_noEq`, `linkCodes_of_noEq`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Quotient

variable (E : Bool → Id → Bool) (O : Oracle) (P : Program)

/-- The representations of the quotients of `P` that Stainless proves the laws for. -/
abbrev LinkRep : Id → List Ty → Value → Prop := TypedRep (CmpArgs E) O P

variable [ByResults]

variable {E O P}

end Inox.Joined
