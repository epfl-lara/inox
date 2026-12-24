/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChosenCodes
public import Inox.Joined.HeldGraph
public import Inox.Joined.PiTypings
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
# The graph and the codes that the input is read with

The proof of the link reads the input with a graph `Gs`, and lowers its values with codes `C`.
`InputOn` says what it needs of these: the invariants, the predicates of refinements and those that
the typings read are as in the semantics, and the values that the input constructs and reads are
those that the lowering relates (`Source`). A program without quotients is read with no graph
(`inputOn_none`), and one with quotients with the graph that reads the chosen members of the classes
(`inputOn_quotients`), under the assumption that Stainless proves of it. The features that aren't
supported next to quotients are checked to be used only without (`LSig.hasQuots`), where `plain` gives
back the graph and the codes that the proofs about them know.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasQuotients QuotientAssumption TypedRep CmpArgs SortsCmp cmpT fieldShapes readFn)

/-- What the proof of the link needs of the graph `Gs` that the input is read with, and of the codes
`C` of its values. -/
structure InputOn [ByResults] (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (cd : Ty → Value → Int) : Prop where
  invs : InvsOn Gs O Ps
  refs : RefsOn Gs O Ps (truthOk S) !S.hasQuots
  truth : TruthOn Gs O Ps (truthOk S)
  src : Source Gs G O Ps P S C Cd CT
  plain : S.hasQuots = false → Gs = noGraph ∧ C = codesT O Ps cd

section
variable {G : Graph} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {P : Program} {S : LSig}
  {cd : Ty → Value → Int}

local notation "Ps" => Program.Program fns cs ss is eqm ft

end

end Inox.Joined
