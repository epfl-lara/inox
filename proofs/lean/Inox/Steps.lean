/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.Table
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
# The recorded steps of the simplification

One module per rule of the steps that Inox records (`Steps/Logic.lean`, ...), each with its checks
and their lemmas, and the table from the name of a rule to its checks (`Steps/Table.lean`).
-/
