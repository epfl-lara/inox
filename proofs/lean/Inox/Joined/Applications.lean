/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Model
public import Inox.Joined.Applications.Interpretations
public import Inox.Joined.HasTypeColls
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-! The link of the applications of function values with the calls of the query: see the files of
`Joined/Applications/`, from the closures and their captured values to the model that a solution of
the input gives. -/
