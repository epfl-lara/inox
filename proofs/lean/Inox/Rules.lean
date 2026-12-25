/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Means
public import Inox.Rules.Enables
public import Inox.Rules.Equality
public import Inox.Rules.Model
public import Inox.Sources.Check
public import Inox.Rules.Kinds
public import Inox.Rules.Theorem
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
# The rules of the unrolling, kind by kind

The soundness of the rules of `unrolling.RuleKernel`, proved kind by kind in the intended model
of a solution rather than fact by fact (see `doc/rules.md`). `Inox/Rules/Means.lean` gives
the targets of the `Enables` rules their meanings, and `Inox/Rules/Model.lean` the intended model,
where every target means that the calls of the instances that it starts give values.
-/
