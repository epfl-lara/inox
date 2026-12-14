/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Means
import Inox.Rules.Enables
import Inox.Rules.Equality
import Inox.Rules.Model
import Inox.Sources.Check
import Inox.Rules.Kinds
import Inox.Rules.Theorem

/-!
# The rules of the unrolling, kind by kind

The soundness of the rules of `unrolling.RuleKernel`, proved kind by kind in the intended model
of a solution rather than fact by fact (see `doc/rules.md`). `Inox/Rules/Means.lean` gives
the targets of the `Enables` rules their meanings, and `Inox/Rules/Model.lean` the intended model,
where every target means that the calls of the instances that it starts give values.
-/
