/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sources.Check
import Inox.Sources.Sound
import Inox.Sources.Axiom

/-!
# The clauses of the instances, against their sources

Step 2 of `doc/rules.md`. `Inox/Sources/Check.lean` checks the clauses of the instances of
templates, using the defining equation of a function only at the calls that the starts of the
`Unfold` instances give values (`sourceFacts`). `Inox/Sources/Sound.lean` proves that the clauses
it accepts hold in the intended models of `Inox/Rules/Model.lean` (`holds_sourceFact`), and covers
them in the theorem of the intended model (`no_agreeing_model_of_sources`).
-/
