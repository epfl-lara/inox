/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Skolem
import Inox.Extend

/-!
# Facts justified by the tags of their clauses

Each clause of a template has a tag: the case of the template generator that made it and its role
in that case (`ClauseTag`). A fact that the check doesn't cover holds, given the facts before it,
in the models of `TrustedFacts`, by a lemma of its tag.

The instances of a quantifier where its counterexample's instance holds rely on the `skolem` steps
of `Inox/Extend.lean`: a model can always interpret a fresh symbol `c` as a counterexample of a
quantifier `(forall ((x T)) F)` (`skolem_extends`), so that the instance of the body at `c` holds
only if the quantifier does.
-/

namespace Inox.Justified

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Skolem

end Inox.Justified
