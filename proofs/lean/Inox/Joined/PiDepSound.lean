/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Founded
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

namespace Inox.Joined

/-!
# Soundness of `piNamesD`

The parameters that `piNamesD` accepts are integers, under their refinements (`piNamesD_tys`), and
integers are of them where the predicate of the refined one holds in the environments that give
the parameters it may mention their arguments (`piNamesD_spec`).
-/

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge

theorem lookup_zip_mem : ∀ {xs : List Id} {as : List Value} {x : Id} {w : Value},
    (xs.zip as).lookup x = some w → x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, a :: as, x, w, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · next hx => simp only [beq_iff_eq] at hx; subst hx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_zip_mem h)

end Inox.Joined
