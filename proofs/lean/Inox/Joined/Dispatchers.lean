/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtraCalls
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Functions that apply codes that the certificate doesn't have

A function of the input that takes a function value and that the solver never unfolds is a free function
of the query, and its body is lowered to one that applies the code of its argument through the function
of the link that applies the codes of the function values of its type: one of `wa` or of `ψ`. Where the
query never applies such a code itself, the certificate has no function of that name, and the lowered body
calls a function of no signature. `Link.withDispatchers` adds these functions to the free functions of the
query (`FnHints.calls`), under their own names, at the sort of the code, the arguments and the result. The
theorems hold for any free functions, and the checks of the link say whether those that are added are right
(the graph of the link answers them), so no proof relies on the choice.
-/

namespace Inox.Joined
open Eo Smtm Inox.Semantics Inox.Bridge

/-- The functions of `wa` and `ψ`, which apply the codes of function values, that the bodies of the free
functions of the query call and that no signature of the query has. -/
def dispatchersCalled (R : InputRead) (r : TermSteps) (L : Link) : List Id :=
  let sigs := sigsR r
  ((freeBodies R r L).flatMap fun b => (callInsts [] 10000 b).map (·.1)).eraseDups.filter fun g =>
    (L.wa.any (·.1 == g) || L.ψ.any (·.2 == g)) && sigs.all (·.name != g)

/-- The steps `r` with the functions of `dispatchersCalled` among their free functions, each with the
sort of the codes, of the arguments and of the result of the function values of its type, where the query
has these sorts. -/
def Link.withDispatchers (R : InputRead) (r : TermSteps) (L : Link) : Option TermSteps :=
  let gs := dispatchersCalled R r L
  if gs.isEmpty then none else
  let sorts := smtSorts r
  let sortOf (T : Ty) : Option SmtType :=
    sorts.find? fun S => Inox.Lowered.tyEq 1000 (tyOf r.tuples S) (lowTy L.τs L.μ T)
  let added := gs.mapM fun g => match L.appTy R g with
    | some (.FunctionType As B) => do
      let C ← sortOf (.FunctionType As B)
      let As' ← As.mapM sortOf
      let B' ← sortOf B
      pure (g.toList.map Char.toNat, (C :: As').foldr SmtType.FunType B')
    | _ => none
  added.map fun added => { r with fns := { r.fns with calls := r.fns.calls ++ added } }

/-- The functions that are added change neither what Logos reads of the certificate. -/
theorem Link.withDispatchers_same {R : InputRead} {r r' : TermSteps} {L : Link}
    (h : L.withDispatchers R r = some r') : r'.assums = r.assums ∧ r'.trusted = r.trusted := by
  unfold Link.withDispatchers at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨rfl, rfl⟩

end Inox.Joined
