/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Bridge.Calls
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
# From the generated semantics to the intended model, on a first-order fragment

The semantics of Inox is `eval` and `call` of `proofs/semantics/Inox/Semantics.lean`, generated
from `semantics.md`. This module ties it to the models that the certificate checker is about, for
the first-order expressions over integers, Booleans, reals, bit-vectors, datatypes and sets
(`HasTy`). It is about `feval G` (`Inox/FEval.lean`), where a graph `G` answers the calls of the
functions that it gives, and which is `eval` without a graph (`feval_none`). A function of `S` has
a body of its type, or a graph of its type that gives the same value of Logos to arguments with
the same values of Logos (`ProgTy`, `GraphTy`):

- `tr D S Γ e` is the term of Logos of an expression, and `trV` the value of a value;
- `ev`, the agreement theorem: where `feval` gives a value, the term evaluates to it in each model
  whose function constants agree with `fcall` (`CallsOk`) and whose variable constants agree with
  the environment (`VarsOk`);
- the intended model is `Model.star` with the calls as the interpretation of the functions
  (`interpOf`, well defined by fuel monotonicity, `Inox/FMono.lean`, and because the calls to
  values that are the same values of Logos give the same value of Logos, `call_congr`). It
  agrees with `fcall` at every fuel (`callsOk_star`), and satisfies the defining equations on the
  arguments where the calls give values (`goodOn_star`, for the equations that are the
  translations of the bodies, `EqFor`);
- `no_star_model`: an accepted certificate whose equations are those of the program excludes the
  intended model, by `no_good_model_of_unfold_on` (`Inox/Relative.lean`), whose hypothesis on the
  facts stays. `guardOk_total` discharges its guard obligation for the programs whose calls all
  give values.

That a solution of the query gives an intended model that satisfies the base clauses, and the
facts other than unfoldings, are not proved here.
-/
