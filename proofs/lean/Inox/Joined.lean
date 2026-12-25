/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffCheck
public import Inox.Joined.DeepTypes
public import Inox.Joined.DeepGuard
public import Inox.Joined.Retype
public import Inox.Joined.NamedLams
public import Inox.Joined.MadeLams
public import Inox.Joined.PartsInput
public import Inox.Joined.FnFields
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.LinkModel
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
# The input has no solution

The theorems of `Inox/Reached/Theorem.lean` and `Inox/Rules` are about the program and the query that Logos
reads from the certificate. This module joins it to the input of the certificate, as
`Inox/Input.lean` reads it, where the input is lowered to them: its functions, and its
constraints after the steps of their simplifications (`Inox/Simplified.lean`), are lowered
(`Inox/Lowered.lean`) to the functions and the expressions of the query that Logos reads, up to
the names of their symbols, which the check matches (`linkCheck`). Then no values of the
variables of the input make all its constraints evaluate to `true` in its program
(`no_input_solution_rules`).

The input is read where it is first-order, and its variables are integers, booleans, reals,
signed bit-vectors or values of datatypes, of their types (`InputSolution`), where the type
parameters of a datatype are its type arguments. A variable of a signed bit-vector is unsigned
in the query, whose signed view is the variable of the input. A variable of a datatype is in
the query where its type is lowered to a datatype of Logos, without type parameters, whose
constructors are those of its sort, of fields of the types that those of the sort are lowered
to (`dataMapOk`): its value in the query is then its value, with the constructors of Logos
(`lowerV`).

A constraint is lowered to an expression of the query, or, where the query assumes that it holds,
to the assumption of that expression, conjunct by conjunct (`holdsCheck`). The query may also
assume Boolean variables of its own, which no variable of the input is matched with, and that
values of the variables of the query make true (`litOk`). The functions that the query calls and
that no equation defines are those of the input that they are matched with: the theorems on
the query hold whatever their bodies are, so they hold of the bodies that those of
the input are lowered to (`freeBodies`).
-/
