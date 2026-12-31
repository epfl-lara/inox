/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Source
public import Inox.Props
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
# What the graph of a query says of the class functions of its quotients

The solver gives a value of a quotient as the class of a construction of its datatype, `g (c r)`. The
class is itself a construction, that of a member that stands for the class, so that two classes are
equal where the equivalence `f` holds of the representations of their constructions. `ClassOk` says
this of the graph and of the program of the query, which `Inox/Joined/QuotFacts.lean` proves of the
link of an input with quotients, and from which `Inox/Certify/QuotientClauses.lean` takes the clauses
of the solver.
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge

/-- A quotient of the query: its datatype `d`, the constructor `c` of `d`, the class function `g`, and
the equivalence `f` of the representations. Where `full` is false, only some of the constructions have a
class: those of representations that satisfy their invariants. Where `prop` is true, the equivalence is a
predicate, whose calls hold or fail (`ptruth`). The constructors `bad` of the query are those whose
constructions may not satisfy the invariants of their sorts, in the representations that have no class. Where
`hasF` is false, the query has no function for the equivalence, as it compares no representations. -/
structure ClassSig where
  d : Id
  c : Id
  g : Id
  f : Id
  full : Bool := true
  prop : Bool := false
  bad : List Id := []
  hasF : Bool := true
deriving DecidableEq, Repr

variable [FunTyping] [FunCodes]

/-- The class function of `q` gives a value of the datatype of `q` for `v` that is the same SMT value
as `w`: the sets in both may list their elements in different orders. -/
def ClassOf (G : Graph) (O : Oracle) (P : Program) (D : List Data) (q : ClassSig) (v w : Value) : Prop :=
  ∃ n w', fcall G O P n q.g [] [] [v] = .Ok w' ∧ HasV D w' (.ADTType q.d []) ∧ trV D w' = trV D w

/-- Each value of the datatype of `q` is a construction, whose class, which it has if `q` is `full`, is a
value of the datatype that is its own class, and the equivalence of `q` holds of two representations where the classes of their
constructions are the same SMT value, and is false of others: as the Boolean that its call gives, or, for a
predicate, as the truth of its call, where the query has a function for it. -/
structure ClassOk (G : Graph) (O : Oracle) (P : Program) (D : List Data) (q : ClassSig) : Prop where
  shape : ∀ v, HasV D v (.ADTType q.d []) → ∃ x, v = .ADTV q.c [] [x]
  total : q.full = true → ∀ v, HasV D v (.ADTType q.d []) → ∃ w, ClassOf G O P D q v w ∧
    HasV D w (.ADTType q.d []) ∧ ClassOf G O P D q w w
  eqv : q.hasF = true → ∀ x y v w, HasV D (.ADTV q.c [] [x]) (.ADTType q.d []) →
    HasV D (.ADTV q.c [] [y]) (.ADTType q.d []) → ClassOf G O P D q (.ADTV q.c [] [x]) v →
    ClassOf G O P D q (.ADTV q.c [] [y]) w →
    ∃ n b, (fcall G O P n q.f [] [] [x, y] = .Ok (.BoolV b) ∨
      q.prop = true ∧ ptruth G O P n q.f [] [x, y] = .Ok b) ∧ (b = true ↔ trV D v = trV D w)

end Inox.Certify
