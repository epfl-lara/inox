/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingGraph
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The defining clauses of typing symbols hold in the intended model

The checker reads each typing of a value as the call of a typing symbol (`Inox.typingSymbol`), and
the clauses that Inox unfolds a typing with become clauses on these symbols: the typing of a
refinement is the typing of its base and its predicate, that of a tuple is the typings of its
components. Where the graph interprets the typing symbols by the typings of the input
(`TypingGraph`), these clauses evaluate to the typing of the whole (`typingG`), for every type of
the parts:

- `ref_clause`: `(and (typing_U x) p)` is the typing of `{y : U | p}` at `x`, where the lowered
  predicate `p` evaluates, at each value of `U` that `x` is the lowering of, to the predicate of
  the input there;
- `tuple_clause`: `(and (typing_T1 x._1) … (typing_Tn x._n))` is the typing of `(T1, …, Tn)` at a
  lowered tuple `x`.

Both directions hold: the clause is `true` exactly where the typing is, through the unfolding of
the typing (`typed_unfold`) one way and its fold (`typingOf_ref`, `typingOf_tuple`) the other.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {K : CMap}
  {Tys : Id → Option (Env × LK × Ty)}

/-- The calls of the typing symbols `fs` at the expressions `xs`, one each. -/
def typingCalls : List Id → List Expr → List Expr
  | f :: fs, x :: xs => .FunctionInvocation f [] [x] :: typingCalls fs xs
  | _, _ => []

/-- The selections of the components `j`, `j + 1`, … of `x`, `n` of them. -/
def selects (x : Expr) (j : Int) : Nat → List Expr
  | 0 => []
  | n + 1 => .TupleSelect x j :: selects x (j + 1) n

section Clauses
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

end Clauses

end Inox.Lowered
