/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Check
import all Inox.Semantics

@[expose] public section


/-!
# What the lowering to SMT-LIB makes of an expression

The query of `Inox/Reached.lean` is read back from the terms of Logos (`back`), which aren't
the expressions of the input: their symbols have other names, their constructors and their
fields too, an error is an assumption that fails, and a sum or a product of two integers has
a trailing `+ 0` or `* 1`, as Logos reads the sums and the products of SMT-LIB. An expression
of the input relates to what it is lowered to (`Lowers`) up to these, and where an expression
of the input evaluates to a value, the expression that it is lowered to evaluates with as much
fuel or more to the same value up to the names of its constructors (`lowers_eval`), in a program
whose functions are what those of the input are lowered to (`Funs`) and whose constructors are
those of the input (`Ctors`). The lowered program is evaluated with a graph (`feval G`) that
answers no call of these functions.

The relation is of first-order expressions over integers, other primitive values and values
of datatypes, with calls of functions, whose type parameters it ignores, as those that they are
lowered to have none, lets, which the lowering inlines or drops, and universal quantifiers over
the integers or the Booleans, whose instances the fuel of `lowers_eval` evaluates whatever the
value of the parameter: no lambdas yet. A
construction of a sort with an invariant is lowered to the assumption of the invariant of its
arguments (`instInv`), where its body doesn't depend on the types, and where whether
the construction is of a constructor is known. A signed
bit-vector may be lowered to the signed view of an unsigned one, as Logos reads bit-vectors,
whose unsigned view is then the unsigned one (`toUnsigned`), and an operation on signed
bit-vectors to the signed view of the operation on their unsigned views (`bvArm`). A
bit-vector of a width, whose bits are below `2 ^ w`, is the operation on it and the neutral
element that Logos puts last in `bvadd`, `bvmul`, `bvand`, `bvor` and `bvxor` (`bvWArm`). It follows the kinds of the
values, so that a field of a value of a datatype is known to be an integer where the field is
of the integers and the value is a construction of fields of their kinds (`Has`).
-/
