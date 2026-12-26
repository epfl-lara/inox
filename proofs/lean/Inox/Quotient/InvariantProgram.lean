/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Invariants
import all Inox.Semantics

@[expose] public section


/-!
# A quotient of data whose invariant has quantifiers

The representations of the quotient are bounds: an integer that is at most every positive one, and at
most the product of any two. The invariant of bounds quantifies over positive integers, a sort with
an invariant of its own, and calls a function whose result is a proposition. The check accepts it
(`checks`), so that the representations of the quotient are the same for all oracles (`rep_iff`).
Without the declared propositions, it doesn't (`rejected`).
-/

namespace Inox.Quotient.InvariantProgram
open Inox.Semantics Inox.Bridge

abbrev I : Ty := .IntegerType
abbrev Pos : Ty := .ADTType "Pos" []
abbrev Low : Ty := .ADTType "Low" []
def v (x : Id) : Expr := .Variable x
def sel (e : Expr) (f : Id) : Expr := .ADTSelector e f

/-- `p.n > 0`. -/
def posBody : Expr := .GreaterThan (sel (v "p") "n") (.IntegerLiteral 0)
/-- `forall((q: Pos) => m <= p.n * q.n)`. -/
def belowBody : Expr := .Forall [.Param "q" Pos]
  (.LessEquals (v "m") (.Times (sel (v "p") "n") (sel (v "q") "n")))
/-- `forall((p: Pos) => l.lo <= p.n && below(l.lo, p))`, as a conjunction. -/
def lowBody : Expr := .Forall [.Param "p" Pos]
  (.PropAnd [.LessEquals (sel (v "l") "lo") (sel (v "p") "n"),
    .FunctionInvocation "below" [] [sel (v "l") "lo", v "p"]])
def eqvBody : Expr := .Equals (.Times (sel (v "x") "lo") (sel (v "x") "lo"))
  (.Times (sel (v "y") "lo") (sel (v "y") "lo"))

def prog : Program := .Program
  [.FunDef "pos" [] ["p"] [Pos] .BooleanType posBody,
    .FunDef "below" [] ["m", "p"] [I, Pos] .BooleanType belowBody,
    .FunDef "low" [] ["l"] [Low] .BooleanType lowBody,
    .FunDef "eqv" [] ["x", "y"] [Low, Low] .BooleanType eqvBody]
  [.Constructor "Pos" "Pos" [.Param "n" I], .Constructor "Low" "Low" [.Param "lo" I],
    .Constructor "abs" "Q" [.Param "rep" Low]]
  [.Sort "Pos" [] (some "pos") none, .Sort "Low" [] (some "low") none,
    .Sort "Q" [] none (some "eqv")] [] .NoFunctionEquality .TotalFunctions

def decls : Decls where
  cmp := ["Pos", "Low", "Q"]
  cmpS := ["Pos", "Low", "Q"]
  sigs := []
  claws := []
  cons := []
  ints := []
  reps := []
  data := []
  inv := ["Low"]
  ans := []

/-- The propositions of `below` nest one deep, and those of the invariant of bounds two deeper. They
quantify over positive integers. -/
def invs : InvDecls where
  ho := ["pos", "below", "low"]
  un := ["pos", "below", "low", "eqv"]
  bools := ["pos"]
  fo := ["pos"]
  props := [("below", 1), ("low", 3)]
  levels := [([("Pos", [])], [])]

theorem checks : checkInvs prog decls invs = true ∧ checkData decls.E prog invs = true := by
  decide +kernel

theorem rejected : checkInvs prog decls { invs with props := [("below", 1), ("low", 2)] } = false ∧
    checkInvs prog decls { invs with levels := [] } = false ∧
      checkData decls.E prog { invs with props := [] } = false := by
  decide +kernel

theorem sortsCmp : SortsCmp decls.E prog :=
  sortsCmp_ok (by decide) (by decide +kernel)

/-- The representations of the quotient are the same for all oracles. -/
theorem rep_iff {a : Program → Ty → Value → Bool} (ha : Admission prog a) {θ : List Ty} {x : Value} :
    AnyRep (CmpArgs decls.E) prog "eqv" θ x ↔
      TypedRep (CmpArgs decls.E) (admitting a) prog "eqv" θ x :=
  anyRep_iff sortsCmp checks.1 checks.2 ha

end Inox.Quotient.InvariantProgram
