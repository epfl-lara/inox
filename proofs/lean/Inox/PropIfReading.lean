/- Copyright 2009-2026 EPFL, Lausanne -/
module

import all Inox.Input
import all Inox.Reading
import all Logos.Sexp

/-!
# Conditionals on propositions in the input

The semantics evaluates a conditional on a proposition, `PropIf`, to a proposition value, whatever
its branches are, so the connectives, equalities and assumptions around it are propositional too
(`Inox.Input.isProp`), as they are in the embedding of Inox in the semantics
(`Embedding.isProposition`). These inputs have a quantifier as the condition of a conditional of
Booleans next to another conjunct, and under `or`, `not` and `=`. Before conditions counted, they
were read as `And`, `Or`, `Not` and `Equals`, whose evaluation is stuck on the proposition value.
-/

namespace Inox.PropIfReading

open Inox.Semantics Inox.Input Logos

/-- The table of a certificate with the integer variables `c!0` and `n!1`. -/
def table : Table := Table.of [
  .expr [.atom "c!0", .atom "variable", .atom "\"c$0\"", .atom "\"BigInt\"", .atom "Int"],
  .expr [.atom "n!1", .atom "variable", .atom "\"n$1\"", .atom "\"BigInt\"", .atom "Int"]]

/-- What the expression `s` reads as. -/
def readS (s : String) : Except String Expr :=
  match Sexp.Parser.sexp!.run s with
  | .ok s => readExpr { table := table } 100 s
  | .error e => .error e

/-- The expression `s` reads as a proposition, the head of which `head` accepts. -/
def readsAs (head : Expr → Bool) (s : String) : Bool :=
  match readS s with
  | .ok e => head e && isProp e
  | .error _ => false

/-- The conditional of Booleans on a quantifier. -/
def quantIte : String := "(ite (forall ((n!1 Int)) (< n!1 (+ n!1 1))) (< c!0 0) (< c!0 1))"

-- the conditional itself is a proposition
#guard readsAs (fun | .PropIf (.Forall _ _) _ _ => true | _ => false) quantIte
-- next to another conjunct
#guard readsAs (fun | .PropAnd [_, .PropIf ..] => true | _ => false) s!"(and (> c!0 0) {quantIte})"
-- under `or`
#guard readsAs (fun | .PropOr [_, .PropIf ..] => true | _ => false) s!"(or (> c!0 0) {quantIte})"
-- under `not`
#guard readsAs (fun | .PropNot (.PropIf ..) => true | _ => false) s!"(not {quantIte})"
-- under `=`
#guard readsAs (fun | .PropEquals (.PropIf ..) _ => true | _ => false) s!"(= {quantIte} (> c!0 0))"
-- under `=>`
#guard readsAs (fun | .PropImplies _ (.PropIf ..) => true | _ => false) s!"(=> (> c!0 0) {quantIte})"
-- a conditional of Booleans on a Boolean stays one
#guard match readS "(and (> c!0 0) (ite (> c!0 1) (< c!0 0) (< c!0 1)))" with
  | .ok (.And [_, .IfExpr ..]) => true
  | _ => false

end Inox.PropIfReading
