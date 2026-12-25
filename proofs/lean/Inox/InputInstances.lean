/- Copyright 2009-2026 EPFL, Lausanne -/
module

import all Inox.Input
import all Inox.Reading
import all Logos.Sexp

/-!
# Calls of an uninterpreted function at several instances are refused

The reader reads a call of an uninterpreted function without type arguments under the sort of its
result, `(as f R)`, as `UninterpretedCall f []` whatever `R` (`Table.unkeyed`), so that calls at
two instances would read as calls of one function. `Table.oneInstance` refuses the calls of such a
function where the certificate names it at more than one instance. These inputs check it.
-/

namespace Inox.InputInstances

open Inox.Semantics Inox.Input Logos

/-- The table of the input of the certificate `text`, as `coversAt` reads it. -/
def tableOf (text : String) : Table :=
  match Sexp.Parser.sexp!.run text with
  | .ok cert =>
    (Table.of ((sectionOf cert "input").flatMap fun
      | .expr (.atom "symbols" :: rows) => rows
      | _ => [])).oneInstance cert
  | .error _ => ⟨[], [], []⟩

/-- The certificate `text` parses, and its table has `f` as an uninterpreted function without type
arguments before `Table.oneInstance`. -/
def sortless (text f : String) : Bool :=
  match Sexp.Parser.sexp!.run text with
  | .ok cert => (Table.of ((sectionOf cert "input").flatMap fun
      | .expr (.atom "symbols" :: rows) => rows
      | _ => [])).unkeyed == [f]
  | .error _ => false

/-- What the expression `s` reads as with the table of the certificate `text`. -/
def readWith (text s : String) : Except String Expr :=
  match Sexp.Parser.sexp!.run s with
  | .ok s => readExpr { table := tableOf text } 100 s
  | .error e => .error e

/-- The function `u!1 : () → T` without type arguments, called at `Int` and at `Bool`. -/
def twoSorts : String := "(inox-certificate 1 (input
  (symbols (u!1 uninterpreted \"u!1\") (T!2 sort \"T!2\"))
  (definitions (declare-fun (par (T!2) (u!1 () T!2))))
  (constraint (= (as u!1 Int) 0))
  (constraint (as u!1 Bool))))"

-- both calls are refused
#guard sortless twoSorts "u!1"
#guard (tableOf twoSorts).unkeyed == []
#guard (readWith twoSorts "(as u!1 Int)").toOption.isNone
#guard (readWith twoSorts "(as u!1 Bool)").toOption.isNone

/-- The function `u!1 : () → T` called at `T!2`, a type parameter of the function `g!3` that a
`par` binds: each instance of `g!3` calls it at an instance of its own. -/
def underPar : String := "(inox-certificate 1 (input
  (symbols (u!1 uninterpreted \"u!1\") (g!3 function \"g!3\"))
  (definitions (declare-fun (par (T!2) (u!1 () T!2)))
    (define-fun (par (T!2) (g!3 () T!2 (as u!1 T!2)))))))"

#guard sortless underPar "u!1"
#guard (tableOf underPar).unkeyed == []
#guard (readWith underPar "(as u!1 T!2)").toOption.isNone

/-- The function `u!1 : A → Int`, whose type parameter isn't in the sort of its result: calls on
arguments of two sorts are under the same sort. -/
def argSorts : String := "(inox-certificate 1 (input
  (symbols (u!1 uninterpreted \"u!1\"))
  (definitions (declare-fun (par (A!2) (u!1 (A!2) Int))))
  (constraint (= ((as u!1 Int) 1) ((as u!1 Int) true)))))"

#guard sortless argSorts "u!1"
#guard (tableOf argSorts).unkeyed == []
#guard (readWith argSorts "((as u!1 Int) 1)").toOption.isNone

/-- The function `u!1 : () → T`, called at one instance only, `T!2`, a sort of the input that no
`par` but that of its declaration binds: its calls read as those of the function. -/
def oneSort : String := "(inox-certificate 1 (input
  (symbols (u!1 uninterpreted \"u!1\") (T!2 sort \"T!2\"))
  (definitions (declare-fun (par (T!2) (u!1 () T!2))))
  (constraint (= (as u!1 T!2) (as u!1 T!2)))))"

#guard sortless oneSort "u!1"
#guard (tableOf oneSort).unkeyed == ["u!1"]
#guard match readWith oneSort "(as u!1 T!2)" with
  | .ok (.UninterpretedCall "u!1" [] []) => true
  | _ => false

end Inox.InputInstances
