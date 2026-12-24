/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Input
public import Inox.BagNames
public import Inox.Joined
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
# The input with bags and its encoding: the check

The input of a certificate may have bags, which the encoder of bags replaces by values of its
datatype before the solver sees them. `Inox.Joined.readInput` reads the input `R0` with its bags
and, of `Inox.Joined.encodedInput`, the encoded input `Re`, which is the one that the link lowers
to the query of Logos. `check` decides that a solution of `R0` gives one of `Re`
(`Inox.BagInput.solution_encoded`, in `Sound.lean`), so that where `Re` has no solution, neither
has `R0`:

* `Re` defines the encoder's datatypes and its functions as the encoder does (`bagsCheck`), with
  the names that its function `treeGet` gives, among the definitions that the witness of the
  certificate gives for the encoder of bags (`encoderSymbols`, `linkOf`);
* the constraints of `R0` and of `Re` are those that `covers_encoded` covers, with these names,
  and nothing else is in its signature: the input has no functions or datatypes of its own;
* the variables of `R0` and `Re` are the same, of the integers, the Booleans, or the bags of
  integers in `R0` and the encoder's bags of integers in `Re` (`varsOk`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.Lowered

deriving instance DecidableEq for Inox.Bags.Names

/-- The names of the encoder of bags in a program, with those of its invariant `inv` and of its
parameter `bi`, and those of its equality `eq` and of its parameters `b1` and `b2`. -/
structure BagLink where
  N : Inox.Bags.Names
  inv : Id
  bi : Id
  eq : Id
  b1 : Id
  b2 : Id

/-- The identifiers of the definitions that the encoder `name` adds, of the symbols that the
witness of the certificate gives for them in its block `encoders`, as the symbols of the sources
name them. -/
def encoderSymbols (certificate : Logos.Sexp) (name : String) : List Id :=
  let t := Table.of (sectionOf certificate "source-symbols")
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (.atom n :: syms) =>
        if n == name then syms.filterMap fun | .atom a => some (t.id a) | _ => none else []
      | _ => []
    | _ => []

/-- The names of the encoder of bags in the encoded input: those that `namesOfGet` reads of the
first of the definitions `syms` of the encoder that is its function `get`, and those of the
invariant and the equality of its datatype. -/
def linkOf (syms : List Id) (Re : InputRead) : Option BagLink :=
  match syms.findSome? (namesOfGet Re.funs Re.ctors) with
  | some N => match lookup_sort Re.sorts N.bag, lookup_sort Re.sorts N.wbag with
    | .Ok (.Sort _ _ (some inv) _), .Ok (.Sort _ _ _ (some eq)) =>
      match lookup_fun Re.funs inv, lookup_fun Re.funs eq with
      | .Ok (.FunDef _ _ [bi] _ _ _), .Ok (.FunDef _ _ [b1, b2] _ _ _) => some ⟨N, inv, bi, eq, b1, b2⟩
      | _, _ => none
    | _, _ => none
  | none => none

/-- A variable of the type `T` in the input with bags and `U` in the encoded input is of the
kind `k`: the integers, the Booleans, or the bags of integers and the encoder's bags of
integers. -/
def varOk (N : Inox.Bags.Names) : Ty → Ty → Kind → Bool
  | .IntegerType, .IntegerType, .int => true
  | .BooleanType, .BooleanType, .bool => true
  | .BagType .IntegerType, .ADTType b [.IntegerType], .bag => b == N.wbag
  | _, _, _ => false

/-- The variables of the two inputs and of the coverage are the same, one by one (`varOk`). -/
def varsOk (N : Inox.Bags.Names) : List (Id × Ty) → List (Id × Ty) → List (Id × Kind) → Bool
  | [], [], [] => true
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc =>
    x == y && x == z && varOk N T U k && varsOk N r0 re rc
  | _, _, _ => false

/-- The constraints of the two inputs are those of the coverage, one by one. -/
def queriesOk : List Expr → List Expr → List (Expr × Expr) → Bool
  | [], [], [] => true
  | q :: r0, q' :: re, p :: rc =>
    Inox.Lowered.exprEq 1000 p.1 q && Inox.Lowered.exprEq 1000 p.2 q' && queriesOk r0 re rc
  | _, _, _ => false

/-- The signature of the coverage is empty, and its elements are the integers. -/
def sigEmpty (C : Coverage) : Bool :=
  C.sig.ctors.isEmpty && C.sig.funs.isEmpty && C.sig.unint.isEmpty && C.sig.sorts.isEmpty &&
    C.sig.funsAt.isEmpty && C.sig.pctors.isEmpty && C.sig.merge.isNone &&
    (match C.elem with | .IntegerType => true | _ => false) &&
    (kindEq C.sig.elemKind .elem || kindEq C.sig.elemKind .int)

/-- A solution of the input `R0` of the certificate, with its bags, gives one of the encoded
input `Re` (`Inox.BagInput.solution_encoded`). -/
def check (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  match linkOf (encoderSymbols certificate "bags") Re with
  | some L =>
    let C := coversAt certificate "Int" (some L.N)
    R0.total == Re.total && decide (C.names = L.N) && bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program && sigEmpty C &&
      (C.sig.extEq || !R0.extEq) && R0.funTys.isEmpty && Re.funTys.isEmpty &&
      Re.unintTys.isEmpty && varsOk L.N R0.vars Re.vars C.vars &&
      queriesOk R0.query Re.query C.covered
  | none => false

end Inox.BagInput
