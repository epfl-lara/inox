/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.QaFree
public import Inox.Joined.BoolInv
public import Inox.ExprEq
import all Inox.Semantics

@[expose] public section


/-!
# Types whose typings are decided, by the syntax of the program

The types without function values whose refinements and invariants read no answers (`settledTy`,
which `SettledTyping.lean` proves decided), and the check of a program that finds them: the
functions whose bodies read no answers and call only such functions (`qaFns`), the sorts whose
fields are of such types (`settledSorts`), and the types of parameters without refinements of these
(`detParamTy`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.QaFree

mutual
/-- Types without function values, of the sorts `S`, whose refinements are predicates of `ok`. -/
def settledTy (ok : Expr → Bool) (S : List Id) : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => false
  | .TupleType Ts => settledTys ok S Ts
  | .SetType T | .BagType T => settledTy ok S T
  | .MapType K V => settledTy ok S K && settledTy ok S V
  | .ADTType s Ts => S.contains s && settledTys ok S Ts
  | .RefinementType _ T p => settledTy ok S T && ok p
  | .SigmaType ps T => settledPs ok S ps && settledTy ok S T
  | _ => true
/-- `settledTy` of each type. -/
def settledTys (ok : Expr → Bool) (S : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => settledTy ok S T && settledTys ok S Ts
/-- `settledTy` of the type of each parameter. -/
def settledPs (ok : Expr → Bool) (S : List Id) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => settledTy ok S T && settledPs ok S ps
end

/-- The predicates that read no answers and give Booleans, as their syntax shows. -/
def settledPred (fns : List FunDef) (F : Id → Bool) (p : Expr) : Bool := qaFree F p && boolExpr fns p

/-- The fields of the constructors of the sorts `S` are of `settledTy`. -/
def settledFields (ok : Expr → Bool) (S : List Id) (cs : List Constructor) : Bool :=
  cs.all fun | .Constructor _ s fs => !S.contains s || settledPs ok S fs

/-- `AllInvsBool`, as a check: all sorts of `ss` keep their invariants in `boolSorts`. -/
def allInvsBool (fs : List FunDef) (ss : List ADTSort) : Bool := (invNames ss).all (boolInv fs)

/-- The names of the functions `fs`. -/
def funNames (fs : List FunDef) : List Id :=
  fs.map fun | .FunDef g _ _ _ _ _ => g

/-- Whether the body of the function `f` of `fs` reads no answers, calling functions of `F` only. -/
def qaBody (fs : List FunDef) (F : Id → Bool) (f : Id) : Bool :=
  match lookup_fun fs f with
  | .Ok (.FunDef _ _ _ _ _ b) => qaFree F b
  | _ => true

/-- The functions of `L` whose bodies read no answers, calling functions of `L` only. -/
def qaFnsStep (fs : List FunDef) (L : List Id) : List Id :=
  L.filter (qaBody fs (L.contains ·))

/-- The functions whose bodies read no answers, calling only such functions: `qaFnsStep`, from all
the functions, as many times as there are functions. -/
def qaFns (fs : List FunDef) : List Id :=
  Nat.repeat (qaFnsStep fs) (fs.length + 1) (funNames fs)

/-- The functions `L` are of `QaProg` in a program of the functions `fs` and the sorts `ss`, whose
invariants give Booleans. -/
def qaFnsOk (fs : List FunDef) (ss : List ADTSort) (L : List Id) : Bool :=
  L.all (qaBody fs (L.contains ·)) &&
    ss.all (fun | .Sort _ _ (some i) _ => L.contains i | _ => true) && allInvsBool fs ss

/-- The sorts of `S` whose constructors have fields of `settledTy` of the sorts `S`. -/
def settledStep (ok : Expr → Bool) (cs : List Constructor) (S : List Id) : List Id :=
  S.filter fun s => cs.all fun | .Constructor _ s' fs => s' != s || settledPs ok S fs

/-- The sorts whose constructors have fields of `settledTy` of these sorts: `settledStep`, from all
the sorts, as many times as there are sorts. -/
def settledSorts (ok : Expr → Bool) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  Nat.repeat (settledStep ok cs) (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)

/-- The predicates and the sorts of `settledTy` that the syntax of the program shows to be decided,
none where its check fails. -/
def detData : Program → (Expr → Bool) × List Id
  | .Program fs cs ss _ _ _ =>
    let L := qaFns fs
    let ok := settledPred fs (L.contains ·)
    let S := settledSorts ok cs ss
    if qaFnsOk fs ss L && settledFields ok S cs then (ok, S) else (fun _ => false, [])

/-- The types of parameters whose typings are decided in every environment of variables: of
`settledTy` of `detData`, without refinements. -/
def detParamTy (P : Program) (T : Ty) : Bool :=
  settledTy (detData P).1 (detData P).2 T && Inox.tyBeq (erase T) T

end Inox.Joined
