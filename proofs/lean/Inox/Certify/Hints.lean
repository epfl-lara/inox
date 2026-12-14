/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Terms

/-!
# The hints of a certificate

What the tables of a certificate say of the symbols of its script: the sorts that are tuples
(`tupleNames`) and the symbols that are function values, apply them, say where their
applications fail or order them (`fnHints`). The readings of the script take them as hints
(`termSteps`), which nothing relies on: the theorems hold of any reading (`Inox.Certify.certify`).
-/

namespace Inox.Certify

open Inox


/-- The sorts of the script that the certificate's table of the solver's symbols gives a type of
tuples: the names that the terms are read back with as tuples (`termSteps`), a hint that nothing
relies on. -/
def tupleNames : Logos.Sexp → List String
  | .expr items => items.flatMap fun
    | .expr (.atom "solver-symbols" :: symbols) => symbols.filterMap fun
      | .expr [.atom name, .atom "sort", _, .expr (.atom "Tuple" :: _)] => some name
      | .expr [.atom name, .atom "sort", _, .atom "UnitTuple"] => some name
      | _ => none
    | _ => []
  | _ => []

/-- The datatypes of the script that the table of the solver's symbols gives a type for, other
than the tuples (`tupleNames`): each type as the table writes it, with the name of its
datatype in the script. -/
def dataSorts : Logos.Sexp → List (Logos.Sexp × String)
  | .expr items => items.flatMap fun
    | .expr (.atom "solver-symbols" :: symbols) => symbols.filterMap fun
      | .expr [.atom name, .atom "sort", _, ty] => match ty with
        | .atom "Int" | .atom "Bool" | .atom "Char" | .atom "UnitTuple"
        | .expr (.atom "Tuple" :: _) | .expr (.atom "->" :: _)
        | .expr (.atom "!" :: _) | .atom "Real" | .expr (.atom "_" :: _) => none
        | _ => if name == "Int" || name == "Bool" then none else some (ty, name)
      | _ => none
    | _ => []
  | _ => []

/-- The functions that the sexp `t` compares the values of, `(< (O a) (O' b))`. -/
partial def comparedFns : Logos.Sexp → List String
  | .expr [.atom "<", .expr [.atom o, _], .expr [.atom o', _]] => [o, o']
  | .expr items => items.flatMap comparedFns
  | .atom _ => []

/-- The functions that the meanings of capture markers compare the values of: the orders of the
function values that lambdas capture, `(((as typing S) "capture" x f) (assume (< (O x) (O f)) true))`. -/
partial def captureOrders : Logos.Sexp → List String
  | .expr [.expr (_ :: .atom q :: _), rhs] =>
    if q == "\"capture\"" || q == "capture" then comparedFns rhs else captureOrders rhs
  | .expr items => items.flatMap captureOrders
  | .atom _ => []

/-- The type that the table of the solver's symbols writes as `t`, where it is of integers, of
Booleans, a datatype of `sorts` or of functions over such types. -/
partial def hintTy (sorts : List (Logos.Sexp × String)) : Logos.Sexp → Option FnTy
  | .atom "Int" => some (.base .Int)
  | .atom "Bool" => some (.base .Bool)
  | .atom "Real" => some (.base .Real)
  -- a sort of bit vectors is no datatype, whatever the sort of the input that it lowers
  | .expr [.atom "_", .atom "BitVec", .atom n] => n.toNat?.map fun w => .base (.BitVec w)
  | .expr (.atom "->" :: ts) =>
    match ts.reverse with
    | res :: args =>
      match args.reverse.mapM (hintTy sorts), hintTy sorts res with
      | some as, some b => some (.fn as b)
      | _, _ => none
    | [] => none
  | .expr [.atom "Set", t] => (hintTy sorts t).map .set
  -- a refinement of a type, read as the type
  | .expr (.atom "!" :: t :: _) => hintTy sorts t
  | t => (sorts.lookup t).map fun name => .base (.TypeRef (name.toList.map Char.toNat))

/-- Whether a type of the hints has a type of functions in it. -/
partial def hasFn : FnTy → Bool
  | .base _ => false
  | .fn _ _ => true
  | .set a => hasFn a

/-- The symbols that `t` applies a function of `apps` to, at the positions of function values,
with the types of these positions. -/
partial def appliedFns (apps : List (String × FnTy)) : Logos.Sexp →
    List (String × FnTy)
  | .atom _ => []
  | .expr items =>
    let here := match items with
      | .atom d :: args => match apps.lookup d with
        | some (.fn as b) =>
          (args.zip (FnTy.fn as b :: as)).filterMap fun
            | (.atom c, .fn as' b') => some (c, .fn as' b')
            | _ => none
        | _ => []
      | _ => []
    here ++ items.flatMap (appliedFns apps)

/-- The sexp `t` with the parameters `ps` replaced by the arguments `as`. -/
partial def substSexp (ps : List String) (as : List Logos.Sexp) : Logos.Sexp → Logos.Sexp
  | .atom a => match (ps.zip as).lookup a with
    | some b => b
    | none => .atom a
  | .expr items => .expr (items.map (substSexp ps as))

/-- The datatypes of the definitions of the sources, by name: their parameters and, for each
constructor, the types of its fields. -/
def sourceDatatypes (items : List Logos.Sexp) : List (String × List String × List (List Logos.Sexp)) :=
  (items.flatMap fun
    | .expr (.atom "source-definitions" :: ds) => ds
    | _ => []).flatMap fun
      | .expr [.atom "declare-datatypes", .expr heads, .expr bodies] =>
        (heads.zip bodies).filterMap fun
          | (.expr (.atom name :: _), body) =>
            let (ps, cs) : List Logos.Sexp × List Logos.Sexp := match body with
              | .expr [.atom "par", .expr ps, .expr cs] => (ps, cs)
              | .expr cs => ([], cs)
              | _ => ([], [])
            let ps : List String := ps.filterMap fun (p : Logos.Sexp) => match p with
              | .atom p => some p
              | _ => none
            some (name, ps, cs.map fun (c : Logos.Sexp) => match c with
              | .expr (_ :: fs) => fs.map fun (f : Logos.Sexp) => match f with
                | .expr [_, ty] => ty
                | f => f
              | _ => [])
          | _ => none
      | _ => []

/-- The fields of the datatypes of the script that hold function values: for each datatype of
the script that the table of the solver's symbols gives as an instance of a datatype of the
sources, the fields of that datatype whose types, with its parameters instantiated, are of
functions. The script declares these fields as integers, the codes of the function values. -/
def fieldHints (items : List Logos.Sexp) (sorts : List (Logos.Sexp × String))
    (symbols : List Logos.Sexp) : List ((SmtEval.native_String × Nat × Nat) × FnTy) :=
  let dts := sourceDatatypes items
  let nat (s : String) := s.toList.map Char.toNat
  symbols.flatMap fun
    | .expr [.atom name, .atom "sort", _, ty] =>
      let (src, args) := match ty with
        | .atom src => (src, [])
        | .expr (.atom src :: args) => (src, args)
        | _ => ("", [])
      match dts.lookup src with
      | some (ps, cs) =>
        if ps.length != args.length then [] else
        (cs.zipIdx.flatMap fun (fs, i) => fs.zipIdx.filterMap fun (f, j) =>
          match hintTy sorts (substSexp ps args f) with
          | some (.fn as b) => some ((nat name, i, j), FnTy.fn as b)
          | _ => none)
      | none => []
    | _ => []

/-- The function values of the script, from the certificate's table of the solver's symbols: the
variables whose type the table gives a sort of functions, and the functions that apply the
function values of a type. A hint that nothing relies on (`termSteps`). -/
def fnHints : Logos.Sexp → FnHints
  | .expr items =>
    let sorts := dataSorts (.expr items)
    let symbols := items.flatMap fun
      | .expr (.atom "solver-symbols" :: symbols) => symbols
      | _ => []
    let tys := symbols.filterMap fun
      | .expr [_, .atom "sort", text, ty] => match hintTy sorts ty with
        | some (.fn as b) => some (text, FnTy.fn as b)
        | _ => none
      | _ => none
    let nat (s : String) := s.toList.map Char.toNat
    let apps := symbols.filterMap fun
      | .expr [.atom name, .atom "application", _, ty] => match hintTy sorts ty with
        | some (.fn as b) => some (name, FnTy.fn as b)
        | _ => none
      | _ => none
    -- the symbols that the script applies as function values, where the table has the type of
    -- a variable as a text only
    let applied := (((items.flatMap (appliedFns apps)).foldl
        (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []).filter fun p =>
      symbols.any fun
        | .expr (.atom name :: .atom "variable" :: _) => name == p.1
        | _ => false).map fun p => (nat p.1, p.2)
    let vars := applied ++ symbols.filterMap fun
        | .expr [.atom name, .atom "variable", _, text] => (tys.lookup text).map (nat name, ·)
        | .expr [.atom name, .atom "variable", _, _, ty] => match hintTy sorts ty with
          | some (.fn as b) => some (nat name, .fn as b)
          | some (.set a) => if hasFn (.set a) then some (nat name, .set a) else none
          | _ => none
        | _ => none
    -- the variables of the source whose type is a set of function values: the table of the
    -- solver's symbols has their types as texts only
    let sourced := (items.flatMap fun
      | .expr (.atom "source-symbols" :: symbols) => symbols
      | _ => []).filterMap fun
        | .expr [.atom name, .atom "variable", _, _, ty] => match hintTy sorts ty with
          | some (.set a) => if hasFn (.set a) then some (nat name, FnTy.set a) else none
          | _ => none
        | _ => none
    let vars := vars ++ sourced.filter fun p => vars.all (·.1 != p.1)
    -- the functions of the failures of applications: the uninterpreted symbols that a rule
    -- defines a literal as the application of to a function value, of the type of that value
    let rules := items.flatMap fun
      | .expr (.atom "rules" :: rules) => rules
      | _ => []
    let fails := (rules.filterMap fun
      | .expr (.atom "Define" :: .expr (.atom "args" :: args) :: _) =>
        args.findSome? fun
          | .expr [.atom "value", .expr (.atom f :: .atom l :: _)] =>
            if symbols.any (fun
                | .expr (.atom name :: .atom "uninterpreted" :: _) => name == f
                | _ => false) then (vars.lookup (nat l)).map (nat f, ·) else none
          | _ => none
      | _ => none).foldl (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []
    -- the functions that order the function values that lambdas capture, at the types of their
    -- parameters in the definitions of the sources
    let decls := (items.flatMap fun
      | .expr (.atom "source-definitions" :: ds) => ds
      | _ => []).filterMap fun
        | .expr [.atom "declare-fun", .atom name, .expr [ty], .atom "Int"] => match hintTy sorts ty with
          | some (.fn as b) => some (name, FnTy.fn as b)
          | _ => none
        | _ => none
    let ords := ((captureOrders (.expr items)).filterMap fun o => (decls.lookup o).map (nat o, ·)).foldl
      (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []
    { vars
      fails
      ords
      fields := fieldHints items sorts symbols
      apps := symbols.filterMap fun
        | .expr [.atom name, .atom "application", _, ty] => match hintTy sorts ty with
          | some (.fn as b) => some (nat name, .fn as b)
          | _ => none
        | _ => none }
  | _ => {}

end Inox.Certify
