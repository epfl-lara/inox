/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
import all Logos.Sexp

@[expose] public section

/-!
The lowering of the sources of the templates of a certificate, which Inox's SMT-LIB 3 printer
prints, to the syntax of the solver's session, in which the clauses of the templates are: the port
of `inox.certificates.Lowering` of the Scala checker, which documents each construct.

It only reads the certificate's tables: the `source-definitions` (the datatypes, and the
declarations and definitions of the functions of the sources), the `source-symbols` (the Inox
definition of each symbol of the sources, the sort of each variable, and the type arguments of each
instantiation of an uninterpreted function), and the session's `solver-symbols` (the Inox
definition of each symbol of the session, and for the symbols that a type determines, the SMT-LIB 3
sort of that type, or the list of the sorts of the type arguments of an instance).

A source prints each symbol whose session symbol depends on a type under the key that the
`solver-symbols` record for it, `(as x k)`, so the lowering infers no sort: it picks the session
symbol of the same Inox definition and of the same key, and a symbol without a key is that of the
one session symbol of its definition. Sorts are compared without their refinements (`:var` and
`:restrict`). The bodies of the `source-definitions` are generic: their keys mention the type
parameters of the definition, which the type arguments of a call, the key of its head, replace.

An error `(error S "message")` is lowered to an assumption that never holds, `(assume false v)`,
where `v` is a term of its sort that Logos reads, in place of the Scala checker's `(error S')`:
the terms of a source are read by Logos. That is `false` or `0`, and at any other sort a constant
that stands for no more than some value of that sort (`errorName`), which the checker declares.

An uninterpreted function of the input that the session has no symbol of, such as a predicate
that only refinements call, is a variable of the script, which the lowering witness names
(`interpretedCalls`): a call of it is the application of that variable.

A lambda, which a source has under a quantifier whose instances name it by a symbol of theirs,
is lowered to the lambda of its parameters, of the lowered sorts, and of its lowered body. Only the
meaning of the literal of the quantifier mentions it, which the checker doesn't read.

A sort of which the session has no sort, as the script mentions no value of it (such as the type
of the variables of a quantifier that the query assumes and that the solver doesn't need), is left
as the sources write it when it is an instance of a datatype of the sources or a tuple, and so are
its constructors, testers and selectors (`written`): no clause of the session can mention them.
The checker declares these datatypes for Logos (`absentDecls`).

It refuses another symbol of which the session has no symbol, a symbol of which it has several,
and bags and string operations, which it doesn't lower.
-/

namespace Inox.Lowering

open Logos (Sexp)

abbrev Lower := Except String

def refuse {α : Type} (why : String) : Lower α := .error why

def quoted : Sexp → Bool
  | .atom t => t.startsWith "\""
  | _ => false

/-- A symbol of a table: its name, its kind, the descriptions of the Inox definition that it
stands for, and the SMT-LIB 3 sort that it records, if any. -/
structure Entry where
  name : String
  kind : String
  descriptions : List String
  sort : Option Sexp

def keptAttributes : List Sexp → List Sexp
  | .atom ":var" :: _ :: rest => keptAttributes rest
  | .atom ":restrict" :: _ :: rest => keptAttributes rest
  | a :: rest => a :: keptAttributes rest
  | [] => []

/-- The sort `s` without its refinements, the attributes `:var` and `:restrict` of its
annotations `(! ..)`. -/
partial def erase : Sexp → Sexp
  | .expr (.atom "!" :: base :: attributes) =>
    match keptAttributes attributes with
    | [] => erase base
    | as => .expr (.atom "!" :: erase base :: as)
  | .expr items => .expr (items.map erase)
  | atom => atom

/-- The name of the function that applies the function values of the sort `k` in the sources, where
the session has none, as it never applies one: `inox.apply.` followed by the hexadecimal digits of
the sort. -/
def applyName (k : Sexp) : String := "inox.apply." ++ hexOf (text k)

/-- The sort of the function values that the function named `n` applies (`applyName`). -/
def applySort (n : String) : Option Sexp :=
  if n.startsWith "inox.apply." then
    match unhexOf (n.drop 11).toString with
    | some t => match Sexp.Parser.sexp.run t with
      | .ok k => some k
      | .error _ => none
    | none => none
  else none

/-- The sorts, without their refinements, of the function values that `e` applies. -/
partial def appliedSorts : Sexp → List Sexp
  | .expr [.atom "as", .atom "@", k] => [erase k]
  | .expr es => es.flatMap appliedSorts
  | _ => []

/-- The rows of the functions that apply function values in the certificate's table of the solver's
symbols, and one for each sort of function values that the sources of its templates apply and the
session doesn't (`applyName`). -/
def applicationRows : Sexp → List Sexp
  | .expr sections =>
    let sect := fun (name : String) => sections.flatMap fun
      | .expr (.atom a :: rest) => if a == name then rest else []
      | _ => []
    let rows := (sect "solver-symbols").filter fun
      | .expr [.atom _, .atom "application", _, _] => true
      | _ => false
    let sorts := ((sect "templates").flatMap appliedSorts).eraseDups
    rows ++ (sorts.filter fun k => !rows.any fun
      | .expr [_, _, _, s] => s == k
      | _ => false).map fun k =>
        .expr [.atom (applyName k), .atom "application", .atom "\"\"", k]
  | _ => []

/-- The entry of the line `(name kind "description".. [sort])` of a symbol table. -/
def entry (line : Sexp) : Lower Entry :=
  match line with
  | .expr (.atom name :: .atom kind :: rest) =>
    let descriptions := (rest.takeWhile quoted).map text
    match rest.dropWhile quoted with
    | [] => pure ⟨name, kind, descriptions, none⟩
    | [s] => pure ⟨name, kind, descriptions, some (erase s)⟩
    | _ => refuse s!"{text line} doesn't describe a symbol"
  | other => refuse s!"{text other} doesn't describe a symbol"

/-- The name of the constant that stands for the value of an error of the lowered sort `S`: an
assumption that never holds needs a value of its sort (`Lowering.Tables.lower`). -/
def errorName (S : Sexp) : String := "inox.error." ++ hexOf (text S)

/-- The sort of the constant named `n` (`errorName`). -/
def errorSort (n : String) : Option String :=
  if n.startsWith "inox.error." then unhexOf (n.drop 11).toString else none

def isDigits (t : String) : Bool := !t.isEmpty && t.all Char.isDigit

def isDecimal (t : String) : Bool :=
  match t.splitOn "." with
  | [a, b] => isDigits a && isDigits b
  | _ => false

def digitsAfter (t : String) (prefix_ : String) (ok : Char → Bool) : Bool :=
  t.startsWith prefix_ && t.length > prefix_.length && (t.toList.drop prefix_.length).all ok

def isBinary (t : String) : Bool := digitsAfter t "#b" fun c => c == '0' || c == '1'
def isHex (t : String) : Bool :=
  digitsAfter t "#x" fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- The rounding modes of SMT-LIB, by their long and short names, which are literals too. -/
def roundingModes : List String :=
  ["roundNearestTiesToEven", "RNE", "roundNearestTiesToAway", "RNA", "roundTowardPositive", "RTP",
    "roundTowardNegative", "RTN", "roundTowardZero", "RTZ"]

def isLiteral (t : String) : Bool :=
  t == "true" || t == "false" || isDigits t || isDecimal t || isBinary t || isHex t ||
    t.startsWith "\"" || roundingModes.contains t

def intSort : Sexp := .atom "Int"
def bitVector (n : Nat) : Sexp := .expr [.atom "_", .atom "BitVec", .atom (toString n)]

/-- The size of the bit vector sort `s`. -/
def bitVectorOf : Sexp → Option Nat
  | .expr [.atom "_", .atom "BitVec", .atom n] => if isDigits n then some n.toNat! else none
  | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", .atom n], .atom ":unsigned"] =>
    if isDigits n then some n.toNat! else none
  | _ => none

/-- The definition of a function of the sources, of type parameters `params`. -/
structure Definition where
  params : List String
  arguments : List String
  body : Sexp
  /-- the sort of the result, with its refinements -/
  range : Sexp := .atom "Bool"

/-- What the source of a template is of: `(function <call> <body>)`, `(definition <call> [(names
(<name> <subterm>) ..)])` or `(expression <term>)`, each with an optional `(where (l r) ..)` at its
end, which gives meanings. The lowering makes a `definition` a `function` with the body of the
function's definition. -/
inductive Source where
  | function (call body : Sexp) (meanings : List (Sexp × Sexp))
  | definition (call : Sexp) (names : List (Sexp × Sexp)) (meanings : List (Sexp × Sexp))
  | expression (term : Sexp) (meanings : List (Sexp × Sexp))

def pairsOf (name : String) : Sexp → Option (List (Sexp × Sexp))
  | .expr (.atom n :: pairs) => if n != name then none else pairs.mapM fun p => match p with
    | .expr [l, r] => some (l, r)
    | _ => none
  | _ => none

def whereOf : Sexp → Option (List (Sexp × Sexp)) := pairsOf "where"

def Source.ofSexp : Sexp → Option Source
  | .expr (.atom kind :: rest) =>
    let (terms, meanings) := match rest.getLast? >>= whereOf with
      | some w => (rest.dropLast, w)
      | none => (rest, [])
    match kind, terms with
    | "function", [call, body] => some (.function call body meanings)
    | "expression", [t] => some (.expression t meanings)
    | "definition", [call] => some (.definition call [] meanings)
    | "definition", [call, ns] => (pairsOf "names" ns).map (.definition call · meanings)
    | _, _ => none
  | _ => none

def Source.meanings : Source → List (Sexp × Sexp)
  | .function _ _ ms => ms
  | .definition _ _ ms => ms
  | .expression _ ms => ms

/-- The atoms of the term `e`, without those of the types that Inox's markers are of, as `T` in
`((as typing!k T) mode x)` and in `(as inhabited!k T)`, which Logos doesn't read. -/
def termAtoms : Sexp → List String
  | .expr [.atom "as", .atom a, T] =>
    if a.startsWith "typing!" || a.startsWith "inhabited!" then [a] else ["as", a] ++ atomsS T
  | .expr es => es.attach.flatMap fun ⟨e, _⟩ => termAtoms e
  | .atom a => [a]

/-- The atoms of the terms of the source and of its meanings (`termAtoms`). -/
def Source.atoms (s : Source) : List String :=
  let terms := match s with
    | .function call body _ => [call, body]
    | .definition call names _ => call :: names.map (·.2)
    | .expression e _ => [e]
  (terms ++ s.meanings.flatMap fun (l, r) => [l, r]).flatMap termAtoms

/-- The tables of a certificate. -/
structure Tables where
  session : Array Entry
  sessionNames : Std.HashMap String Entry
  sources : Std.HashMap String Entry
  /-- the definition of each defined function -/
  definitions : Std.HashMap String Definition
  /-- the uninterpreted functions that the source definitions declare, which markers are not -/
  declared : Std.HashSet String
  /-- the session's functions of their own, which `((as @ S) f ts)` applies directly -/
  predicates : Std.HashSet String
  /-- the uninterpreted functions of the input that the session calls as a variable of function
  type, with the function of the script that applies it and that variable (`interpretedCalls`) -/
  interpreted : Std.HashMap String (Sexp × Sexp) := {}
  /-- the uninterpreted functions without parameters, each with the variable of the script that is its
  value (`interpretedConsts`) -/
  constants : Std.HashMap String Sexp := {}
  /-- the equality functions of the datatypes of the sources: `(datatype-equality S f)` -/
  equalities : Std.HashSet String := {}
  /-- the typing functions of the datatype types with refined type arguments whose datatype has
  several such instances (`typingFnName`), whose typings are read as calls of them -/
  typingFns : Std.HashSet String := {}
  /-- the datatypes of the sources, and the invariants of these that typing functions can state
  (`invariantForm`) -/
  datatypes : List (String × List String × List (String × List (String × Sexp))) := []
  invariants : List (String × List String × String × Sexp) := []
  /-- whether the values of function types are total, as the certificate says -/
  totalFunctions : Bool := false

def atomOf (what : String) : Sexp → Lower String
  | .atom a => pure a
  | other => refuse s!"{text other} is not {what}"

def parameters (xs : List Sexp) : Lower (List (String × Sexp)) :=
  xs.mapM fun x => match x with
    | .expr [.atom x, s] => pure (x, s)
    | other => refuse s!"{text other} is not a parameter"

/-- The definitions of `d`: `define-fun` and `define-fun-rec` of `f ((x S) ..) R body` or of
`(par (A ..) (f ((x S) ..) R body))`, and `define-funs-rec` of the list of the signatures, each
`(f ((x S) ..) R)` or `(par (A ..) (f ((x S) ..) R))`, and of the list of the bodies. -/
def definitionsOf (d : Sexp) : Lower (List (String × Definition)) := do
  let signature (dec : Sexp) : Lower (String × List String × List (String × Sexp) × Sexp) :=
    match dec with
    | .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, range]] => do
      pure (f, ← ps.mapM (atomOf "a sort parameter"), ← parameters xs, range)
    | .expr [.atom f, .expr xs, range] => do pure (f, [], ← parameters xs, range)
    | other => refuse s!"{text other} is not the signature of a function"
  match d with
  | .expr [.atom k, .atom f, .expr xs, range, body] =>
    if k == "define-fun" || k == "define-fun-rec" then
      pure [(f, ⟨[], (← parameters xs).map (·.1), body, range⟩)]
    else pure []
  | .expr [.atom k, .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, range, body]]] =>
    if k == "define-fun" || k == "define-fun-rec" then
      pure [(f, ⟨← ps.mapM (atomOf "a sort parameter"), (← parameters xs).map (·.1), body, range⟩)]
    else pure []
  | .expr [.atom "define-funs-rec", .expr decs, .expr bodies] =>
    if decs.length != bodies.length then refuse s!"{text d} is not a definition"
    (decs.zip bodies).mapM fun (dec, body) => do
      let (f, ps, xs, range) ← signature dec
      pure (f, ⟨ps, xs.map (·.1), body, range⟩)
  | .expr (.atom k :: _) =>
    if k == "define-fun" || k == "define-fun-rec" || k == "define-funs-rec" then refuse s!"{text d} is not a definition"
    else pure []
  | _ => pure []

/-- The pairs `(interpretations (u v) ..)` and `(dispatchers (u d) ..)` of the lowering witness:
each uninterpreted function `u` of the input whose calls are the applications `(d v x ..)` of the
variable `v` of the script. -/
def interpretedCalls (lowering : List Sexp) : List (String × Sexp × Sexp) :=
  let pairs (k : String) : List (String × Sexp) := lowering.flatMap fun
    | .expr (.atom k' :: ps) => if k' != k then [] else ps.filterMap fun
      | .expr [.atom u, v] => some (u, v)
      | _ => none
    | _ => []
  let dispatchers := pairs "dispatchers"
  (pairs "interpretations").filterMap fun (u, v) => (dispatchers.lookup u).map (u, ·, v)

/-- The uninterpreted functions without parameters that `declarations` declare, each with the variable of the
script that the lowering witness gives as its interpretation: `(interpretations (u v) ..)`. -/
def interpretedConsts (declarations lowering : List Sexp) : List (String × Sexp) :=
  let consts := declarations.filterMap fun
    | .expr [.atom "declare-fun", .atom f, .expr [], _] => some f
    | _ => none
  if consts.isEmpty then [] else lowering.flatMap fun
    | .expr (.atom "interpretations" :: ps) => ps.filterMap fun
      | .expr [.atom u, v] => if consts.contains u then some (u, v) else none
      | _ => none
    | _ => []

/-- The tables of a certificate: its `script` (with that of its templates), its session's
`solverSymbols`, and its source `declarations` (the `source-definitions`) and `sourceSymbols`. -/
def Tables.make (script solverSymbols declarations sourceSymbols lowering : List Sexp) :
    Lower Tables := do
  let session ← solverSymbols.mapM entry
  let sources ← sourceSymbols.mapM entry
  let mut definitions : Std.HashMap String Definition := {}
  for d in declarations do
    for (f, defn) in ← definitionsOf d do
      definitions := definitions.insert f defn
  let declared := declarations.filterMap fun d => match d with
    | .expr [.atom "declare-fun", .atom f, _, _] => some f
    | .expr [.atom "declare-fun", .expr [.atom "par", _, .expr (.atom f :: _)]] => some f
    | _ => none
  let predicates := script.filterMap fun c => match c with
    | .expr [.atom "declare-fun", .atom f, .expr (_ :: _), _] => some f
    | _ => none
  pure {
    session := session.toArray,
    sessionNames := Std.HashMap.ofList (session.map fun e => (e.name, e)),
    sources := Std.HashMap.ofList (sources.map fun e => (e.name, e)),
    definitions,
    interpreted := Std.HashMap.ofList (interpretedCalls lowering),
    constants := Std.HashMap.ofList (interpretedConsts declarations lowering),
    declared := Std.HashSet.ofList declared,
    predicates := Std.HashSet.ofList predicates,
    equalities := Std.HashSet.ofList (declarations.filterMap fun d => match d with
      | .expr [.atom "datatype-equality", _, .atom f] => some f
      | _ => none),
    datatypes := datatypeDecls declarations,
    -- those that are expressions of the fields of a value
    invariants := (datatypeInvariants declarations).filterMap fun (S, ps, x, body) =>
      (invariantForm (fun f => (definitions.get? f).bind fun d =>
        if d.params.isEmpty then some (d.arguments, d.body) else none)
        ((datatypeDecls declarations).flatMap fun (_, _, cs) => cs.flatMap fun (_, fs) => fs.map (·.1))
        8 x body).map (S, ps, x, ·) }

namespace Tables

variable (t : Tables)

def source (a kind : String) : Option Entry := (t.sources.get? a).filter (·.kind == kind)

/-- A marker: an uninterpreted function of the sources that the declarations don't declare. -/
def isMarker (a : String) : Bool := (t.source a "uninterpreted").isSome && !t.declared.contains a

/-- Whether `e` names a marker. -/
partial def hasMarker : Sexp → Bool
  | .atom a => t.isMarker a
  | .expr items => items.any hasMarker

def isVariable (bound : Std.HashSet String) (a : String) : Bool :=
  bound.contains a || (t.source a "variable").isSome

/-- The one session symbol that `p` holds of. -/
def unique (what : String) (p : Entry → Bool) : Lower Sexp :=
  match t.session.toList.filter p with
  | [e] => pure (.atom e.name)
  | [] => refuse s!"the session has no {what}"
  | es => refuse s!"the session has several {what}s: {", ".intercalate (es.map (·.name))}"

/-- The source sort `s` (or a source symbol of a datatype, under the key `s`), of which the session
has no sort, can be left as the sources write it, as `absentDecls` declares its datatype: it is
an instance of a datatype of the sources or a tuple, and no name of a datatype of the sources in
it is one of the session, which could mean another symbol there. -/
partial def written (s : Sexp) : Bool :=
  match s with
  | .atom a => (t.source a "sort").isSome && !t.sessionNames.contains a
  | .expr (.atom "Tuple" :: _ :: _) => true
  | .expr (.atom a :: args) =>
    (t.source a "sort").isSome && !t.sessionNames.contains a && args.all fun
      | .expr (.atom b :: _) | .atom b => (t.source b "sort").isNone || !t.sessionNames.contains b
      | _ => true
  | _ => false

/-- The session's sort of the sort `s`, whose sort parameters are `ps`. An instance of a datatype of
the sources or a tuple that the session has no sort of, as it mentions no value of it (such as the
type of the variables of a quantifier that the query assumes and that the solver needs not), is
left as the sources write it, with its sort arguments lowered (`written`): no clause of the session
can mention it. -/
partial def lowerSortIn (ps : List String) (s : Sexp) : Lower Sexp :=
  match erase s with
  | .atom "Bool" => pure (.atom "Bool")
  | .atom "Int" => pure intSort
  | .atom "Real" => pure (.atom "Real")
  | .atom "String" => pure (.atom "String")
  | .atom "Char" => pure (bitVector 16)
  | .atom p => if ps.contains p then pure (.atom p) else fallback (.atom p)
  | .expr (.atom "->" :: _) => pure intSort
  | .expr [.atom "Array", k, v] => do pure (app "Array" [← lowerSortIn ps k, ← lowerSortIn ps v])
  | .expr [.atom "Set", e] => do pure (app "Set" [← lowerSortIn ps e])
  -- the session's name of a floating-point sort is `FloatingPoint`, without its sizes
  | .expr [.atom "_", .atom "FloatingPoint", e, m] =>
    pure (.expr [.atom "_", .atom "FloatingPoint", e, m])
  | other => fallback other
where
  fallback (other : Sexp) : Lower Sexp :=
    match bitVectorOf other with
    | some n => pure (bitVector n)
    | none =>
      let isSort (e : Entry) := e.kind == "sort" && e.sort == some other
      if t.session.all (!isSort ·) && t.written other then
        match other with
        | .expr (h :: args) => do pure (.expr (h :: (← args.mapM (lowerSortIn ps))))
        | a => pure a
      else t.unique s!"sort {text other}" isSort

/-- The session's sort of the sort `s` (`lowerSortIn`). -/
partial def lowerSort (s : Sexp) : Lower Sexp := t.lowerSortIn [] s

/-- The declarations of the datatypes of the source `declarations` that the lowered terms leave as
the sources write them (`written`), where they mention their names (`mentioned`) or the fields of
others of these have them, with the sorts of their fields lowered: Logos then reads these terms. A group of datatypes that has a name of the
session, of which the session has the sort of an instance, or with a field whose sort doesn't
lower or is of a datatype without a declaration, has none: an instance of a datatype of which the
session has another instance is left as the sources write it, but Logos doesn't read it. -/
def absentDecls (declarations : List Sexp) (mentioned : Std.HashSet String) : List Sexp :=
  let namesOf : Sexp → List String
    | .expr [.atom "declare-datatypes", .expr heads, _] => heads.filterMap fun
      | .expr (.atom n :: _) => some n
      | _ => none
    | _ => []
  let ds := declarations.filterMap fun d => match d with
    | .expr [.atom "declare-datatypes", .expr heads, .expr bodies] =>
      let names := namesOf d
      let fresh := (atomsS (.expr bodies)).all fun a =>
        (t.source a "constructor").isNone && (t.source a "selector").isNone || !t.sessionNames.contains a
      -- the session has no sort of any instance of them, which a source then only writes in
      -- the keys of its markers
      let sessionOf (n : String) := t.session.any fun e => e.kind == "sort" && match e.sort with
        | some (.atom a) | some (.expr (.atom a :: _)) => a == n
        | _ => false
      if !names.all (t.written <| .atom ·) || !fresh ||
        names.any sessionOf then none
      else
        let lowerCtors (ps : List String) (cs : List Sexp) : Option (List Sexp) := cs.mapM fun
          | .expr (c :: fs) => do
            let fs ← fs.mapM fun
              | .expr [f, S] => (t.lowerSortIn ps S).toOption.map fun S => .expr [f, S]
              | _ => none
            pure (.expr (c :: fs))
          | _ => none
        let body : Option (List Sexp) := bodies.mapM fun
          | .expr [.atom "par", .expr ps, .expr cs] =>
            (lowerCtors (ps.filterMap fun | .atom p => some p | _ => none) cs).map fun cs =>
              .expr [.atom "par", .expr ps, .expr cs]
          | .expr cs => (lowerCtors [] cs).map .expr
          | _ => none
        body.map fun bs => .expr [.atom "declare-datatypes", .expr heads, .expr bs]
    | _ => none
  let steps := List.range ds.length
  -- those that the terms mention, and those that the fields of these have
  let reached := steps.foldl (init := mentioned) fun ns _ =>
    ds.foldl (init := ns) fun ns d => if (namesOf d).any ns.contains then ns.insertMany (atomsS d) else ns
  let ds := ds.filter fun d => (namesOf d).any reached.contains
  -- without those that have a field of a datatype that has no declaration
  let all := declarations.flatMap namesOf
  steps.foldl (init := ds) fun ds _ =>
    let missing := all.filter (!(ds.flatMap namesOf).contains ·)
    ds.filter fun d => !(atomsS d).any missing.contains

partial def instantiate (subst : Std.HashMap String Sexp) : Sexp → Sexp
  | .atom a => (subst.get? a).getD (.atom a)
  | .expr items => .expr (items.map (instantiate subst))

/-- The operations that lower to themselves, applied to their lowered arguments. -/
def same : List String := ["not", "and", "or", "=>", "xor", "=", "distinct", "<", "<=", ">", ">=",
  "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
  "+", "-", "*", "div", "mod", "abs", "bvadd", "bvsub", "bvmul", "bvudiv", "bvsdiv",
  "bvurem", "bvsrem", "bvsmod", "bvneg", "bvnot", "bvand", "bvor", "bvxor", "bvshl", "bvashr", "bvlshr",
  "store", "/", "bv2nat", "ite", "select", "str.len", "str.++",
  "fp.lt", "fp.leq", "fp.gt", "fp.geq", "fp.eq", "fp.isNaN", "fp.isZero", "fp.isInfinite", "fp.isNormal",
  "fp.isSubnormal", "fp.isNegative", "fp.isPositive", "fp.neg", "fp.abs", "fp.add", "fp.sub", "fp.mul", "fp.div",
  "fp.sqrt", "fp.rem", "fp.fma", "fp.roundToIntegral", "fp.min", "fp.max", "fp.to_real"]
/-- The special floating-point values of SMT-LIB, `(_ +zero e s)` and the like. -/
def fpSpecials : List String := ["+zero", "-zero", "+oo", "-oo", "NaN"]
/-- The indexed conversions of floating-point numbers of SMT-LIB. -/
def fpConversions : List String := ["to_fp", "to_fp_unsigned", "fp.to_sbv", "fp.to_ubv"]
def setOperations : List (String × String) := [("member", "set.member"), ("subset", "set.subset"),
  ("union", "set.union"), ("intersection", "set.inter"), ("setminus", "set.minus")]

def bindings (bs : List Sexp) : Lower (List (String × Sexp)) :=
  bs.mapM fun b => match b with
    | .expr [.atom x, s] => pure (x, s)
    | other => refuse s!"{text other} is not a binding"

/-- Whether `e` has no variable, for a set's first element. -/
partial def ground (bound : Std.HashSet String) : Sexp → Bool
  | .atom a => !t.isVariable bound a
  | .expr items => items.all (ground bound)

/-- The symbol `x` under the key `k` that picks its symbol of the session, `(as x k)`, and the
arguments that it is applied to. -/
def keyed : Sexp → Option (Sexp × Sexp × List Sexp)
  | .expr [.atom "as", x, k] => some (x, k, [])
  | .expr (.expr [.atom "as", x, k] :: args) => some (x, k, args)
  | _ => none

/-- The value of `e` may be that of the variable `x`: it is `x`, or a conditional with such a branch. -/
partial def mayBeVar (x : String) : Sexp → Bool
  | .atom a => a == x
  | .expr [.atom "ite", _, a, b] => mayBeVar x a || mayBeVar x b
  | _ => false

/-- An equality of the variable `x` may make `e` hold, or not hold (`!pos`). -/
partial def holdsByEq (x : String) (pos : Bool) : Sexp → Bool
  | .expr [.atom "=", a, b] => pos && (mayBeVar x a || mayBeVar x b) ||
      (holdsByEq x true a || holdsByEq x false a || holdsByEq x true b || holdsByEq x false b)
  | .expr (.atom "distinct" :: es) => !pos && es.any (mayBeVar x)
  | .expr [.atom "not", a] => holdsByEq x (!pos) a
  | .expr (.atom "=>" :: es) =>
    es.dropLast.any (holdsByEq x (!pos)) || es.getLast?.any (holdsByEq x pos)
  | .expr [.atom "ite", c, a, b] =>
    holdsByEq x true c || holdsByEq x false c || holdsByEq x pos a || holdsByEq x pos b
  | .expr [.atom "assume", g, b] => holdsByEq x (!pos) g || holdsByEq x pos b
  | .expr [.atom "let", _, b] | .expr [.atom "forall", _, b] | .expr [.atom "exists", _, b] =>
    holdsByEq x pos b
  | .expr (.atom "and" :: es) | .expr (.atom "or" :: es) => es.any (holdsByEq x pos)
  | _ => false

/-- Whether the values of the type `T` of a datatype of `decls` hold function values: the type of a field, `n` deep,
mentions functions. -/
def functionData (decls : List (String × List String × List (String × List (String × Sexp)))) (n : Nat) (T : Sexp) :
    Bool :=
  (reachedTypes decls n T).any fun U => (atomsS U).contains "->"

/-- The calls of the typing symbols (`typingFnName`) of the variables `bs` of a quantifier whose
sorts are refined somewhere, such as `(! Int :var y :restrict (> y 0))` or
`(List (! Int :var y :restrict (> y 0)))`, or have tuples, sets or maps in them but no function
values, such as `(Set Int)`, or of which the certificate has the typing function, as that of a
datatype with an invariant, or whose datatypes hold function values with contracts (`contractData`)
or collections, tuples or datatypes of values with refinements (`collData`),
or whose values have rounding modes or floating-point numbers in them (`codedData`):
the quantifier is over the values of these types only, as Inox means it, and its body is guarded by
them. Not every value of the sort of such a type is the lowering of
one of the type, such as a set of elements of a refined type or the bits of a NaN other than Inox's,
so that the link reads the guard as
the typing of the type (`Inox.Joined.Link.tys`). The parameters of function types are left
unguarded where functions may be partial: every code that the dispatcher of their type applies is one
of a function of the type, and the other integers are read as a default one. That isn't so of an
equality of the parameter that makes the body hold, which the code of the default function may
satisfy and the other integers don't: the parameters `eqs` that have one are guarded. Where functions
are total, a code may be one of a function without a value at some arguments, which isn't of the type,
so that the body is guarded by the typing, also for a datatype that holds such values (`functionData`). -/
def typingGuard (bs : List (String × Sexp)) (eqs : String → Bool := fun _ => false) : Option Sexp :=
  let guarded (x : String) (s : Sexp) : Bool := (atomsS s).any (· == ":restrict") ||
    (atomsS s).any (· == "->") && (t.totalFunctions || eqs x) || t.totalFunctions && functionData t.datatypes 100 s ||
      (!(atomsS s).any (· == "->") && (atomsS s).any fun a => a == "Tuple" || a == "Set" || a == "Array")
  match bs.filterMap fun (x, s) =>
      if guarded x s || contractData t.datatypes 100 s || collData t.datatypes 100 s ||
          codedData t.datatypes 100 s || t.typingFns.contains (typingFnName s) then
        some (app (typingFnName s) [.atom x])
      else none with
  | [] => none
  | [g] => some g
  | gs => some (app "and" gs)

/-- The constructor or selector `c` of the sources, under the key `k` if any, can be left as the
sources write it (`written`): its name is no name of the session, and the sort of the key, or the
datatype of `c` without one, can be. -/
def writtenSymbol (c : String) (k : Option Sexp) : Bool :=
  !t.sessionNames.contains c && match t.sources.get? c with
    | some ⟨_, "constructor", [_, d], _⟩ | some ⟨_, "selector", [_, d, _], _⟩ => match k with
      | some k => t.written k
      | none => t.sources.toList.any fun (a, e) =>
        e.kind == "sort" && e.descriptions == [d] && t.written (.atom a)
    | _ => false

/-- The session's symbol of the symbol `head` of the sources: the one of the same Inox
definition, and of the sort `key` when the source gives one. -/
def symbol (head : Sexp) (key : Option Sexp) : Lower Sexp :=
  -- a constructor, tester or selector of a sort that the session has no sort of (`written`),
  -- of which it then has no symbol, is left as the sources write it, a constructor under its
  -- key, which gives the sort of a constructor without fields
  let p' (p : Entry → Bool) (e : Entry) := p e && key.all (e.sort == some ·)
  let keep : Option Sexp := match head, key with
    | .atom a, some k => if t.writtenSymbol a k then some (if (t.source a "constructor").isSome
        then app "as" [head, (t.lowerSort k).toOption.getD k] else head) else none
    | .atom a, none => if t.writtenSymbol a none then some head else none
    | .expr [.atom "_", .atom "is", .atom c], k => if t.writtenSymbol c k then some head else none
    | .expr [.atom "_", .atom "tuple.select", _], some k => if t.written k then some head else none
    | _, _ => none
  let pick (what : String) (p : Entry → Bool) : Lower Sexp :=
    match keep with
    | some h => if t.session.all (!p' p ·) then pure h
      else t.unique (what ++ (key.map fun k => s!" at {text k}").getD "") (p' p)
    | none => t.unique (what ++ (key.map fun k => s!" at {text k}").getD "") (p' p)
  let index (i : String) := s!"\"{i}\""
  match head with
  | .atom "tuple" => pick "tuple constructor" fun e =>
    e.kind == "constructor" && e.descriptions.length == 1 && e.descriptions != ["\"Unit\""]
  | .atom "tuple.unit" => pick "unit constructor" fun e => e.kind == "constructor" && e.descriptions == ["\"Unit\""]
  | .expr [.atom "_", .atom "tuple.select", .atom i] =>
    pick s!"tuple selector {i}" fun e =>
      e.kind == "selector" && e.descriptions.length == 2 && e.descriptions[1]? == some (index i)
  | .expr [.atom "_", .atom "is", .atom c] =>
    match (t.source c "constructor").bind (·.descriptions.head?) with
    | some id =>
      let isTester (e : Entry) := e.kind == "tester" && e.descriptions.length == 2 &&
        e.descriptions.head? == some id
      -- the session only has the testers that its clauses mention, but a typing function tests
      -- values for constructors of which the session may only have the symbol
      let ctors := t.session.toList.filter fun e => e.kind == "constructor" &&
        e.descriptions.length == 2 && e.descriptions.head? == some id && key.all (e.sort == some ·)
      match t.session.any (p' isTester), ctors with
      | false, [e] => pure (.atom ("is-" ++ e.name))
      | _, _ => pick s!"tester of {id}" isTester
    | none => refuse s!"{c} is not a constructor of the sources"
  | .atom a => match t.sources.get? a with
    | some ⟨_, "constructor", id :: _, _⟩ =>
      pick s!"constructor {id}" fun e =>
        e.kind == "constructor" && e.descriptions.length == 2 && e.descriptions.head? == some id
    | some ⟨_, "selector", [id, _, i], _⟩ =>
      pick s!"selector {i} of {id}" fun e =>
        e.kind == "selector" && e.descriptions.length == 3 && e.descriptions.head? == some id &&
          e.descriptions[2]? == some i
    | some ⟨_, "function", id :: _, _⟩ =>
      pick s!"instance of {id}" fun e => e.kind == "function" && e.descriptions.head? == some id
    | some ⟨_, "uninterpreted", id, _⟩ =>
      if t.isMarker a then refuse s!"{a} is no symbol of the sources"
      else t.unique s!"uninterpreted function {" ".intercalate id}" fun e =>
        e.kind == "uninterpreted" && e.descriptions == id
    | _ => refuse s!"{a} is no symbol of the sources"
  | other => refuse s!"{text other} is no symbol of the sources"

def applied (head : Sexp) (args : List Sexp) : Sexp := if args.isEmpty then head else .expr (head :: args)

/-- The call of the head `head` of the sources, of the name `u`, on the lowered arguments
`args`: that of the session's symbol, or, of an uninterpreted function that the session only
calls as a variable of the script, the application of that variable (`interpretedCalls`). -/
def call (head : Sexp) (u : String) (key : Option Sexp) (args : List Sexp) : Lower Sexp :=
  match t.symbol head key, t.interpreted[u]? with
  | .ok f, _ => pure (applied f args)
  | .error _, some (d, v) => pure (applied d (v :: args))
  | .error why, none => refuse why

def cannot {α : Type} (e : Sexp) : Lower α := refuse s!"{text e} can't be lowered"

/-- The lowering of the term `e`, whose bound variables are `bound`. -/
partial def lower (bound : Std.HashSet String) (e : Sexp) : Lower Sexp := do
  match e with
  | .atom a =>
    if isLiteral a || bound.contains a then pure e
    else match t.source a "variable" with
    | some src =>
      match t.sessionNames.get? a with
      | some s =>
        if s.kind != "variable" || s.descriptions != src.descriptions then
          refuse s!"the variable {a} of the sources is {s.kind} {" ".intercalate s.descriptions} in the session"
        pure e
      | none => pure e
    | none => match t.symbol e none, t.constants[a]? with
      | .ok f, _ => pure f
      | .error _, some v => pure v
      | .error why, none => refuse why
  | .expr [.atom "!", x, .atom ":unsigned"] => lower bound x
  | .expr [.atom "!", x, .atom ":signed"] => lower bound x
  | .expr [.atom "!", x, .atom ":char"] => lower bound x
  | _ => match keyed e with
    | some (.atom "emptyset", s, []) => pure (app "as" [.atom "set.empty", app "Set" [← t.lowerSort s]])
    | some (.atom "const", s, [d]) => pure (.expr [app "as" [.atom "const", ← t.lowerSort s], ← lower bound d])
    | some (head, k, args) =>
      match head, args with
      | .atom m, _ =>
        if t.isMarker m then return applied (app "as" [head, k]) (← args.mapM (lower bound))
        if m == "@" then
          match args with
          | .atom f :: rest =>
            if t.predicates.contains f && t.isVariable bound f then
              return .expr (.atom f :: (← rest.mapM (lower bound)))
          | _ => pure ()
          if args.isEmpty then cannot e
          let sort := erase k
          -- the session has no dispatcher of a sort of functions that it never applies, such as
          -- that of an application that the solver simplified away: a function that no clause of
          -- the session can mention applies them (`applyName`)
          if (t.session.toList.filter fun s => s.kind == "application" && s.sort == some sort).isEmpty then
            return .expr (.atom (applyName sort) :: (← args.mapM (lower bound)))
          let d ← t.unique s!"application of sort {text sort}" fun s => s.kind == "application" && s.sort == some sort
          return .expr (d :: (← args.mapM (lower bound)))
        t.call head m (some (erase k)) (← args.mapM (lower bound))
      | _, _ => pure (applied (← t.symbol head (some (erase k))) (← args.mapM (lower bound)))
    | none => unkeyed bound e
where
  /-- The lowering of `e`, which is no symbol under a key. -/
  unkeyed (bound : Std.HashSet String) (e : Sexp) : Lower Sexp := do
    match e with
    | .expr [head@(.expr (.atom "_" :: .atom k :: _)), x] =>
      if ["int2bv", "zero_extend", "sign_extend", "extract"].contains k then pure (.expr [head, ← lower bound x])
      else if fpConversions.contains k then pure (.expr [head, ← lower bound x])
      else pure (.expr [← t.symbol head none, ← lower bound x])
    -- floating-point literals and special values, and the conversions of floating-point numbers,
    -- which are SMT-LIB's own
    | .expr (.atom "fp" :: args) =>
      if args.all (fun a => match a with | .atom l => isLiteral l | _ => false) then pure e
      else pure (applied (← t.symbol (.atom "fp") none) (← args.mapM (lower bound)))
    | .expr [.atom "_", .atom k, .atom _, .atom _] =>
      if fpSpecials.contains k then pure e else cannot e
    | .expr (head@(.expr (.atom "_" :: .atom k :: _)) :: args) =>
      if fpConversions.contains k then pure (.expr (head :: (← args.mapM (lower bound))))
      else pure (applied (← t.symbol head none) (← args.mapM (lower bound)))
    | .expr [.atom "let", .expr bs, body] => do
      let bs ← bindings bs
      let values ← bs.mapM fun (x, v) => do pure (Sexp.expr [.atom x, ← lower bound v])
      pure (.expr [.atom "let", .expr values, ← lower (bound.insertMany (bs.map (·.1))) body])
    | .expr [.atom "forall", .expr bs, body] => do
      let bs ← bindings bs
      let lowered ← bs.mapM fun (x, s) => do pure (Sexp.expr [.atom x, ← t.lowerSort s])
      -- the variables whose typings already guard the body are guarded by them, which are
      -- read as their predicates (`Terms.typingsTrue`)
      let unguarded := bs.filter fun (x, _) => !(guardedVars body).contains x
      let body := match t.typingGuard unguarded (holdsByEq · true body) with
        | some g => mkImplies g body
        | none => body
      let body ← lower (bound.insertMany (bs.map (·.1))) body
      pure (.expr [.atom "forall", .expr lowered, body])
    | .expr [.atom "lambda", .expr bs, body] => do
      let bs ← bindings bs
      let lowered ← bs.mapM fun (x, s) => do pure (Sexp.expr [.atom x, ← t.lowerSort s])
      pure (.expr [.atom "lambda", .expr lowered, ← lower (bound.insertMany (bs.map (·.1))) body])
    | .expr [.atom "exists", .expr bs, body] => do
      let bs ← bindings bs
      let lowered ← bs.mapM fun (x, s) => do pure (Sexp.expr [.atom x, ← t.lowerSort s])
      let negated := match body with
        | .expr [.atom "not", b] => b
        | b => mkNot b
      let negated := match t.typingGuard bs with
        | some g => mkImplies g negated
        | none => negated
      let negated ← lower (bound.insertMany (bs.map (·.1))) negated
      pure (mkNot (.expr [.atom "forall", .expr lowered, negated]))
    | .expr (.atom "insert" :: (empty@(.expr [.atom "as", .atom "emptyset", _])) :: first :: rest) => do
      if t.ground bound first then
        let singleton := app "set.singleton" [← lower bound first]
        if rest.isEmpty then pure singleton
        else pure (.expr (.atom "set.insert" :: (← rest.mapM (lower bound)) ++ [singleton]))
      else pure (.expr (.atom "set.insert" :: (← (first :: rest).mapM (lower bound)) ++ [← lower bound empty]))
    | .expr [.atom "insert", s, x] => do pure (app "set.insert" [← lower bound x, ← lower bound s])
    -- the sources give a substring by its end, and the session by its length
    | .expr [.atom "str.substr", x, start, stop] => do
      match stop with
      | .expr [.atom "+", start', length] =>
        if text start' == text start then
          pure (app "str.substr" [← lower bound x, ← lower bound start, ← lower bound length])
        else pure (app "str.substr" [← lower bound x, ← lower bound start,
          app "-" [← lower bound stop, ← lower bound start]])
      | _ => pure (app "str.substr" [← lower bound x, ← lower bound start,
          app "-" [← lower bound stop, ← lower bound start]])
    | .expr [.atom "error", s, _] => do
      -- an error is an assumption that never holds, of some value of its sort
      match ← t.lowerSort s with
      | .atom "Bool" => pure (app "assume" [ff, ff])
      | .atom "Int" => pure (app "assume" [ff, .atom "0"])
      -- of another sort, a constant of its own, which the checker declares
      | other => pure (app "assume" [ff, .atom (errorName other)])
    | .expr (.atom op :: args) =>
      match setOperations.lookup op with
      | some op' => do pure (app op' (← args.mapM (lower bound)))
      | none =>
        if (op == "assume" && args.length == 2) || same.contains op then do pure (app op (← args.mapM (lower bound)))
        -- the call of a typing function (`typingFnName`), which the checker declares
        else if op.startsWith "typing." then do pure (app op (← args.mapM (lower bound)))
        else do t.call (.atom op) op none (← args.mapM (lower bound))
    | .expr (head :: args) => do
      let args ← args.mapM (lower bound)
      match head with
      | .expr [.atom "as", .atom u, _] => t.call head u none args
      | _ => pure (applied (← t.symbol head none) args)
    | other => cannot other

/-- The term `e` where each outermost subterm that `table` names is its name, and the subterms named. -/
partial def named (table : List (Sexp × Sexp)) (e : Sexp) : StateM (List Sexp) Sexp := do
  match table.lookup e with
  | some name => modify (e :: ·); pure name
  | none => match e with
    | .expr items => pure (.expr (← items.mapM (named table)))
    | a => pure a

/-- The instantiated body `body` of a definition, where each uninterpreted function is the one
of its type arguments: each instantiation of an uninterpreted function is a symbol of its own in
the sources, whose entry ends with its type arguments, which are its key. -/
partial def instanceOf (body : Sexp) : Lower Sexp := do
  match body with
  | .expr [.atom "as", .atom u, k] =>
    match t.source u "uninterpreted" with
    | some e =>
      if e.sort.isNone || e.sort == some k then pure body
      else match t.sources.toList.filter (fun (_, o) =>
          o.kind == "uninterpreted" && o.descriptions == e.descriptions && o.sort == some k) with
      | [(_, o)] => pure (.expr [.atom "as", .atom o.name, k])
      | [] => refuse s!"the sources have no instance of the uninterpreted function {u} at {text k}"
      | _ => refuse s!"the sources have several instances of the uninterpreted function {u} at {text k}"
    | none => pure (.expr [.atom "as", .atom u, ← instanceOf k])
  | .expr items => pure (.expr (← items.mapM instanceOf))
  | atom => pure atom

/-- The source of the template of the call `call` of a defined function: the body of the
function's definition at the sorts of its type arguments, which are the key of the call, and at its
arguments, where each outermost subterm that is the right of a pair of `names` is the left of the
pair. Sorts are compared without their refinements. It refuses a name that names no subterm of the
body, and a subterm named twice. The uninterpreted functions of the body are those of its type
arguments (`instanceOf`). -/
def defined (call : Sexp) (names : List (Sexp × Sexp)) : Lower Sexp := do
  let (f, sorts, args) ← match keyed call, call with
    | some (.atom f, .expr sorts, args), _ => pure (f, sorts, args)
    | _, .expr (.atom f :: args) => pure (f, [], args)
    | _, .atom f => pure (f, [], [])
    | _, other => refuse s!"{text other} is not the call of a function"
  let some d := t.definitions.get? f | refuse s!"the function {f} has no definition"
  if d.params.length != sorts.length then
    refuse s!"{text call} has {sorts.length} type arguments, not {d.params.length}"
  if d.arguments.length != args.length then
    refuse s!"{text call} has {args.length} arguments, not {d.arguments.length}"
  let subst := Std.HashMap.ofList (d.params.zip sorts ++ d.arguments.zip args)
  let body ← t.instanceOf (erase (instantiate subst d.body))
  let table := names.map fun (name, original) => (erase original, name)
  if (table.map (·.1)).eraseDups.length != table.length then refuse s!"the names of {text call} name a subterm twice"
  let (source, used) := (named table body).run []
  for (original, _) in table do
    if !used.contains original then refuse s!"the body of {f} has no subterm {text original}"
  pure source

/-- The refinements of a sort `(! (! B :var y :restrict p) :var x :restrict q)`: the sort
without them, and their variables and predicates, innermost first. -/
def resultRefs : Nat → Sexp → Sexp × List (String × Sexp)
  | 0, s => (s, [])
  | n + 1, s => match s with
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
      let (b, rs) := resultRefs n base
      (b, rs ++ [(y, p)])
    | s => (s, [])

/-- The checks of the result of the call `call` of a defined function: the lowered sort of its
result, and for each refinement of that sort, innermost first, a variable for the result, named
`name k` for the `k`-th, and the predicate of the refinement at the sorts and the arguments of the
call and at that variable, lowered. -/
def resultChecks (call : Sexp) (name : Nat → String) :
    Lower (Sexp × List (String × Sexp)) := do
  let (f, sorts, args) ← match keyed call, call with
    | some (.atom f, .expr sorts, args), _ => pure (f, sorts, args)
    | _, .expr (.atom f :: args) => pure (f, [], args)
    | _, .atom f => pure (f, [], [])
    | _, other => refuse s!"{text other} is not the call of a function"
  let some d := t.definitions.get? f | refuse s!"the function {f} has no definition"
  if d.params.length != sorts.length || d.arguments.length != args.length then
    refuse s!"{text call} is not a call of {f}"
  let subst := Std.HashMap.ofList (d.params.zip sorts ++ d.arguments.zip args)
  let (base, rs) := resultRefs 100 d.range
  let sort ← t.lowerSort (instantiate subst base)
  let checks ← rs.zipIdx.mapM fun ((y, p), k) => do
    let p ← t.instanceOf (erase (instantiate (subst.insert y (.atom (name k))) p))
    pure (name k, ← t.lower (Std.HashSet.ofList [name k]) p)
  pure (sort, checks)

/-- The mark of the meaning of the application of the equality symbol of a sort, in a lowered
source: `(inlined-equality! body)`. -/
def inlinedEquality : String := "inlined-equality!"

/-- The lowering of the source `s` and of its `where`: a symbol of the template that the left of a
pair names is kept. The application of the equality symbol of a sort means the call of the
equality function of the sort, which the session doesn't have: its body, at the sorts and the
arguments of the call, marked as such (`inlinedEquality`), where the session can lower it. -/
def lowerSource (s : Source) : Lower Source := do
  let equalityCall (r : Sexp) : Bool := match keyed r, r with
    | some (.atom f, _, _), _ => t.equalities.contains f
    | _, .expr (.atom f :: _) => t.equalities.contains f
    | _, _ => false
  let pairs ← s.meanings.filterMapM fun (l, r) => do
    match l with
    | .atom _ => pure (some (l, ← t.lower {} r))
    | _ =>
      if equalityCall r then
        -- a body that the session can't lower, such as one that calls functions that the
        -- solver never unfolded, isn't needed: no clause then states it
        match t.defined r [] >>= t.lower {} with
        | .ok body => pure (some (← t.lower {} l, .expr [.atom inlinedEquality, body]))
        | .error _ => pure none
      else pure (some (← t.lower {} l, ← t.lower {} r))
  match s with
  | .function call body _ => pure (.function (← t.lower {} call) (← t.lower {} body) pairs)
  | .definition call names _ => pure (.function (← t.lower {} call) (← t.lower {} (← t.defined call names)) pairs)
  | .expression e _ => pure (.expression (← t.lower {} e) pairs)

/-- `e` where each marker that `meanings` gives a meaning to is replaced by that meaning. -/
partial def unmark (meanings : List (Sexp × Sexp)) (seen : List Sexp) (e : Sexp) : Sexp :=
  match meanings.lookup e with
  | some r => if seen.contains e then e else unmark meanings (e :: seen) r
  | none => match e with
    | .expr items => .expr (items.map (unmark meanings seen))
    | a => a

/-- `e` with the call of its typing symbol (`typingSymbol`) in place of each typing of an element
of a domain, `((as typing!k T) mode x …)` (`domainMode`): its meaning, which is part of the
formula, such as the guard of a quantifier over the values of `T`, which then has no marker. -/
partial def domainTypings (e : Sexp) : Sexp :=
  match e with
  | .expr (.expr [.atom "as", .atom a, T] :: mode :: x :: rest) =>
    let typing := t.isMarker a && match t.source a "uninterpreted" with
      | some en => en.name.startsWith "typing"
      | none => false
    match (if typing && domainMode mode then typingSymbol e else none) with
    | some (f, x) => .expr [f, domainTypings x]
    | none => .expr (.expr [.atom "as", .atom a, T] :: (mode :: x :: rest).map domainTypings)
  | .expr items => .expr (items.map domainTypings)
  | other => other

/-- `e` without the conjuncts of the conditions of its assumptions that have a marker, and without the
assumptions whose conditions then have one or are `true`, outside of the bodies of lambdas,
`(assume c b)` being `b`: the assumption of the refined result of an uninterpreted function keeps
the refinement without the typing of the result. The value of `e`, where it has one, is that of the
result: a quantifier whose instances have values has the value of the quantifier of their
results. -/
partial def unassume (e : Sexp) : Sexp :=
  match e with
  | .expr [.atom "assume", c, b] =>
    let c := match unassume c with
      | .expr (.atom "and" :: cs) => match cs.filter (!t.hasMarker ·) with
        | [] => tt
        | [c] => c
        | kept => .expr (.atom "and" :: kept)
      | c => c
    if t.hasMarker c || c == tt then unassume b else .expr [.atom "assume", c, unassume b]
  | .expr (.atom q :: rest) =>
    if q == "lambda" then e
    else .expr (.atom q :: rest.map unassume)
  | .expr items => .expr (items.map unassume)
  | other => other

mutual
/-- `e` without the conjuncts that have markers, of its conjunctions that hold where `e` does and
of the conditions of its assumptions there, and without the assumptions whose conditions are
then `true` or still have a marker (`stripBranches`), `(assume c b)` being `b`, there and inside its other
subterms (`unassume`). The typings of values are the calls of their typing symbols first
(`typingSymbolCalls`), which are kept. The other assumptions are kept, for the readings of
`Inox/Terms.lean`. -/
partial def strip (e : Sexp) : Sexp :=
  match e with
  | .expr [.atom "assume", c, b] =>
    let c' := strip (typingSymbolCalls c)
    let c := if t.hasMarker c' then stripBranches c else c'
    if t.hasMarker c || c == tt then strip b else .expr [.atom "assume", c, strip b]
  | .expr (.atom "and" :: cs) =>
    match (cs.map fun c => strip (typingSymbolCalls c)).filter (!t.hasMarker ·) with
    | [] => tt
    | [c] => c
    | kept => .expr (.atom "and" :: kept)
  | other => t.unassume other

/-- `strip` of the condition of an assumption that has markers left, such as the typing of a value of a
datatype, which has those of the fields of each constructor in the branches of conditionals: without the
conjuncts of these that have markers. -/
partial def stripBranches (e : Sexp) : Sexp :=
  match e with
  | .expr [.atom "ite", c, a, b] =>
    let (a, b) := (stripBranches a, stripBranches b)
    if t.hasMarker c || (a == tt && b == tt) then tt else .expr [.atom "ite", c, a, b]
  | .expr (.atom "and" :: cs) =>
    match (cs.map stripBranches).filter (· != tt) with
    | [] => tt
    | [c] => c
    | kept => .expr (.atom "and" :: kept)
  | other =>
    let c := strip (typingSymbolCalls other)
    if t.hasMarker c then tt else c
end

/-- `e` mentions the atom `x`. -/
partial def mentionsAtom (x : String) : Sexp → Bool
  | .atom a => a == x
  | .expr items => items.any (mentionsAtom x)

/-- The Boolean `e`, where it or a conjunct of it is a `let` whose variable its body doesn't
mention, with the conjunction of the equality of the value with itself and the body in its place:
Logos drops such a binding, while evaluating `e` evaluates the value. -/
partial def unusedLets : Sexp → Sexp
  | .expr [.atom "let", .expr [.expr [.atom x, v]], b] =>
    if mentionsAtom x b then .expr [.atom "let", .expr [.expr [.atom x, v]], b]
    else .expr [.atom "and", .expr [.atom "=", v, v], unusedLets b]
  | .expr (.atom "and" :: cs) => .expr (.atom "and" :: cs.map unusedLets)
  | e => e

/-- `e` binds a variable: a quantifier, a lambda or a `let`. -/
partial def binds : Sexp → Bool
  | .expr (.atom h :: rest) =>
    h == "forall" || h == "exists" || h == "lambda" || h == "let" || rest.any binds
  | .expr items => items.any binds
  | .atom _ => false

/-- The meaning `r` of a marker of the expression `e` mentions a variable that is neither one of `e` nor
of those that `meanings` defines: one that the template picks, such as the element and the rest that
the typing of the values of a set without refinements takes the set apart into. -/
partial def picks (e : Sexp) (meanings : List (Sexp × Sexp)) (r : Sexp) : Bool :=
  match r with
  | .atom a => (t.source a "variable").isSome && (meanings.lookup r).isNone && !mentionsAtom a e
  | .expr items => items.any (picks e meanings)

/-- What the checker in Lean states of the expression of a lowered source of kind `expression`,
which an instance of `expression` kind asserts: the expression, with the meanings that the source
gives to its markers in place of the markers, but for the typings whose meanings pick variables
(`picks`), which are the calls of their typing symbols, and those of its local symbols that have no marker
left and bind no variable in place of these symbols, the typings of the elements of domains of
refinements of the integers and the Booleans as their predicates (`domainTypings`), its unused
bindings evaluated (`unusedLets`),
without the conjuncts that have markers left and without the assumptions that `strip` drops; nothing if a marker is left outside of them. The
assumptions that are kept are left out or marked when Logos reads it (`Inox/Terms.lean`). This
is the expression, or a weaker one: a model of the source's expression is one of it, given the
meanings of the markers, which only the Scala checker checks against the clauses of the
template. -/
def statement : Source → Option Sexp
  | .expression e meanings =>
    let terms := meanings.filter fun (l, r) => match l with
      | .expr _ => !(t.hasMarker l && t.picks e meanings r)
      | _ => false
    -- the local symbols whose meanings have no marker left and bind no variable, such as the
    -- components of a value that the meaning of its typing names, stand for their meanings: the
    -- statement is about the parameters of the source only
    let locals := meanings.filterMap fun (l, r) => match l with
      | .atom _ =>
        let r := unmark meanings [l] r
        if t.hasMarker r || binds r then none else some (l, r)
      | _ => none
    let stated := t.strip (unusedLets (t.domainTypings (unmark (terms ++ locals) [] e)))
    if t.hasMarker stated then none else some stated
  | _ => none

end Tables

end Inox.Lowering
