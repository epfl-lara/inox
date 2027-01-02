/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Logos.Sexp
public import Std.Data.HashMap
public import Std.Data.HashSet
import all Logos.Sexp

@[expose] public section


/-!
The s-expressions of a certificate, whose clauses are compared as text. An atom keeps its text.
-/

namespace Inox

open Logos (Sexp)

/-- The text of an s-expression, which two s-expressions share only when they are the same. -/
def text (e : Sexp) : String := e.serialize

def app (op : String) (args : List Sexp) : Sexp := .expr (.atom op :: args)

def tt : Sexp := .atom "true"
def ff : Sexp := .atom "false"
def mkNot (e : Sexp) : Sexp := app "not" [e]
/-- `es` without the s-expressions that one before them repeats. -/
def distinct (es : List Sexp) : List Sexp :=
  (es.foldl (fun (kept : List Sexp × Std.HashSet String) e =>
    if kept.2.contains (text e) then kept else (e :: kept.1, kept.2.insert (text e))) ([], {})).1.reverse

/-- The conjunction of `es`, flat as the solver builds it: the operands of an operand that is a
conjunction are its own, an operand is there once, and the conjunction of one operand is that
operand. -/
def mkAnd (es : List Sexp) : Sexp :=
  match distinct (es.flatMap fun e => match e with
    | .expr (.atom "and" :: inner) => inner
    | _ => [e]) with
  | [one] => one
  | flat => app "and" flat
def mkOr (es : List Sexp) : Sexp := app "or" es
def mkImplies (l r : Sexp) : Sexp := app "=>" [l, r]
def mkEq (l r : Sexp) : Sexp := app "=" [l, r]

/-- `e` with `x` in place of the atom `y`, but under the binders of `y` (`forall`, `exists`,
`lambda`, `let`). -/
def substAtom (y : String) (x : Sexp) : Sexp → Sexp
  | .atom a => if a == y then x else .atom a
  | .expr [.atom b, .expr vs, body] =>
    let binds := vs.any fun | .expr (.atom v :: _) => v == y | _ => false
    if (b == "forall" || b == "exists" || b == "lambda" || b == "let") && binds then
      .expr [.atom b, .expr vs, body]
    else .expr [.atom b, substAtom y x (.expr vs), substAtom y x body]
  | .expr es => .expr (es.attach.map fun ⟨e, _⟩ => substAtom y x e)

/-- The sort `T` without its refinements and the names of its components: `(! B …)` is `B`. -/
def erasedSort : Sexp → Sexp
  | .expr (.atom "!" :: B :: _) => erasedSort B
  | .expr (.atom "Tuple" :: cs) => .expr (.atom "Tuple" :: cs.attach.map fun ⟨c, _⟩ => erasedSort c)
  | T => T

/-- `e` without its assumptions: `(assume c b)` is `b`. -/
partial def dropAssumesS : Sexp → Sexp
  | .expr [.atom "assume", _, b] => dropAssumesS b
  | .expr es => .expr (es.map dropAssumesS)
  | e => e

/-- The conjunction of `ps`, flat, without `true` and duplicates, as Inox builds it. -/
def andS (ps : List Sexp) : Sexp :=
  match ((ps.flatMap fun | .expr (.atom "and" :: qs) => qs | q => [q]).filter
      (· != .atom "true")).eraseDups with
  | [] => .atom "true"
  | [q] => q
  | qs => .expr (.atom "and" :: qs)

/-- The predicates `ps` of a chain of refinements followed by the predicate `p` of the next one.
Where `fals` is given, the predicates are those of the typings of the script: `p` without its
assumptions, which Inox asserts on their own, and where `fals` says that `p` may fail (it
assumes, or calls a function that may) and the chain has predicates, Inox checks it only where
they hold: `(ite c p' false)`, where `c` is their conjunction. -/
def refinedStep (fals : Option (Sexp → Bool)) (ps : List Sexp) (p : Sexp) : List Sexp :=
  match fals with
  | some f => if f p && andS ps != .atom "true" then
      ps ++ [.expr [.atom "ite", andS ps, dropAssumesS p, .atom "false"]]
    else ps ++ [dropAssumesS p]
  | none => ps ++ [p]

/-- The predicates of the type `T` at the term `x`, of the refinements of `T` and of its
components, in order: those of a refinement `(! B :var y :restrict p)` are those of `B` then `p`
with `x` in place of `y`; those of a tuple, those of its components at their selections from `x`,
where the names of the components before a component are their selections; there are none for the
integers and the Booleans. -/
def refinedParts (x : Sexp) (fals : Option (Sexp → Bool)) : Sexp → Option (List Sexp)
  | .atom "Int" | .atom "Bool" => some []
  | .expr [.atom "!", B, .atom ":var", .atom y, .atom ":restrict", p] =>
    (refinedParts x fals B).map (refinedStep fals · (substAtom y x p))
  | .expr (.atom "Tuple" :: cs) =>
    let E := erasedSort (.expr (.atom "Tuple" :: cs))
    let sel (i : Nat) : Sexp :=
      .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom (toString i)], E], x]
    -- the predicates of the components, with the names of the components before them, and the
    -- names of all of them
    let step (acc : Option (List Sexp × List (String × Sexp) × Nat)) (c : Sexp) :
        Option (List Sexp × List (String × Sexp) × Nat) := do
      let (ps, σ, i) ← acc
      let (name, qs) ← match c with
        | .expr [.atom "!", B, .atom ":var", .atom y] => do
          pure (some y, ← refinedPartsBase (sel i) B)
        | .expr [.atom "!", B, .atom ":var", .atom y, .atom ":restrict", p] => do
          pure (some y, refinedStep fals (← refinedPartsBase (sel i) B) (substAtom y (sel i) p))
        | c => do pure (none, ← refinedPartsBase (sel i) c)
      -- the names before the component are their selections
      let qs := qs.map fun q => σ.foldl (fun q (n, e) => substAtom n e q) q
      pure (ps ++ qs, (match name with | some y => (y, sel i) :: σ | none => σ), i + 1)
    (cs.foldl step (some ([], [], 0))).map (·.1)
  | _ => none
where
  /-- `refinedParts` of a component, of the integers or the Booleans or a refinement of them. -/
  refinedPartsBase (x : Sexp) : Sexp → Option (List Sexp)
    | .atom "Int" | .atom "Bool" => some []
    | .expr [.atom "!", B, .atom ":var", .atom y, .atom ":restrict", p] =>
      (refinedPartsBase x B).map (refinedStep fals · (substAtom y x p))
    | _ => none

/-- A typing of a value whose meaning is part of the formula: that of an element of a domain,
under a binder (`contract-domain`, `free-domain`, `membership-domain`), unlike that of a free
variable (`free`), which the solutions are typed by. -/
def domainMode : Sexp → Bool
  | .atom m => m.startsWith "\"" && m.endsWith "-domain\""
  | _ => false

/-- The variable whose typing as an element of a domain `m` is, `((as typing!k T) mode x …)`. -/
def domainTypingOf : Sexp → Option String
  | .expr (.expr [.atom "as", .atom a, _] :: mode :: .atom x :: _) =>
    if a.startsWith "typing!" && domainMode mode then some x else none
  | _ => none

/-- The atoms of `e`. -/
partial def atomsS : Sexp → List String
  | .atom a => [a]
  | .expr es => es.flatMap atomsS

/-- The type `T` with the variables of its refinements named by their depth, `_r0`, `_r1`, …:
two types that are the same up to these names are then the same.
The variable of a parameter of a function type or of a component of a tuple type, `(-> T1 … Tn U)`
and `(Tuple T1 … Tn)`, is also that of the later ones, which may depend on it: it is renamed in them
too, and two dependent types that are the same up to these names are then the same as well. -/
partial def alphaType (n : Nat) : Sexp → Sexp
  | .expr [.atom "!", B, .atom ":var", .atom y, .atom ":restrict", p] =>
    let v := s!"_r{n}"
    .expr [.atom "!", alphaType (n + 1) B, .atom ":var", .atom v, .atom ":restrict",
      substAtom y (.atom v) p]
  | .expr [.atom "!", B, .atom ":var", .atom _] =>
    .expr [.atom "!", alphaType (n + 1) B, .atom ":var", .atom s!"_r{n}"]
  | .expr (.atom h :: Ts) =>
    if h == "->" || h == "Tuple" then .expr (.atom h :: alphaDeps n Ts)
    else .expr (.atom h :: Ts.map (alphaType n))
  | .expr es => .expr (es.map (alphaType n))
  | a => a
where
  /-- The types `Ts` of the parameters or components of a dependent type, each with the variable of
  its refinement renamed (`alphaType`), in it and in the types after it. -/
  alphaDeps (n : Nat) : List Sexp → List Sexp
    | [] => []
    | T :: Ts => match T with
      | .expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _]
      | .expr [.atom "!", _, .atom ":var", .atom y] =>
        alphaType n T :: alphaDeps (n + 1) (Ts.map (substAtom y (.atom s!"_r{n}")))
      | _ => alphaType n T :: alphaDeps n Ts

/-- A type of datatype, `(S T1 … Tn)`, whose type arguments are refined somewhere, such as
`(List (! Int :var y :restrict (> y 0)))`: the typing of its values isn't a predicate of
arithmetic, but a recursive one (`typingFnName`). -/
def refinedData : Sexp → Bool
  | .expr (.atom s :: targs@(_ :: _)) =>
    !["!", "Tuple", "->", "Set", "Bag", "Array", "Map", "_", "as"].contains s &&
      (atomsS (.expr targs)).contains ":restrict"
  | _ => false

/-- The hexadecimal digits of the characters of `s`, two per character of code below 256. -/
def hexOf (s : String) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList (s.toList.flatMap fun c => [digit (c.toNat / 16 % 16), digit (c.toNat % 16)])

/-- The text whose hexadecimal digits are `h` (`hexOf`). -/
def unhexOf (h : String) : Option String :=
  let val (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
  let rec go : List Char → Option (List Char)
    | a :: b :: rest => do
      let x ← val a
      let y ← val b
      pure (Char.ofNat (16 * x + y) :: (← go rest))
    | [] => some []
    | _ => none
  (go h.toList).map String.ofList

/-- The name of the function of the query that the typing of the values of a datatype type `T`
whose type arguments are refined is read as (`refinedData`): `typing.` followed by the
hexadecimal digits of `T`, up to the names of the variables of its refinements (`alphaType`). -/
def typingFnName (T : Sexp) : String := "typing." ++ hexOf (text (alphaType 0 T))

/-- The mode of a typing whose meaning leaves out the invariants of the datatypes, which the
unrolling of contracts drops: `contract` and `contract-domain`. -/
def contractMode : Sexp → Bool
  | .atom m => m.startsWith "\"contract"
  | _ => false

/-- The name of the typing symbol of the type `T` in the mode `mode` (`typingSymbol`): that of the
typing function of `T` (`typingFnName`), but in a contract mode (`contractMode`), whose typings
leave out the invariants of the datatypes, `typing.c` followed by the hexadecimal digits of `T`. -/
def typingSymbolName (mode T : Sexp) : String :=
  if contractMode mode then "typing.c" ++ hexOf (text (alphaType 0 T)) else typingFnName T

/-- The type of the typing symbol named `n` (`typingSymbolName`). -/
def typingSymbolType (n : String) : Option String :=
  if n.startsWith "typing.c" then unhexOf (n.drop 8).toString
  else if n.startsWith "typing." then unhexOf (n.drop 7).toString
  else none

/-- The call of the typing symbol of a typing of a value, `((as typing!k T) mode x …)`, at `x`:
the predicate of being a value of `T`, which the query declares as a function to the Booleans and
the intended model interprets as the typing of the input (`Inox.Lowered.typingG`). The typings of
the captures of lambdas, whose further arguments are the functions they order, have none. -/
def typingSymbol : Sexp → Option (Sexp × Sexp)
  | .expr (.expr [.atom "as", .atom a, T] :: mode :: x :: _) =>
    if a.startsWith "typing!" && mode != .atom "\"capture\"" then
      some (.atom (typingSymbolName mode T), x)
    else none
  | _ => none

/-- `e` with `true` in place of each call of one of the functions `fs`. -/
partial def callsTrue (fs : List String) : Sexp → Sexp
  | .expr [.atom f, x] => if fs.contains f then .atom "true" else .expr [.atom f, callsTrue fs x]
  | .expr es => .expr (es.map (callsTrue fs))
  | a => a

/-- `e` with the call of its typing symbol (`typingSymbol`) in place of each typing of a value. -/
partial def typingSymbolCalls : Sexp → Sexp
  | e@(.expr (.expr [.atom "as", .atom a, T] :: rest)) =>
    match typingSymbol e with
    | some (f, x) => .expr [f, typingSymbolCalls x]
    | none => .expr (.expr [.atom "as", .atom a, T] :: rest.map typingSymbolCalls)
  | .expr es => .expr (es.map typingSymbolCalls)
  | a => a

/-- The datatype types with refined type arguments that `e` mentions (`refinedData`). -/
partial def refinedDataTypes : Sexp → List Sexp
  | e@(.expr es) => (if refinedData e then [e] else []) ++ es.flatMap refinedDataTypes
  | _ => []

/-- The datatypes that the declarations `defs` declare: each with its type parameters and its
constructors, each with its fields and their sorts. -/
def datatypeDecls (defs : List Sexp) : List (String × List String × List (String × List (String × Sexp))) :=
  defs.flatMap fun d => match d with
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] =>
      (sorts.zip bodies).filterMap fun (srt, body) => do
        let name ← match srt with
          | .expr [.atom n, _] => some n
          | _ => none
        let (tps, cs) ← match body with
          | .expr [.atom "par", .expr ps, .expr cs] =>
            some (ps.filterMap (fun p => match p with | .atom a => some a | _ => none), cs)
          | .expr cs => some ([], cs)
          | _ => none
        let ctors ← cs.mapM fun (c : Sexp) => match c with
          | .expr (.atom cn :: fs) => (fs.mapM fun (f : Sexp) => match f with
              | .expr [.atom fn, fT] => some (fn, fT)
              | _ => none).map (cn, ·)
          | .atom cn => some (cn, [])
          | _ => none
        pure (name, tps, ctors)
    | _ => []

/-- The sort `T` without its refinements, in its type arguments too. -/
partial def erasedDeep : Sexp → Sexp
  | .expr (.atom "!" :: B :: _) => erasedDeep B
  | .expr es => .expr (es.map erasedDeep)
  | a => a

/-- `e` with each atom of `σ` replaced. -/
partial def substAtoms (σ : List (String × Sexp)) : Sexp → Sexp
  | .atom a => (σ.lookup a).getD (.atom a)
  | .expr es => .expr (es.map (substAtoms σ))

/-- The invariants of the datatypes that the declarations `defs` state: the datatype, its type
parameters, the variable of the invariant and its body. -/
def datatypeInvariants (defs : List Sexp) : List (String × List String × String × Sexp) :=
  let nameOf : Sexp → Option String
    | .expr (.atom S :: _) | .atom S => some S
    | _ => none
  defs.filterMap fun
    | .expr [.atom "datatype-invariant", .expr [.atom "par", .expr ps, .atom x, T, body]] =>
      (nameOf T).map (·, ps.filterMap (fun p => match p with | .atom a => some a | _ => none), x, body)
    | .expr [.atom "datatype-invariant", .atom x, T, body] => (nameOf T).map (·, [], x, body)
    | _ => none

/-- The datatype of a type of datatype and its type arguments, `(S T1 … Tn)` or `S`. -/
def dataTypeOf : Sexp → Option (String × List Sexp)
  | .expr (.atom S :: args) => some (S, args)
  | .atom S => some (S, [])
  | _ => none

/-- The constructor that `e` tests its argument of, if it is such a test. -/
def testerOf : Sexp → Option String
  | .expr [.expr [.atom "_", .atom "is", .atom c], _] => some c
  | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom c], _], _] => some c
  | _ => none

/-- The operators whose value is a function of the values of their operands: those of arithmetic,
comparisons and logic, and those on strings, sets, bags, arrays, and function values (`@`). -/
def invariantOps : List String :=
  ["and", "or", "not", "=>", "ite", "=", "<", ">", "<=", ">=", "+", "-", "*", "div", "mod", "/",
    "str.++", "str.len", "str.substr", "member", "subset", "union", "intersection", "setminus",
    "insert", "select", "store", "bag.multiplicity", "bag.insert", "bag.union", "bag.intersection",
    "bag.difference", "@", "tuple"]

/-- The invariant `e`, of the datatype value `x`, with the calls of the functions of `defs`, each with
its parameters and its body, inlined, `n` deep. It is none unless `e` is then made of literals, the
operators of `invariantOps`, selections of `fields`, of the components of tuples and tests of
constructors, where `x` is only ever the value of a selection or of a test: such an invariant is an
expression of the fields of the value. -/
def invariantForm (defs : String → Option (List String × Sexp)) (fields : List String) (n : Nat)
    (x : String) (e : Sexp) : Option Sexp :=
  let bare (a : Sexp) : Bool := a == .atom x
  -- an operator, maybe of a type `(as op T)`
  let isOp : Sexp → Bool
    | .atom op | .expr [.atom "as", .atom op, _] => invariantOps.contains op
    | _ => false
  -- a selection of a component of a tuple
  let isTupSel : Sexp → Bool
    | .expr [.atom "_", .atom "tuple.select", _]
    | .expr [.atom "as", .expr [.atom "_", .atom "tuple.select", _], _] => true
    | _ => false
  -- a selection of a field
  let isField : Sexp → Bool
    | .atom f | .expr [.atom "as", .atom f, _] => fields.contains f
    | _ => false
  -- the operation `h` of the operands `args'`: `x` is only the operand of a selection of a field or
  -- of a test of a constructor
  let node (h : Sexp) (args' : List Sexp) : Option Sexp :=
    match args' with
    | [a] =>
      if isField h || (testerOf (.expr [h, .atom x])).isSome || ((isTupSel h || isOp h) && !bare a)
      then some (.expr [h, a]) else none
    | _ => if isOp h && !args'.any bare then some (.expr (h :: args')) else none
  -- the values of the parameters of the function whose body is read
  let rec go (n : Nat) (σ : List (String × Sexp)) : Nat → Sexp → Option Sexp
    | 0, _ => none
    | _ + 1, .atom a => (σ.lookup a).orElse fun _ =>
      if a == "true" || a == "false" || a.all Char.isDigit then some (.atom a) else none
    | k + 1, .expr (h :: args) => do
      let args' ← args.mapM (go n σ k)
      match h, n with
      | .atom op, n + 1 =>
        match defs op with
        | some (ps, body) => if ps.length == args'.length then go n (ps.zip args') 1000 body else none
        | none => node h args'
      | _, _ => node h args'
    | _, _ => none
  termination_by k => (n, k)
  match go n [(x, .atom x)] 1000 e with
  | some (.atom y) => if y == x then none else some (.atom y)
  | r => r

/-- The invariant `e` (`invariantForm`) at a value of the constructor `c`: the tests of the constructor
have their truth, and the operands that it decides are left out. -/
partial def invariantAt (c : String) (e : Sexp) : Sexp :=
  let tt : Sexp := .atom "true"
  let ff : Sexp := .atom "false"
  let truth (b : Bool) := if b then tt else ff
  -- the operands of a conjunction, or of a disjunction, whose unit is `u`
  let rec junction (u z : Sexp) : List Sexp → List Sexp
    | [] => []
    | e :: es =>
      let e := invariantAt c e
      if e == z then [z] else if e == u then junction u z es else e :: junction u z es
  let make (op : String) (u : Sexp) : List Sexp → Sexp
    | [] => u
    | [e] => e
    | es => .expr (.atom op :: es)
  match testerOf e with
  | some d => truth (d == c)
  | none => match e with
    | .expr (.atom "and" :: es) => make "and" tt (junction tt ff es)
    | .expr (.atom "or" :: es) => make "or" ff (junction ff tt es)
    | .expr [.atom "not", a] =>
      let a := invariantAt c a
      if a == tt then ff else if a == ff then tt else .expr [.atom "not", a]
    | .expr [.atom "=>", a, b] =>
      let a := invariantAt c a
      if a == ff then tt else if a == tt then invariantAt c b else .expr [.atom "=>", a, invariantAt c b]
    | .expr [.atom "ite", g, a, b] =>
      let g := invariantAt c g
      if g == tt then invariantAt c a else if g == ff then invariantAt c b
      else .expr [.atom "ite", g, invariantAt c a, invariantAt c b]
    | .expr (h :: es) => .expr (h :: es.map (invariantAt c))
    | e => e

/-- The type `T` and the types of the fields of the datatypes of `decls` in them, `n` deep: those that
`T` is, or that the fields of its values are of, at their type arguments. -/
def reachedTypes (decls : List (String × List String × List (String × List (String × Sexp))))
    (n : Nat) (T : Sexp) : List Sexp :=
  let fields (T : Sexp) : List Sexp := match dataTypeOf T with
    | some (S, args) => match decls.find? (·.1 == S) with
      | some (_, tps, ctors) => ctors.flatMap fun (_, fs) =>
        fs.map fun (_, U) => substAtoms (tps.zip args) U
      | none => []
    | none => []
  let add (acc Ts : List Sexp) : List Sexp :=
    Ts.foldl (fun acc T => if acc.contains T then acc else T :: acc) acc
  (List.range n).foldl (fun acc _ => add acc (acc.flatMap fields)) [T]

/-- Whether the values of the type `T` of a datatype of `decls` have to satisfy an invariant of
`invs`, that of its datatype or of the datatype of a field, `n` deep. -/
def invariantData (decls : List (String × List String × List (String × List (String × Sexp))))
    (invs : List (String × List String × String × Sexp)) (n : Nat) (T : Sexp) : Bool :=
  !invs.isEmpty && (reachedTypes decls n T).any fun T => match dataTypeOf T with
    | some (S, _) => invs.any (·.1 == S)
    | none => false

/-- Whether the values of the type `T` of a datatype of `decls` hold function values with contracts:
the type of a field, `n` deep, mentions functions and refinements. -/
def contractData (decls : List (String × List String × List (String × List (String × Sexp))))
    (n : Nat) (T : Sexp) : Bool :=
  (reachedTypes decls n T).any fun U =>
    let as := atomsS U
    as.contains "->" && as.contains ":restrict"

/-- Whether the type `T` has sets, maps, tuples or datatypes whose type arguments have refinements. -/
partial def refinedArgs : Sexp → Bool
  | .expr es => (match es with
      | .atom c :: ps => c != "!" && c != "->" && (ps.flatMap atomsS).contains ":restrict"
      | _ => false) || es.any refinedArgs
  | _ => false

/-- Whether the values of the type `T` of a datatype of `decls` hold collections, tuples or datatypes of
values with refinements: the type of a field, `n` deep, is of such (`refinedArgs`). The sorts of the
fields of the session only have the refinements of the value of a field itself. -/
def collData (decls : List (String × List String × List (String × List (String × Sexp))))
    (n : Nat) (T : Sexp) : Bool :=
  (reachedTypes decls n T).any refinedArgs

/-- Whether the values of the type `T` of a datatype of `decls` have rounding modes or floating-point
numbers in them, those of a field, `n` deep, included, but not those that function values take or
return. They are lowered to their codes and bits, and not every code is of a rounding mode, nor all
bits of a floating-point number, as there is one NaN. -/
def codedData (decls : List (String × List String × List (String × List (String × Sexp))))
    (n : Nat) (T : Sexp) : Bool :=
  (reachedTypes decls n T).any fun U =>
    let as := atomsS U
    !as.contains "->" && ["RoundingMode", "FloatingPoint", "Float16", "Float32", "Float64",
      "Float128"].any as.contains

/-- The types of the variables of the quantifiers in `e`. -/
partial def binderTypes : Sexp → List Sexp
  | .expr es => (match es with
      | [.atom q, .expr bs, _] => if q == "forall" || q == "exists" then bs.filterMap fun b => match b with
          | .expr [.atom _, T] => some T
          | _ => none
        else []
      | _ => []) ++ es.flatMap binderTypes
  | _ => []

/-- The types of the variables of the quantifiers that `e` states where it holds: of the universal
ones there, and of the existential ones of its negation. The symbols that `defs` defines stand for
their definitions, and those of the other operands of Booleans, such as those of equalities, are
stated both ways. The counterexample of a quantifier that is negated is a value of its type, so
nothing has to say which values are. Each symbol is read once for each way that it is stated: as
the definitions share symbols, their paths may be exponentially many. -/
partial def statedTypes (defs : List (String × Sexp)) (e : Sexp) : List Sexp :=
  ((go (some true) e).run (∅, [])).2.2.reverse
where
  /-- Adds the types of `e`, which holds, doesn't, or is stated both ways if `pos` is `none`, to
  those found, and its symbols to those read. -/
  go (pos : Option Bool) : Sexp → StateM (Std.HashSet (String × Option Bool) × List Sexp) Unit
    | .atom a => do
      let some d := defs.lookup a | return
      let (seen, _) ← get
      if seen.contains (a, pos) || seen.contains (a, none) then return
      modify fun (seen, Ts) => (seen.insert (a, pos), Ts)
      go pos d
    | .expr [.atom "not", e] => go (pos.map (!·)) e
    | .expr [.atom "=>", a, b] => do go (pos.map (!·)) a; go pos b
    | .expr [.atom "ite", c, a, b] => do go none c; go pos a; go pos b
    | .expr (.atom "and" :: es) | .expr (.atom "or" :: es) => es.forM (go pos)
    | .expr [.atom "forall", .expr bs, e] => do
      if pos != some false then add bs
      go pos e
    | .expr [.atom "exists", .expr bs, e] => do
      if pos != some true then add bs
      go pos e
    | .expr es => es.forM (go none)
  /-- Adds the types of the binders `bs`. -/
  add (bs : List Sexp) : StateM (Std.HashSet (String × Option Bool) × List Sexp) Unit :=
    modify fun (seen, Ts) => (seen, bs.foldl (fun Ts b => match b with
      | .expr [.atom _, T] => T :: Ts
      | _ => Ts) Ts)

/-- The body of the typing function of the datatype type `T`, with refined type arguments or with
values that have to satisfy invariants of `invs` (`invariantData`), at the
variable `x`, in the syntax of the sources, as Inox unfolds its typing: for each constructor of
its datatype with something to check, in order, whether `x` is of it, and then the predicates of its
fields at their selections from `x`, those of their refinements (`refinedParts`) and the calls of
the typing functions of the fields of datatype types with refined type arguments or invariants, and
the invariant of the datatype at `x`; `true` for the
other constructors. The datatype types of these fields follow. -/
def typingBody (decls : List (String × List String × List (String × List (String × Sexp))))
    (invs : List (String × List String × String × Sexp))
    (T x : Sexp) : Option (Sexp × List Sexp) := do
  let (S, args) ← dataTypeOf T
  let (_, tps, ctors) ← decls.find? (·.1 == S)
  if tps.length != args.length then none
  let erased := erasedDeep T
  let σ := tps.zip args
  let inv := (invs.filter (·.1 == S)).map fun (_, ps, y, body) =>
    substAtom y x (substAtoms (ps.zip (args.map erasedDeep)) body)
  let branches ← ctors.mapM fun (c, fs) => do
    let guards ← fs.mapM fun (f, fT) => do
      let U := substAtoms σ fT
      let sel := Sexp.expr [.expr [.atom "as", .atom f, erased], x]
      match refinedParts sel none U with
      | some ps => pure (ps, [])
      | none =>
        if refinedData U || invariantData decls invs 100 U then
          pure ([app (typingFnName U) [sel]], [U])
        else pure ([], [])
    let ps := guards.flatMap (·.1) ++ (inv.map (invariantAt c)).filter (· != .atom "true")
    let nested := guards.flatMap (·.2)
    let tester := Sexp.expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom c], erased], x]
    pure (tester, ps, nested)
  let body := branches.foldr (fun (tester, ps, _) rest => match ps with
    | [] => rest
    | [p] => app "ite" [tester, p, rest]
    | ps => app "ite" [tester, app "and" ps, rest]) (.atom "true")
  pure (body, branches.flatMap (·.2.2))

/-- The variables of a quantifier whose body `(=> p b)` is guarded by their typings as elements
of a domain, as Inox writes some: `p` is such a typing, or a conjunction of such typings. -/
def guardedVars : Sexp → List String
  | .expr [.atom "=>", .expr (.atom "and" :: ps), _] => ps.filterMap domainTypingOf
  | .expr [.atom "=>", p, _] => (domainTypingOf p).toList
  | _ => []

/-- The bits of the hexadecimal literal `a`, `#x...`. -/
def hexBits (a : String) : Option String :=
  if a.startsWith "#x" && a.length > 2 then
    let digits := (a.drop 2).toString.toList
    if digits.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F') then
      some (String.join (digits.map fun c =>
        let v := if c.isDigit then c.toNat - '0'.toNat
          else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else c.toNat - 'A'.toNat + 10
        String.ofList ((List.range 4).reverse.map fun i => if (v >>> i) % 2 == 1 then '1' else '0')))
    else none
  else none

/-- `e` with its testers `((_ is C) e)` and `(is-C e)` as cvc5 prints them in its proofs,
`(is C e)`, likewise its extractions and extensions of bit-vectors `((_ extract i j) e)` as
`(extract i j e)` and its conversions of floating-point numbers `((_ to_fp e s) rm x)` as
`(to_fp e s rm x)`, the conversions between bit-vectors and integers by their names of SMT-LIB 2.7,
hexadecimal literals in binary, the insertion of several elements into a set
`(set.insert a b s)` as the insertions of each `(set.insert a (set.insert b s))`, and otherwise
as it is. -/
partial def testers : Sexp → Sexp
  | .expr (.atom "set.insert" :: a :: b :: c :: rest) =>
    .expr [.atom "set.insert", testers a, testers (.expr (.atom "set.insert" :: b :: c :: rest))]
  | .expr (.expr [.atom "_", .atom "is", c] :: args) => .expr (.atom "is" :: c :: args.map testers)
  | .expr [.expr (.atom "_" :: .atom "int2bv" :: indices), x] =>
    .expr (.atom "int_to_bv" :: indices ++ [testers x])
  | .expr [.atom "bv2nat", x] => .expr [.atom "ubv_to_int", testers x]
  | .atom a => match hexBits a with
    | some bits => .atom ("#b" ++ bits)
    | none => .atom a
  | .expr [.expr (.atom "_" :: .atom "extract" :: indices), x] =>
    .expr (.atom "extract" :: indices ++ [testers x])
  | .expr [.expr (.atom "_" :: .atom "zero_extend" :: indices), x] =>
    .expr (.atom "zero_extend" :: indices ++ [testers x])
  | .expr [.expr (.atom "_" :: .atom "sign_extend" :: indices), x] =>
    .expr (.atom "sign_extend" :: indices ++ [testers x])
  | .expr (.expr (.atom "_" :: .atom op :: indices) :: args) =>
    if ["to_fp", "to_fp_unsigned", "fp.to_sbv", "fp.to_ubv"].contains op then
      .expr (.atom op :: indices ++ args.map testers)
    else .expr (.expr (.atom "_" :: .atom op :: indices) :: args.map testers)
  | .expr (.atom op :: args) =>
    if op.startsWith "is-" then .expr (.atom "is" :: .atom (op.drop 3).toString :: args.map testers)
    else .expr (.atom op :: args.map testers)
  | .expr items => .expr (items.map testers)

/-- The conjunction (`op` is `and`, `unit` is `true`, `zero` is `false`) or disjunction of `es`
as scala-smtlib's `and` and `or` build it: `zero` if an operand is `zero`, and otherwise its one
operand other than `unit`, or `unit` if it has none; with several such operands, all of `es`, `unit`
ones too. -/
def junction (op : String) (unit zero : Sexp) (es : List Sexp) : Sexp :=
  if es.any (text · == text zero) then zero
  else match es.filter (text · != text unit) with
    | [] => unit
    | [one] => one
    | _ => app op es

/-- `e` with its conjunctions and disjunctions built as the solver builds them (`junction`), and its
sums and products without the parentheses of sums in sums and products in products, from
the inside out: an instance of a template, whose parameters may have the values `true` or `false`,
or sums, is the template's clauses with the values, which the solver prints with its constructors. They
only drop operands that are units, or keep a zero alone, or associate, so the clause means what it did. -/
partial def simplified : Sexp → Sexp
  | .expr (.atom "and" :: es) => junction "and" tt ff (es.map simplified)
  | .expr (.atom "or" :: es) => junction "or" ff tt (es.map simplified)
  | .expr (.atom op :: es) =>
    let es := es.map simplified
    if ["+", "*", "bvadd", "bvmul"].contains op then
      .expr (.atom op :: es.flatMap fun
        | .expr (.atom op' :: es') => if op' == op then es' else [.expr (.atom op' :: es')]
        | e => [e])
    else .expr (.atom op :: es)
  | .expr items => .expr (items.map simplified)
  | atom => atom

/-- `e` where each symbol that `values` has is its value, and each of the `terms`, by its text,
is its own. -/
partial def substitute (values : Std.HashMap String Sexp) (terms : List (String × Sexp) := []) : Sexp → Sexp
  | .atom a => (values.get? a).getD (.atom a)
  | .expr items =>
    match if terms.isEmpty then none else terms.lookup (text (.expr items)) with
    | some value => value
    | none => .expr (items.map (substitute values terms))

/-- The symbols of `e`. -/
partial def symbols : Sexp → List String
  | .atom a => [a]
  | .expr items => items.flatMap symbols

/-- The names that the binders of `e` bind, and all the symbols of a `match`, whose patterns
bind names. -/
partial def boundNames : Sexp → List String
  | e@(.expr (.atom "match" :: _)) => symbols e
  | .expr [.atom k, .expr decls, body] =>
    if ["let", "forall", "exists", "lambda", "choose"].contains k then
      decls.filterMap (fun d => match d with | .expr (.atom x :: _) => some x | _ => none) ++
        decls.flatMap boundNames ++ boundNames body
    else decls.flatMap boundNames ++ boundNames body
  | .expr items => items.flatMap boundNames
  | .atom _ => []

/-- `e` with each `let` replaced by its body with the terms of its bindings for its variables,
as in SMT-LIB, where terms always have a value. A `let` whose body binds a name of a symbol of
its terms, which the substitution would capture, or one of its own variables, stays. -/
partial def inlined : Sexp → Sexp
  | .expr [.atom "let", .expr bindings, body] =>
    let pairs := bindings.filterMap fun b => match b with
      | .expr [.atom x, v] => some (x, inlined v)
      | _ => none
    let inner := inlined body
    let names := pairs.map (·.1) ++ pairs.flatMap (fun (_, v) => symbols v)
    if pairs.length != bindings.length || (boundNames inner).any names.contains then
      .expr [.atom "let", .expr (pairs.map fun (x, v) => .expr [.atom x, v]), inner]
    else substitute (Std.HashMap.ofList pairs) [] inner
  | .expr items => .expr (items.map inlined)
  | atom => atom

end Inox
