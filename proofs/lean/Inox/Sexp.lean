/- Copyright 2009-2026 EPFL, Lausanne -/
import Logos.Sexp
import Std.Data.HashMap
import Std.Data.HashSet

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
variable (`free`), which the solutions are typed by (`Inox.TypedSolutions`). -/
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

/-- The body of the typing function of the datatype type `T` with refined type arguments at the
variable `x`, in the syntax of the sources, as Inox unfolds its typing: for each constructor of
its datatype of fields to check, in order, whether `x` is of it, and then the predicates of its
fields at their selections from `x`, those of their refinements (`refinedParts`) and the calls of
the typing functions of the fields of datatype types with refined type arguments; `true` for the
other constructors. The datatype types of these fields follow. -/
def typingBody (decls : List (String × List String × List (String × List (String × Sexp))))
    (T x : Sexp) : Option (Sexp × List Sexp) := do
  let (S, args) ← match T with
    | .expr (.atom S :: args) => some (S, args)
    | _ => none
  let (_, tps, ctors) ← decls.find? (·.1 == S)
  if tps.length != args.length then none
  let erased := erasedDeep T
  let σ := tps.zip args
  let branches ← ctors.mapM fun (c, fs) => do
    let guards ← fs.mapM fun (f, fT) => do
      let U := substAtoms σ fT
      let sel := Sexp.expr [.expr [.atom "as", .atom f, erased], x]
      match refinedParts sel none U with
      | some ps => pure (ps, [])
      | none => if refinedData U then pure ([app (typingFnName U) [sel]], [U]) else pure ([], [])
    let ps := guards.flatMap (·.1)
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

/-- `e` with its conjunctions and disjunctions built as the solver builds them (`junction`), from
the inside out: an instance of a template, whose parameters may have the values `true` or `false`,
is the template's clauses with the values, which the solver prints with its constructors. They
only drop operands that are units, or keep a zero alone, so the clause means what it did. -/
partial def simplified : Sexp → Sexp
  | .expr (.atom "and" :: es) => junction "and" tt ff (es.map simplified)
  | .expr (.atom "or" :: es) => junction "or" ff tt (es.map simplified)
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
