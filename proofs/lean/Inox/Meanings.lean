/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
import all Logos.Sexp

@[expose] public section


/-!
# The meanings of the symbols of a template

A template's clauses name, besides its parameters, local symbols: the blockers of its branches,
the results of its expressions, the values of its nested calls and constructors. Each has a
meaning, a term over the template's parameters. `meanings` reads them as the source check of the
Scala checker (`inox.certificates.Sources`) does:

- the source's `where` gives the meanings of the symbols whose clauses are guarded several times,
  such as the result of an `ite`, an `and` or an `or`, a merged call, or the typing of a value;
- a blocker means the conditions of its path: `(and p c)` for `(= b (and p c))`, `(= (and p c) b)`,
  `(= b p)` where `b` is a path with no condition of its own, or `(=> p (= b c))` where `b` is the
  blocker of clauses of its own; `false` for `(= b false)`; `(or b1 b2 ..)` for a merge
  `(= (or b1 b2 ..) b)`;
- failing these, a symbol that one clause `(=> b (= v t))` (or `(=> b (= t v))`) defines means `t`.

The template generator gives the meanings of the blockers, the failure literals and the symbols
of `let`s in the `where` too, so that the shapes of the clauses are only read for those of older
certificates and for the symbols that the source leaves out, such as the literal of the
instances of a quantifier.

The typing of a set has no such meaning: it names an element and a rest of the set, which are
any when the set is not empty. `setTyping` reads them as the element that `set.choose` gives and
the others, which makes the typing true.

Symbols in a meaning are replaced by theirs. A symbol defined from itself, such as an element of a
set that is a union with it, has no meaning, nor has one defined several times, nor has an element
of a set that is a set in turn, whose typing says that it is the union of an element and a rest.

Nothing relies on this for soundness: the meanings are definitions of fresh symbols, which
`Inox/Instances.lean` checks as any other, and the clauses of an instance are checked once they
are substituted.
-/

namespace Inox.Meanings

open Logos (Sexp)

/-- The atoms of `e`. -/
partial def atoms : Sexp → List String
  | .atom a => [a]
  | .expr es => es.flatMap atoms

/-- `e` without the assumptions of the source, `(assume c v)` being `v`. -/
partial def unassumed : Sexp → Sexp
  | .expr [.atom "assume", _, v] => unassumed v
  | .expr es => .expr (es.map unassumed)
  | a => a

/-- `e` has the assumption of the invariant of a datatype as a call of the function of the
invariant, `(assume (inv$T v) v)`, as the construction of a value whose invariant is a proposition. -/
partial def invAssumed : Sexp → Bool
  | .expr [.atom "assume", .expr (.atom f :: _), _] => f.startsWith "inv$"
  | .expr es => es.any invAssumed
  | _ => false

/-- `e` with `(ite c a a)` as `a`. -/
partial def collapse : Sexp → Sexp
  | .expr es => match es.map collapse with
    | [.atom "ite", c, a, b] => if a == b then a else .expr [.atom "ite", c, a, b]
    | es => .expr es
  | a => a

/-- The meanings of the element and the rest that the typing `t` of a set `x` names, where `x` is
an element of a set that is itself a set, or a component of a tuple:
`(ite (= x empty) true (assume (= x (set.union {e} rest)) c))`, inline in the typing of the outer
set or of the tuple, the element that `set.choose` gives of `x` and the others, and those of the
sets in the conjuncts of `c`, where the elements of `x` are sets in turn. -/
partial def innerSplits (x : Sexp) : Sexp → List (String × Sexp)
  | .expr [.atom "ite", .expr [.atom "=", x0, empty], .atom "true",
      .expr [.atom "assume",
        .expr [.atom "=", x', .expr [.atom "set.union", one, .atom rest]], c]] =>
    let elem := match one with
      | .expr [.atom "set.insert", .atom e, empty'] => if empty' == empty then some e else none
      | .expr [.atom "set.singleton", .atom e] => some e
      | _ => none
    match elem with
    | some e =>
      let xs := atoms x
      if x0 == x && x' == x && !xs.contains e && !xs.contains rest && e != rest then
        let ch := app "set.choose" [x]
        let inner := match c with
          | .expr (.atom "and" :: ts) => ts.flatMap (innerSplits (.atom e))
          | t => innerSplits (.atom e) t
        [(e, ch), (rest, app "set.minus" [x, app "set.singleton" [ch]])] ++ inner
      else []
    | none => []
  | _ => []

/-- `innerSplits` of a conjunct `t` of a typing, for the set that `t` is the typing of, where it is
not a symbol, as a component of a tuple. -/
def partSplits (t : Sexp) : List (String × Sexp) :=
  match t with
  | .expr [.atom "ite", .expr [.atom "=", x@(.expr _), _], _, _] => innerSplits x t
  | _ => []

/-- What a meaning `(l, r)` that the source gives says, if it is that of the typing of a set: `l`
is a marker of the typing of `x`, and `r` is
`(ite (= x empty) true (assume (= x (set.union {e} rest)) l'))`, where `l'` is `l` of `rest`, or,
where the elements have typings of their own, a conjunction of the typings of `e` with `l` of
`rest`: the refinement of `e`, or of its components where it is a tuple, which name `e` through
local symbols, or the typing of `e` and of its reads where it is a set.
Such a typing is true of each set, with an element of `x` for `e` and the others for `rest` when
`x` is not empty. This gives the meanings of the two markers, `true` (where the typing of `e` is
one conjunct that names `e`, or there is none), and those of `e` and `rest`:
the element that `set.choose` gives of `x`, and `x` without it, and those of the element and the
rest that the typing of `e` names where `e` is a set (`innerSplits`). -/
def setTyping0 : Sexp × Sexp → Option (List (Sexp × Sexp) × List (String × Sexp))
  | (l@(.expr _), .expr [.atom "ite", .expr [.atom "=", .atom x, empty], .atom "true",
      .expr [.atom "assume",
        .expr [.atom "=", .atom x', .expr [.atom "set.union", one, .atom rest]], l']]) =>
    let elem := match one with
      | .expr [.atom "set.insert", .atom e, empty'] => if empty' == empty then some e else none
      | .expr [.atom "set.singleton", .atom e] => some e
      | _ => none
    match elem with
    | some e =>
      let lr := substitute (Std.HashMap.ofList [(x, .atom rest)]) [] l
      -- the typing of the rest, or, where the elements have typings of their own, its
      -- conjunction with the typing `t` of `e`, which is `l` with `e` for `x` and the type of the
      -- elements for that of the set
      let elemTy : Option (List Sexp) := match l' with
        | .expr (.atom "and" :: ts@(_ :: _ :: _)) =>
          let ts' := ts.filter (· != lr)
          if ts'.length + 1 == ts.length then some ts' else none
        | _ => none
      if x' == x && e != x && rest != x && e != rest && (l' == lr || elemTy.isSome) then
        let c := app "set.choose" [.atom x]
        -- the markers are `true` where the typing of `e` is one conjunct that names it, as the
        -- typings were read before the elements that are tuples or sets; otherwise only the
        -- meanings of the symbols are given
        let elemTrue := match elemTy with
          | some [t] => if (atoms t).contains e then [(t, tt)] else []
          | _ => []
        let markers := if l' == lr || !elemTrue.isEmpty then [(l, tt), (l', tt)] ++ elemTrue
          else []
        some (markers,
          [(e, c), (rest, app "set.minus" [.atom x, app "set.singleton" [c]])] ++
            (elemTy.getD []).flatMap (innerSplits (.atom e)))
      else none
    | none => none
  | _ => none

/-- `setTyping0`, or, where the typing of a set, free or in the domain of a quantifier, whose
elements have typings of their own is in conjunction with the typing of the values that the formula
reads from it, `(and r reads)`, the meanings of its element and its rest that `setTyping0` gives
of `r`. Its markers keep theirs: the typing of the reads is not true of each set. Failing these,
where the typing is of a value that has sets as components, such as a tuple, the meanings of the
elements and the rests that the typings of these sets name, inline in it (`partSplits`), and no
markers. -/
def setTyping : Sexp × Sexp → Option (List (Sexp × Sexp) × List (String × Sexp))
  | (l@(.expr _), r@(.expr (.atom "and" :: cs))) =>
    let whole := match cs with
      | [r0@(.expr (.atom "ite" :: _)), .expr _] =>
        (setTyping0 (l, r0)).map fun (_, symbols) => ([], symbols)
      | _ => none
    whole <|> parts (cs.flatMap partSplits) <|> setTyping0 (l, r)
  | p@(.expr _, r) => setTyping0 p <|> parts (partSplits r)
  | _ => none
where
  parts (symbols : List (String × Sexp)) : Option (List (Sexp × Sexp) × List (String × Sexp)) :=
    if symbols.isEmpty then none else some ([], symbols)

/-- What the clauses of a template state of its local symbols. -/
structure Shape where
  /-- the meanings that the source gives -/
  given : Std.HashMap String Sexp
  /-- the path of each blocker -/
  blockers : Std.HashMap String Sexp := {}
  /-- the terms that the clauses define each other symbol as -/
  definitions : Std.HashMap String (List Sexp) := {}

/-- Reads the clauses of a template: `free` are its local symbols whose meanings the source doesn't
give, `call` is the call of its source, if it is a function. -/
def Shape.of (start : String) (free : String → Bool) (givenMeanings : Std.HashMap String Sexp)
    (call : Option Sexp) (body : List Sexp) : Shape := Id.run do
  let mut blockers : Std.HashMap String Sexp := {}
  let mut guarded : Array (String × Sexp) := #[]
  let mut aliases : Array (String × String) := #[]
  for clause in body do
    match clause with
    | .expr [.atom "=", rhs@(.expr [.atom "and", .atom _, _]), .atom b] =>
      if free b && !blockers.contains b then blockers := blockers.insert b rhs
    | .expr [.atom "=", .atom b, rhs@(.expr (.atom "and" :: .atom _ :: _ :: _))] =>
      if free b && !blockers.contains b then blockers := blockers.insert b rhs
    | .expr [.atom "=", .atom b, .atom "false"] =>
      if free b && !blockers.contains b then blockers := blockers.insert b ff
    | .expr [.atom "=", rhs@(.expr (.atom "or" :: _)), .atom m] =>
      if free m && !blockers.contains m then blockers := blockers.insert m rhs
    | .expr [.atom "=", .atom b, .atom m] => aliases := aliases.push (b, m)
    | .expr [.atom "=>", .atom b, c] => guarded := guarded.push (b, c)
    | _ => pure ()
  -- `(= b m)`: the blocker `b` of a path with no condition of its own, below `m`, or the reverse
  for (b, m) in aliases do
    let defined (a : String) := a == start || blockers.contains a
    if defined m && free b && !defined b then blockers := blockers.insert b (.atom m)
    else if defined b && free m && !defined m then blockers := blockers.insert m (.atom b)
  -- `(=> b (= p c))` with `p` the blocker of clauses of its own: the blocker of that condition
  let guards : Std.HashSet String := Std.HashSet.ofList (guarded.toList.map (·.1))
  for (b, clause) in guarded do
    if let .expr [.atom "=", .atom p, c] := clause then
      if guards.contains p && free p && p != b && !blockers.contains p && !(atoms c).contains p then
        blockers := blockers.insert p (app "and" [.atom b, c])
  let definable (e : Sexp) : Bool := match e with
    | .atom a => free a && !blockers.contains a && a != start
    | _ => false
  let mut definitions : Std.HashMap String (List Sexp) := {}
  for (_, clause) in guarded do
    match clause with
    -- what the typing of a set `v` splits it into is what its element and its rest are, not what
    -- `v` is, where `v` is an element of a set in turn, or an argument that Inox names where a function
    -- value isn't of its type, whose element is the one that `set.choose` gives of it (`setTyping`)
    | .expr [.atom "=", .atom v, .expr [.atom "set.union", .expr [.atom "set.insert", .atom e, _], .atom r]] =>
      if definable (.atom e) && definable (.atom r) ||
          givenMeanings.get? e == some (app "set.choose" [.atom v]) then continue
    | _ => pure ()
    match clause with
    | .expr [.atom "=", v@(.atom a), t] =>
      if definable v && !(atoms t).contains a then
        definitions := definitions.insert a (definitions.getD a [] ++ [t])
      else if let .atom w := t then
        if definable t && !definable v && call != some v && !givenMeanings.contains a then
          definitions := definitions.insert w (definitions.getD w [] ++ [v])
    | .expr [.atom "=", t, .atom v] =>
      if definable (.atom v) && !definable t && !(atoms t).contains v && call != some t &&
          !(match t with | .atom a => givenMeanings.contains a | _ => false) then
        definitions := definitions.insert v (definitions.getD v [] ++ [t])
    | _ => pure ()
  return { given := givenMeanings, blockers, definitions }

mutual

/-- The meaning of `v`, if it has one; `visiting` are the symbols whose meanings are being found,
which a meaning can't mention. -/
partial def Shape.meaning (s : Shape) (visiting : List String) (v : String) : Option Sexp :=
  if visiting.contains v then none else
  let vis := v :: visiting
  match s.given.get? v, s.blockers.get? v, s.definitions.get? v with
  | some m, _, _ => s.expand vis m
  | none, some path, _ => s.expand vis path
  | none, none, some [t] => s.expand vis t
  | _, _, _ => none

/-- `e` with each symbol that has a meaning replaced by it; none where a symbol of `e` is defined
from itself. -/
partial def Shape.expand (s : Shape) (visiting : List String) : Sexp → Option Sexp
  | .atom a =>
    if visiting.contains a then none
    else if s.given.contains a || s.blockers.contains a || s.definitions.contains a then
      some ((s.meaning visiting a).getD (.atom a))
    else some (.atom a)
  | .expr es => (es.mapM (s.expand visiting)).map .expr

end

/-- The meaning of each local symbol of a template that has one, in the order of `locals`: the
template's start is its first parameter, `givenMeanings` are the meanings that its source's `where`
gives of its symbols, with the meanings of the source's markers in place, and `call` is the call of
its source, if it is a function. The source's assumptions are left out of the meanings, `(assume c v)`
being `v`. -/
def meanings (params : List Sexp) (locals : List String) (body : List Sexp)
    (givenMeanings : List (String × Sexp)) (call : Option Sexp) : List (String × Sexp) :=
  match params with
  | .atom start :: _ =>
    let localSet := Std.HashSet.ofList locals
    let givenMap := Std.HashMap.ofList (givenMeanings.filterMap fun (v, m) =>
      -- the meaning of the construction of a value whose invariant is a proposition, with its lets in place,
      -- as the clauses have it, with no binder, where they read it
      if localSet.contains v then some (v, if invAssumed m then inlined (unassumed m) else unassumed m)
      else none)
    let s :=
      Shape.of start (fun a => localSet.contains a && !givenMap.contains a) givenMap call body
    locals.filterMap fun v => (s.meaning [] v).map fun m => (v, collapse m)
  | _ => []

end Inox.Meanings
