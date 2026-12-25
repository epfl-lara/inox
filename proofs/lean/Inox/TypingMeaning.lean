/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
import all Logos.Sexp

@[expose] public section


/-!
# The meanings of the typings, as Inox unfolds them

A source names the typing of a value by a marker, `((as typing!0 T) mode x …)`, whose meaning the
`where` of its template gives: one unfolding of the type `T` at `x`, whose inner typings are
markers again, as `mkTypeClauses` of Inox's template generator builds it (the `source` of its
`Check`). The checker reads the markers as `true` (`Inox.typingsTrue`), and nothing checks that
their meanings are those of their types (`doc/proved.md`).

`meaningOf` gives that unfolding from `T`, the mode of the marker and the declarations of the
datatypes of the sources, by cases on the head of `T`, for every type: refinements by any
predicate, tuples and dependent tuples, datatypes with their invariants, sets, maps, function
and pi types, type parameters. What Inox picks freely while it unfolds (the counterexample of a
membership, the element and the rest of a set, the components of a dependent tuple) are holes,
atoms that start with `?`, which `matchMeaning` binds to the symbols of the certificate, the same
hole to the same symbol. Where Inox's choice depends on the state of the solver, the meaning has
alternatives, `(?or a b)`: a typing of a type with type parameters is a marker until the solver
unfolds type parameters (`isParameterTyping`); a tuple whose components are named is printed as a
dependent one is, `(Tuple (! Int :var n) …)`.

`meaningCheck` compares the meaning of each typing marker of the templates of a certificate with
`meaningOf`, up to the qualifications of the symbols (`normMeaning`). It is a measure of the
markers whose meanings are those of their types, for the theorem that makes their meaning the
typing of the semantics (`TypingOf`, see the design of the typing facts); nothing relies on it yet.
-/

namespace Inox.TypingMeaning

open Logos (Sexp)
open Inox

/-! ## The datatypes of the sources -/

/-- The items of the section `name` of a certificate. -/
def sectionOf (certificate : Sexp) (name : String) : List Sexp :=
  match certificate with
  | .expr sections => sections.flatMap fun
    | .expr (.atom a :: rest) => if a == name then rest else []
    | _ => []
  | _ => []

/-- The datatypes of the sources, with their type parameters and their constructors, and the
sorts with an invariant. -/
structure Decls where
  dts : List (String × List String × List (String × List (String × Sexp)))
  invs : List String

/-- The declarations of the datatypes of a certificate's sources. -/
def Decls.of (certificate : Sexp) : Decls :=
  let defs := sectionOf certificate "source-definitions"
  let dts := datatypeDecls defs
  let invs := defs.filterMap fun
    | .expr [.atom "datatype-invariant", .expr [.atom "par", _, _, T, _]] => match T with
      | .expr (.atom s :: _) => some s
      | .atom s => some s
      | _ => none
    | .expr [.atom "datatype-invariant", _, T, _] => match T with
      | .expr (.atom s :: _) => some s
      | .atom s => some s
      | _ => none
    | _ => none
  { dts, invs }

/-- The sorts of the theories, as the sources print them: `UnitTuple` is the unit type. -/
def baseSorts : List String :=
  ["Int", "Bool", "Real", "String", "RoundingMode", "Unit", "UnitTuple", "Char"]

/-- The kinds of the types, as the sources print them. -/
inductive TK where
  | base | adt | tparam | ref | tuple | set | bag | map | fn | other
deriving DecidableEq, Repr

def TK.name : TK → String
  | .base => "base" | .adt => "adt" | .tparam => "tparam" | .ref => "ref" | .tuple => "tuple"
  | .set => "set" | .bag => "bag" | .map => "map" | .fn => "fun" | .other => "other"

def Decls.kind (D : Decls) : Sexp → TK
  | .atom a => if baseSorts.contains a then .base else if D.dts.any (·.1 == a) then .adt else .tparam
  | .expr (.atom "!" :: _) => .ref
  | .expr (.atom "_" :: _) => .base
  | .expr (.atom "Tuple" :: _) => .tuple
  | .expr (.atom "Set" :: _) => .set
  | .expr (.atom "Bag" :: _) => .bag
  | .expr (.atom "Array" :: _) => .map
  | .expr (.atom "->" :: _) => .fn
  | .expr (.atom s :: _) => if D.dts.any (·.1 == s) then .adt else .other
  | _ => .other

/-- The constructors of the datatype type `T`, with the sorts of their fields at its type
arguments. -/
def Decls.ctors (D : Decls) (T : Sexp) : Option (String × List (String × List (String × Sexp))) := do
  let (s, args) ← match T with
    | .atom s => some (s, [])
    | .expr (.atom s :: args) => some (s, args)
    | _ => none
  let (_, tps, cs) ← D.dts.find? (·.1 == s)
  let σ := tps.zip args
  pure (s, cs.map fun (c, fs) => (c, fs.map fun (f, fT) => (f, substAtoms σ fT)))

/-- The variable of a refinement or of a component, `(! B :var y …)`. -/
def varOf : Sexp → Option String
  | .expr (.atom "!" :: _ :: .atom ":var" :: .atom y :: _) => some y
  | _ => none

/-- The predicate of a refinement, `(! B :var y :restrict p)`. -/
def predOf : Sexp → Option Sexp
  | .expr [.atom "!", _, .atom ":var", _, .atom ":restrict", p] => some p
  | _ => none

/-- The base of a refinement or of a component, `(! B …)`. -/
def baseOf : Sexp → Sexp
  | .expr (.atom "!" :: B :: _) => B
  | T => T

/-- The type parameters that `T` mentions, outside of the predicates of its refinements. -/
partial def Decls.tparamsOf (D : Decls) : Sexp → List String
  | .atom a => if D.kind (.atom a) == .tparam then [a] else []
  | .expr (.atom "!" :: B :: _) => D.tparamsOf B
  | .expr (.atom "_" :: _) => []
  | .expr (_ :: es) => es.flatMap D.tparamsOf
  | _ => []

/-! ## What Inox unfolds -/

/-- The unrollings of `TypeUnrolling`: of free variables, of contracts (also that of memberships),
of reads of collections and of captures. -/
inductive Unrolling where
  | free | contract | read | capture
deriving DecidableEq

/-- `T` is unfolded by the unrolling `U` (`TypeUnrolling.unroll`). The datatypes on the way are
`seen`, at which the unfolding stops, as the cache of Inox does. -/
partial def Decls.unroll (D : Decls) (U : Unrolling) (seen : List Sexp := []) (T : Sexp) : Bool :=
  match D.kind T with
  | .adt =>
    match D.ctors T with
    | some (s, cs) =>
      ((U == .free || U == .read) && D.invs.contains s) ||
      (!seen.contains T && cs.any fun (_, fs) => fs.any fun (_, fT) => D.unroll U (T :: seen) fT)
    | none => false
  | .set | .bag =>
    U == .free || U == .capture || (match T with
      | .expr (_ :: es) => es.any (D.unroll U seen)
      | _ => false)
  | .fn => U == .free || U == .capture || (match T with
      | .expr es => match es.getLast? with
        | some B => D.unroll U seen B
        | none => false
      | _ => false)
  | .ref => ((predOf T).isSome && U != .capture) || D.unroll U seen (baseOf T)
  | .tparam => U == .free
  | .tuple | .map => match T with
    | .expr (_ :: es) => es.any (D.unroll U seen)
    | _ => false
  | _ => false

/-- A typing that Inox defers to the values of type parameters: of a type with type parameters,
which nothing else of it unrolls (`isParameterTyping`). -/
def Decls.parameterTyping (D : Decls) (T : Sexp) : Bool :=
  let tps := D.tparamsOf T
  !tps.isEmpty && !D.unroll .free [] (substAtoms (tps.map (·, .atom "Unit")) T)

/-! ## The meanings -/

/-- `(and es)`, as Inox's `and` builds it: flattened, without `true`, cut after `false`, without
repetitions. -/
def mAnd (es : List Sexp) : Sexp :=
  let flat := es.flatMap fun
    | .expr (.atom "and" :: as) => as
    | e => [e]
  let rec go : List Sexp → List Sexp → List Sexp
    | [], acc => acc.reverse
    | e :: es, acc =>
      if e == tt then go es acc
      else if e == ff then (e :: acc).reverse
      else if acc.contains e then go es acc
      else go es (e :: acc)
  match go flat [] with
  | [] => tt
  | [e] => e
  | es => app "and" es

/-- `(=> l r)`, as Inox's `implies` builds it. -/
partial def mImplies (l r : Sexp) : Sexp :=
  if l == ff || r == tt then tt
  else if l == tt then r
  else match r with
    | .expr [.atom "=>", l2, r2] => mImplies (mAnd [l, l2]) r2
    | _ => app "=>" [l, r]

/-- The typing marker of `T` at `x`, in the normal form of `normMeaning`. -/
def marker (T : Sexp) (mode : String) (x : Sexp) : Sexp :=
  app "typing" [alphaType 0 T, .atom mode, x]

/-- The generators of typings (`TypingGenerator`): of free variables, of contracts, of
memberships and of captures. -/
inductive Generator where
  | free | contract | membership | capture
deriving DecidableEq

def Generator.unrolling : Generator → Unrolling
  | .free => .free
  | .contract | .membership => .contract
  | .capture => .capture

def Generator.name : Generator → String
  | .free => "free" | .contract => "contract" | .membership => "membership" | .capture => "capture"

/-- What the unfolding of a typing reads: the generator, whether the typing is the domain of a
quantifier, and whether it is of a ground of one. -/
structure Mode where
  gen : Generator
  inDomain : Bool
  ground : Bool

def Mode.text (m : Mode) (domain ground : Bool) : String :=
  m.gen.name ++ (if domain then "-domain" else "") ++ (if ground then "-ground" else "")

/-- The mode of a marker, `"free-domain"` and so on. -/
def Mode.ofText (s : String) : Option Mode :=
  let parts := (s.replace "\"" "").splitOn "-"
  let gen := match parts.head? with
    | some "free" => some Generator.free
    | some "contract" => some .contract
    | some "membership" => some .membership
    | some "capture" => some .capture
    | _ => none
  gen.map fun g => { gen := g, inDomain := parts.contains "domain", ground := parts.contains "ground" }

/-- The recursion of the unfolding: whether it still unfolds datatypes, maps, sets and bags, and
whether it is at the top, where a parameter typing may be unfolded. -/
structure St where
  adt : Bool := true
  map : Bool := true
  set : Bool := true
  bag : Bool := true
  top : Bool := false
  notSigma : Bool := false

/-- The meaning of the typing at `T` of `x` in the mode `m`, with holes numbered from `n`
(`mkTypeClauses`, the `source` of its `Check`), and the next number. -/
partial def Decls.meaning (D : Decls) (m : Mode) (T x : Sexp) (st : St) (n : Nat) : Sexp × Nat :=
  let hole (name : String) (n : Nat) : Sexp := .atom s!"?{name}{n}"
  let U := m.gen.unrolling
  let k := D.kind T
  let isDom := m.gen == .membership || (m.inDomain && (m.gen == .contract || m.ground))
  let mark (T x : Sexp) : Sexp :=
    let domain := m.inDomain && (m.ground || k != .fn)
    marker T (m.text domain (m.ground && domain)) x
  if !D.unroll U [] T then (tt, n)
  else if m.gen == .free && !m.inDomain && D.parameterTyping T && !st.top then
    let (u, n) := D.meaning m T x { st with top := true } n
    (app "?or" [marker T "free" x, u], n)
  else
  let st := { st with top := false }
  match k, T with
  | .fn, .expr (.atom "->" :: rest) =>
    if isDom then
      let choice := hole "choice" n
      let params := rest.dropLast
      let B := rest.getLast?.getD tt
      -- the arguments, each typed under the parameters before it
      let (args, doms, σ, n) := params.foldl (fun (args, doms, σ, n) P =>
        let a := hole "arg" n
        let P' := substAtoms σ P
        (args ++ [a], doms ++ [marker P' "free" a],
          match varOf P with | some y => (y, a) :: σ | none => σ, n + 1)) ([], [], [], n + 1)
      let (res, n) := D.meaning m (substAtoms σ B) (app "@" (x :: args)) st n
      (mImplies choice (doms.foldr (fun d r => app "assume" [d, r]) res), n)
    else (mark T x, n)
  | .map, .expr [_, K, V] =>
    if !D.unroll .contract [] K && isDom then
      let choice := hole "choice" n
      let key := hole "key" (n + 1)
      let (res, n) := D.meaning m V (app "select" [x, key]) st (n + 2)
      (mImplies choice res, n)
    else if !st.map then (mark T x, n)
    else (app "?unsupported" [.atom "map"], n)
  | .set, .expr [_, A] =>
    if m.gen == .membership || (m.inDomain && m.gen == .contract) then
      let e := hole "elem" n
      let (body, n) := D.meaning m A e st (n + 1)
      let member := app "member" [e, x]
      -- the form of Inox before the elements of sets were checked as those of bags
      (app "?or" [mImplies member body, mImplies (hole "choice" n) (app "assume" [member, body])],
        n + 1)
    else if !st.set then (mark T x, n)
    else
      let e := hole "setElem" n
      let r := hole "setRest" (n + 1)
      let (elem, n) := D.meaning m A e st (n + 2)
      let (rest, n) := D.meaning m T r { st with set := false } n
      let parts := app "assume" [mkEq x (app "union" [app "insert" [.atom "emptyset", e], r]),
        mAnd [elem, rest]]
      let reads :=
        if (m.gen == .free || (m.gen == .contract && !m.inDomain)) && D.unroll .read [] A then
          app "reads" [alphaType 0 T, .atom (m.text false false), x]
        else tt
      (mAnd [app "ite" [mkEq x (.atom "emptyset"), tt, parts], reads], n)
  | .tparam, _ => if m.gen == .free then (app "inhabited" [T], n) else (tt, n)
  | .ref, _ =>
    let B := baseOf T
    let (base, n) := D.meaning m B x st n
    match varOf T, predOf T with
    | some y, some p => (mAnd [base, substAtom y x p], n)
    | _, _ => (base, n)
  | .adt, _ =>
    match D.ctors T with
    | none => (app "?unsupported" [.atom "adt"], n)
    | some (s, cs) =>
      let inv := if m.gen == .free && D.invs.contains s then app "?inv" [x] else tt
      -- a datatype is inductive where it is reached from its fields
      let isInductive := cs.any fun (_, fs) => fs.any fun (_, fT) =>
        (atomsS fT).contains s
      if isInductive && !st.adt then (mAnd [inv, mark T x], n)
      else
        let (stored, n) := cs.foldl (fun (stored, n) (c, fs) =>
          if fs.any fun (_, fT) => D.unroll U [] fT then
            let (srcs, n) := fs.foldl (fun (srcs, n) (f, fT) =>
              let (src, n) := D.meaning m fT (app f [x]) { st with adt := false } n
              (srcs ++ [src], n)) ([], n)
            (stored ++ [(c, mAnd srcs)], n)
          else (stored, n)) ([], n)
        if stored.isEmpty then (inv, n)
        else
          let body := stored.foldr (fun (c, src) rest =>
            app "ite" [if cs.length == 1 then tt else app "is" [.atom c, x], src, rest]) tt
          (mAnd [inv, body], n)
  | .tuple, .expr (_ :: comps) =>
    let tuple (n : Nat) : Sexp × Nat :=
      let (srcs, n) := comps.zipIdx.foldl (fun (srcs, n) (c, i) =>
        let (src, n) := D.meaning m c (app "tsel" [.atom (toString i), x]) st n
        (srcs ++ [src], n)) ([], n)
      (mAnd srcs, n)
    -- the components but the last are named by symbols of their own, and the later components
    -- read them
    let sigma (n : Nat) : Sexp × Nat :=
      let init := comps.dropLast
      let (srcs, σ, n) := init.zipIdx.foldl (fun (srcs, σ, n) (c, _) =>
        let lt := hole "lt" n
        let (src, n) := D.meaning m (substAtoms σ c) lt st (n + 1)
        (srcs ++ [src], (match varOf c with | some y => (y, lt) :: σ | none => σ), n)) ([], [], n)
      let (last, n) := D.meaning m (substAtoms σ (comps.getLast?.getD tt))
        (app "tsel" [.atom (toString init.length), x]) st n
      (mAnd (srcs ++ [last]), n)
    if comps.any (varOf · |>.isSome) then
      let (a, n) := tuple n
      let (b, n) := sigma n
      (app "?or" [a, b], n)
    else tuple n
  | k, _ => (app "?unsupported" [.atom k.name], n)

/-! ## The meanings of the certificates -/

/-- The meaning of a certificate without the qualifications of its symbols: `((as f S) …)` is
`(f …)`, `(as C S)` is `C`, a tester `((_ is C) x)` is `(is C x)`, a selection of a tuple
`((_ tuple.select i) x)` is `(tsel i x)`, a marker `((as typing!0 T) mode x …)` is
`(typing T' mode x)` with `T'` its type up to the names of its refinements (`alphaType`), and
`(as inhabited!0 T)` is `(inhabited T)`. -/
partial def normMeaning : Sexp → Sexp
  | .expr (.expr [.atom "as", .atom a, T] :: args) =>
    match args with
    | mode :: x :: _ =>
      if a.startsWith "typing!" || a.startsWith "reads!" then
        app (if a.startsWith "typing!" then "typing" else "reads")
          [alphaType 0 T, .atom (mode.serialize.replace "\"" ""), normMeaning x]
      else .expr (.atom a :: args.map normMeaning)
    | _ => .expr (.atom a :: args.map normMeaning)
  | .expr [.atom "as", .atom a, T] =>
    if a.startsWith "inhabited!" then app "inhabited" [T] else .atom a
  | .expr [.atom "as", h, _] => normMeaning h
  | .expr (.expr [.atom "as", h, _] :: args) => normMeaning (.expr (h :: args))
  | .expr (.expr [.atom "_", .atom "is", c] :: args) => .expr (.atom "is" :: c :: args.map normMeaning)
  | .expr (.expr [.atom "_", .atom "tuple.select", i] :: args) =>
    .expr (.atom "tsel" :: i :: args.map normMeaning)
  | .expr es => .expr (es.map normMeaning)
  | a => a

/-- `normMeaning` of a meaning that `meaning` gives: of the predicates it holds, not of its own
markers. -/
partial def normPattern : Sexp → Sexp
  | .expr (.atom "?or" :: alts) => .expr (.atom "?or" :: alts.map normPattern)
  | e@(.expr (.atom "typing" :: _)) | e@(.expr (.atom "reads" :: _))
  | e@(.expr (.atom "inhabited" :: _)) => e
  | .expr es => normMeaning (.expr (es.map normPattern))
  | a => a

/-- `p` matches `a`, binding its holes, the same hole to the same atom: `(?or …)` matches what
one of its alternatives does, and `(?inv x)` the call of a function whose name has `inv`. -/
partial def matchMeaning (p a : Sexp) (σ : List (String × Sexp)) : Option (List (String × Sexp)) :=
  match p, a with
  | .expr (.atom "?or" :: alts), a => alts.findSome? fun alt => matchMeaning alt a σ
  | .atom h, a =>
    if h.startsWith "?" then
      match σ.lookup h with
      | some b => if b == a then some σ else none
      | none => match a with
        | .atom _ => some ((h, a) :: σ)
        | _ => none
    else if p == a then some σ else none
  | .expr [.atom "?inv", x], .expr [.atom f, y] =>
    if (f.splitOn "inv").length > 1 then matchMeaning x y σ else none
  | .expr ps, .expr as =>
    if ps.length != as.length then none
    else (ps.zip as).foldlM (fun σ (p, a) => matchMeaning p a σ) σ
  | _, _ => none

/-- The typing markers of the templates of a certificate, each with its meaning. -/
partial def typingMeanings (certificate : Sexp) : List (Sexp × Sexp) :=
  let rec walk : Sexp → List (Sexp × Sexp)
    | .expr (.atom "where" :: entries) => entries.flatMap fun
      | .expr [mk@(.expr (.expr [.atom "as", .atom a, _] :: _)), meaning] =>
        if a.startsWith "typing!" then [(mk, meaning)] else []
      | e => walk e
    | .expr es => es.flatMap walk
    | _ => []
  (sectionOf certificate "templates").flatMap walk

/-- The outcome of the comparison of a marker's meaning with `meaning`. -/
structure Outcome where
  /-- the kind of its type and its mode, `adt/free` -/
  key : String
  marker : Sexp
  meaning : Sexp
  expected : Option Sexp
  ok : Bool

/-- `meaning` of each typing marker of the templates of `certificate`, compared with the meaning
that the certificate gives it. The markers of captures, about the order of function values, are
left out. -/
def meaningCheck (certificate : Sexp) : List Outcome :=
  let D := Decls.of certificate
  (typingMeanings certificate).eraseDups.filterMap fun (mk, meaning) =>
    match mk with
    | .expr (.expr [_, _, T] :: mode :: x :: _) => do
      let m ← Mode.ofText mode.serialize
      if m.gen == .capture then none else
      let key := s!"{(D.kind T).name}/{mode.serialize.replace "\"" ""}"
      let (p, _) := D.meaning m T x {} 0
      let p := normPattern p
      pure { key, marker := mk, meaning, expected := some p,
             ok := (matchMeaning p (normMeaning meaning) []).isSome }
    | _ => none

end Inox.TypingMeaning
