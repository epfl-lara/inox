/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms
public import Inox.Input
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# How the source expressions of a certificate read quotients

The source expressions of a certificate construct a value of a quotient by the constructor of its
sort, `(upair r)`. In the script, the constructor builds a value of the datatype, and the value of
the quotient is the class of it, `(absUPair (upair r))`, by the function that the certificate's table
of the symbols of the solver marks with `quotient-class`. `quotientRead` puts these calls in the
source expressions, the bodies of the functions and the meanings of the local symbols of the
instances, so that they mean the values that the input has.

A local symbol that stands for the representation that a value of a quotient is read as means the
value itself in its template. Where a value is built from a representation, the solver reads that
one, as the clause of the instance of the read says: `(=> b (= v r))`. The symbol is then defined as
`r` rather than as the class.

The result of a call of a function is read as the representation that the call builds, by a function of
its own that the table marks with `call-representation`. The body of that function is the one of the
function, with the representations that it builds in the place of their classes. Where the body reads the
representation of the result of another such call, that is the one that its own function gives.

The proofs hold of any reading of the certificate, so that nothing relies on this one.
-/

namespace Inox

open Logos (Sexp)

/-- The constructors of the sorts of quotients, each with the function of the script that gives the
class of a construction, and the sorts, by the certificate's table of the symbols of the solver. -/
structure QuotientSyms where
  ctors : List (String × String) := []
  sorts : List Sexp := []
  /-- the sorts, each with the function of the script that gives the class of a value of it -/
  classes : List (Sexp × String) := []
  /-- the datatypes of the script, with their constructors and the fields of these -/
  datas : List (Sexp × List (String × List (String × Sexp))) := []
  /-- the datatypes whose values are of quotients or hold such values, but for those that only representations hold -/
  holders : List Sexp := []
  /-- the datatypes of tuples, with their fields -/
  tuples : List (Sexp × List (String × Sexp)) := []
  /-- the sorts of collections of values of `holders` -/
  collections : List Sexp := []
  /-- the functions with results of quotients, each with the one of the representation of its result -/
  calls : List (String × String) := []
  /-- the variables of the input -/
  inputs : List String := []
  /-- the symbols that the solver compares with representations rather than with their classes: those of the
  classes that it chooses itself (`quotientTies`) -/
  ties : List Sexp := []
  /-- the sorts whose classes no function of the script gives, as it builds none, with the name of the function of
  the checker that does (`className`) -/
  added : List (Sexp × String) := []

/-- The name of the function of the checker that gives the classes of the values of the sort `s` of the script. -/
def className (s : String) : String := "inox.class." ++ s

/-- The quotients of the table of the symbols of the solver. -/
def quotientSyms (certificate : Sexp) : QuotientSyms :=
  let rows := Input.sectionOf certificate "solver-symbols"
  let classes := rows.filterMap fun
    | .expr [.atom g, .atom "quotient-class", _, T] => some (T, g)
    | _ => none
  let equalities := (Input.sectionOf certificate "source-definitions").filterMap fun
    | .expr [.atom "datatype-equality", .atom s, _] => some s
    | _ => none
  let added := rows.filterMap fun
    | .expr [.atom s, .atom "sort", _, T] =>
      let head := match T with
        | .atom t | .expr (.atom t :: _) => t
        | _ => ""
      if equalities.contains head && (classes.lookup T).isNone then some (T, s) else none
    | _ => none
  let classes := classes ++ added.map fun (T, s) => (T, className s)
  { ctors := rows.filterMap fun
      | .expr [.atom c, .atom "constructor", _, _, T] => (classes.lookup T).map (c, ·)
      | _ => none
    sorts := rows.filterMap fun
      | .expr [.atom s, .atom "sort", _, T] => (classes.lookup T).map fun _ => .atom s
      | _ => none
    classes := rows.filterMap fun
      | .expr [.atom s, .atom "sort", _, T] => (classes.lookup T).map (.atom s, ·)
      | _ => none
    calls :=
      let functions := rows.filterMap fun
        | .expr (.atom f :: .atom "function" :: inst) => some (Sexp.expr inst, f)
        | _ => none
      rows.filterMap fun
        | .expr (.atom g :: .atom "call-representation" :: inst) =>
          (functions.lookup (.expr inst)).map (·, g)
        | _ => none
    inputs := (Input.sectionOf certificate "input").flatMap fun
      | .expr (.atom "symbols" :: ss) => ss.filterMap fun
        | .expr (.atom x :: .atom "variable" :: _) => some x
        | _ => none
      | _ => []
    added := added.map fun (_, s) => (.atom s, className s) }

/-- The function that gives the class of the constructions with the head `h`. -/
def QuotientSyms.classOf (Q : QuotientSyms) : Sexp → Option String
  | .atom c => Q.ctors.lookup c
  | .expr [.atom "as", .atom c, _] => Q.ctors.lookup c
  | _ => none

/-- The name of the function of the checker that says that a value of the sort `S` of the script is one of the input
where `S` holds quotients: that its values of quotients are their own classes. -/
def ownName (S : Sexp) : String := "inox.own." ++ hexOf (text S)

/-- The conjunction of `es`. -/
def ownAnd : List Sexp → Sexp
  | [] => .atom "true"
  | [e] => e
  | es => .expr (.atom "and" :: es)

/-- What says of the value of `e`, of the sort `S`, that its values of quotients are their own classes: `true` for a
sort that holds none, the calls of these functions (`ownName`) for quotients and for datatypes that hold them, and those for the
components of tuples. -/
def QuotientSyms.ownOf (Q : QuotientSyms) : Nat → Sexp → Sexp → Option Sexp
  | 0, _, _ => none
  | n + 1, S, e =>
    if !Q.holders.contains S then if Q.collections.contains S then none else some (.atom "true") else
    match Q.tuples.lookup S with
    | some fs => (fs.mapM fun (f, T) => Q.ownOf n T (.expr [.atom f, e])).map ownAnd
    | none => some (.expr [.atom (ownName S), e])

/-- The guards of the variables `bs` of a quantifier: a variable of the sort of a quotient ranges over the values
of the quotient, which are their own classes, and not over all those of its datatype, and likewise for the sorts that hold
quotients. -/
def QuotientSyms.ownGuards (Q : QuotientSyms) (bs : List Sexp) : List Sexp :=
  bs.filterMap fun
    | .expr [x, S] => if Q.holders.contains S then Q.ownOf 100 S x else none
    | _ => none

/-- The definition of the function `ownName` of the sort `S`, with its declaration and that of its parameter: a value of a quotient
is what the class function of the quotient gives for it, and the fields of a value of another datatype are such. -/
def QuotientSyms.ownEquation (Q : QuotientSyms) (S : Sexp) : Option (Sexp × List Sexp) := do
  let x := Sexp.atom ("quotarg.own." ++ hexOf (text S))
  let body ← match Q.classes.lookup S with
    | some g => some (.expr [.atom "=", x, .expr [.atom g, x]])
    | none => do
      let cases ← (← Q.datas.lookup S).mapM fun (c, fs) => do
        let gs ← fs.mapM fun (f, T) => Q.ownOf 100 T (.expr [.atom f, x])
        pure (c, ownAnd gs)
      pure (cases.foldr (fun (c, g) e => .expr [.atom "ite", .expr [.atom "is", .atom c, x], g, e]) (.atom "true"))
  pure (.expr [.atom "=", .expr [.atom (ownName S), x], body],
    [.expr [.atom "declare-fun", .atom (ownName S), .expr [S], .atom "Bool"], .expr [.atom "declare-fun", x, .expr [], S]])

/-- `Q` with the datatypes of the script, and those of them that hold values of quotients outside of the
representations of others. -/
def QuotientSyms.withDatas (Q : QuotientSyms) (certificate : Sexp) (script : List Sexp) : QuotientSyms :=
  let datas := script.flatMap fun
    | .expr [.atom "declare-datatypes", .expr ss, .expr ds] => (ss.zip ds).filterMap fun
      | (.expr [s, _], .expr cs) => some (s, cs.filterMap fun
        | .expr (.atom c :: fs) => some (c, fs.filterMap fun
          | .expr [.atom f, T] => some (f, T)
          | _ => none)
        | .atom c => some (c, [])
        | _ => none)
      | _ => none
    | _ => []
  let tuples := (Input.sectionOf certificate "solver-symbols").filterMap fun
    | .expr [.atom s, .atom "sort", _, .expr (.atom "Tuple" :: _)] => some (Sexp.atom s)
    | _ => none
  let step := fun (H : List Sexp) => H ++ (datas.filter fun (s, cs) => !H.contains s &&
    cs.any fun (_, fs) => fs.any fun (_, T) => H.contains T).map Prod.fst
  let holders := (List.range (datas.length + 1)).foldl (fun H _ => step H) Q.sorts
  let within : Nat → Sexp → Bool := fun n => n.rec (fun _ => false) fun _ ih T => holders.contains T || match T with
    | .expr (_ :: as) => as.any ih
    | _ => false
  let fields := datas.flatMap fun (_, cs) => cs.flatMap fun (_, fs) => fs.map Prod.snd
  { Q with
    datas
    holders
    tuples := datas.filterMap fun (s, cs) => match cs with
      | [(_, fs)] => if tuples.contains s then some (s, fs) else none
      | _ => none
    collections := fields.filter fun T => !holders.contains T && within 100 T }

/-- The body `b` of a quantifier over the variables `bs` where these are values of quotients (`ownGuards`). -/
def QuotientSyms.guarded (Q : QuotientSyms) (bs : List Sexp) (b : Sexp) : Sexp :=
  match Q.ownGuards bs with
  | [] => b
  | gs => .expr [.atom "=>", ownAnd gs, b]

mutual
/-- `e` with the classes of the constructions of quotients in their place, but for those that a class
is already taken of (`inClass`), and for those that a symbol of `Q.ties` is compared with, and with the guards of
the variables of its quantifiers (`guarded`). -/
def QuotientSyms.wrap (Q : QuotientSyms) (inClass : Bool) : Sexp → Sexp
  | .expr [.atom "forall", .expr bs, b] => .expr [.atom "forall", .expr bs, Q.guarded bs (Q.wrap false b)]
  | .expr (h :: as) =>
    -- the head of the bindings of a `let` is the first of them
    let e := .expr (Q.wrap false h :: Q.wrapAll (match h with
      | .atom g => Q.ctors.any (·.2 == g) || g == "=" && as.any Q.ties.contains
      | _ => false) as)
    match Q.classOf h with
    | some g => if inClass || as.isEmpty then e else .expr [.atom g, e]
    | none => e
  | e => e
/-- `wrap` of each expression. -/
def QuotientSyms.wrapAll (Q : QuotientSyms) (inClass : Bool) : List Sexp → List Sexp
  | [] => []
  | e :: es => Q.wrap inClass e :: Q.wrapAll inClass es
end

/-- The head `h` is that of a constructor of a datatype of the script. -/
def QuotientSyms.isCtor (Q : QuotientSyms) : Sexp → Bool
  | .atom c | .expr [.atom "as", .atom c, _] => Q.datas.any fun (_, cs) => cs.any (·.1 == c)
  | _ => false

/-- `e` is built of constructors and constants alone, with none of the variables `bound`. -/
def QuotientSyms.closed (Q : QuotientSyms) (bound : List String) : Sexp → Bool
  | .atom a => !bound.contains a
  | .expr [.atom "as", .atom a, _] => !bound.contains a
  | .expr (h :: as) => Q.isCtor h && closedAll as
  | .expr [] => true
where
  closedAll : List Sexp → Bool
    | [] => true
    | e :: es => Q.closed bound e && closedAll es

/-- The variables that the bindings `bs` of a `let` bind to other than closed values, with the variables `bound`. -/
def QuotientSyms.openNames (Q : QuotientSyms) (bound : List String) : Sexp → List String
  | .expr bs => bs.filterMap fun
    | .expr [.atom x, v] => if Q.closed bound v then none else some x
    | _ => none
  | _ => []

/-- `wrap` of `e`, but for the representations that its value is built from in the branches that build one, of the
variables `bound`. The solver reads the value of another branch, such as that of a call, as itself, and so that of a
construction without variables, which is the same value wherever it is built. The invariant that the function assumes
of a value that it builds isn't one of its representation. -/
def QuotientSyms.built (Q : QuotientSyms) (bound : List String) : Nat → Sexp → Sexp
  | n + 1, .expr [.atom "ite", c, a, b] => .expr [.atom "ite", Q.wrap false c, Q.built bound n a, Q.built bound n b]
  | n + 1, .expr [.atom "let", bs, b] => .expr [.atom "let", Q.wrap false bs, Q.built (Q.openNames bound bs ++ bound) n b]
  | n + 1, .expr [.atom "assume", .expr [.atom i, .expr (h :: as)], b] =>
    let u := Sexp.expr (h :: as)
    if u == b && (Q.classOf h).isSome then Q.built bound n b
    else Q.wrap true (.expr [.atom "assume", .expr [.atom i, u], b])
  | _, e => match e with
    | .expr (h :: _ :: _) => if (Q.classOf h).isSome && Q.closed bound e then Q.wrap false e else Q.wrap true e
    | _ => Q.wrap true e

mutual
/-- `e` with the representations of the results of calls, for the functions `calls`, where it selects those of the results. -/
def innerReps (sels : List String) (calls : List (String × String)) : Sexp → Sexp
  | .expr [.atom s, .expr (.atom f :: as)] => match sels.contains s, calls.lookup f with
    | true, some g => .expr [.atom s, .expr (.atom g :: innerRepsAll sels calls as)]
    | _, _ => .expr [.atom s, .expr (.atom f :: innerRepsAll sels calls as)]
  | .expr es => .expr (innerRepsAll sels calls es)
  | e => e
/-- `innerReps` of each expression. -/
def innerRepsAll (sels : List String) (calls : List (String × String)) : List Sexp → List Sexp
  | [] => []
  | e :: es => innerReps sels calls e :: innerRepsAll sels calls es
end

/-- The equations of the functions of the representations of the results of calls, from those of the
functions, which read the representations of inner results as those functions give them. The representation of a
result of a function of `whole` is the result itself. -/
def QuotientSyms.callEquations (Q : QuotientSyms) (whole : List String) (sources : List Sexp) : List Sexp :=
  sources.filterMap fun
    | .expr [.atom "=", .expr (.atom f :: xs), body] => (Q.calls.lookup f).map fun g =>
      .expr [.atom "=", .expr (.atom g :: xs),
        if whole.contains f then .expr (.atom f :: xs) else
          innerReps (Q.sorts.flatMap fun S => ((Q.datas.lookup S).getD []).flatMap fun c => c.2.map Prod.fst)
            (Q.calls.filter fun p => !whole.contains p.1) (Q.built (xs.filterMap fun | .atom x => some x | _ => none) 1000 body)]
    | _ => none

/-- The symbols of the script of the sorts of quotients. -/
def quotientVars (Q : QuotientSyms) (checked : Checked) : List Sexp :=
  checked.script.filterMap fun
    | .expr [.atom "declare-fun", x, .expr [], T] | .expr [.atom "declare-const", x, T] =>
      if Q.sorts.contains T then some x else none
    | _ => none

/-- What the local symbols of the sorts of quotients are read as, by the instances whose only clause says
so. -/
def quotientClauses (Q : QuotientSyms) (checked : Checked) : List (Sexp × Sexp) :=
  let vars := quotientVars Q checked
  checked.applied.filterMap fun
    | ("Unfold", [.expr [.atom "=>", _, .expr [.atom "=", v, r]]]) =>
      if vars.contains v then some (v, r) else none
    | _ => none

/-- The functions whose results are read as themselves, where no symbol for a result of theirs is read as a
representation that is built. -/
def quotientWhole (Q : QuotientSyms) (checked : Checked) : List String :=
  let reads := quotientClauses Q checked
  Q.calls.filterMap fun (f, g) =>
    let vs := reads.filterMap fun
      | (v, .expr (.atom h :: _)) => if h == g then some v else none
      | _ => none
    let of (p : Sexp → Bool) := reads.any fun (v, r) => vs.contains v && p r
    if of (fun | .expr (.atom h :: _) => h == f | _ => false) &&
        !of (fun | .expr (h :: _) => (Q.classOf h).isSome | _ => false) then some f else none

/-- The representations that the local symbols of the sorts of quotients are read as, by the
instances whose only clause says so, where these say one: the one that they are built from, or that of
the result of a call. -/
def quotientReads (Q : QuotientSyms) (checked : Checked) : List (Sexp × Sexp) :=
  let reads := quotientClauses Q checked
  let (ofCall, built) := reads.partition fun (_, r) => match r with
    | .expr (.atom g :: _) => Q.calls.any (·.2 == g)
    | _ => false
  let only := fun (rs : List (Sexp × Sexp)) =>
    rs.filter fun (v, r) => rs.all fun (v', r') => v' != v || r' == r
  only ofCall ++ only built

/-- The symbols that the rules define by `f`, each by the first that does, where neither an instance makes
nor the certificate defines them. -/
def firstDefs (checked : Checked) (f : String → Sexp → Option (Sexp × Sexp)) : List (List (Sexp × Sexp)) :=
  let known := checked.defined.flatMap (·.map Prod.fst) ++ checked.made.flatten
  (checked.applied.foldl (fun (seen, out) (kind, cs) =>
    let new := (cs.filterMap (f kind)).filter fun p => !seen.contains p.1
    (new.map Prod.fst ++ seen, new :: out)) (known, [])).2.reverse

/-- The classes that symbols of the script are defined as, for each rule: those of the constructions of a
template whose arguments are constants, which the template names by symbols that all of its instances
share, so that no instance makes them. The first rule that says so defines the symbol. -/
def quotientClassDefs (Q : QuotientSyms) (checked : Checked) : List (List (Sexp × Sexp)) :=
  let vars := quotientVars Q checked
  firstDefs checked fun kind c => match c with
    | .expr [.atom "=>", _, .expr [.atom "=", v, .expr [.atom g, r]]] =>
      if kind == "Instance" && vars.contains v && Q.ctors.any (·.2 == g) then
        some (v, .expr [.atom g, r]) else none
    | _ => none

/-- The symbols of classes that the solver chooses, for each rule, with the class that they are: an instance
says that the symbol `v`, which nothing else constrains, is the class `u`, by its clause
`(= b (and c (= v u)))`, where `u` is a symbol or a call, and that it is the representation that `u` is
built from, or equivalent to it. The counterexamples of quantifiers are none of these, as something else says what they
are. -/
def quotientTies (Q : QuotientSyms) (checked : Checked) : List (List (Sexp × Sexp)) :=
  let chosen := checked.skolems.flatten
  let vars := quotientVars Q checked
  firstDefs checked fun _ c => match c with
    | .expr [.atom "=", _, .expr [.atom "and", _, .expr [.atom "=", .atom v, u]]] =>
      let built := match u with
        | .expr (h :: _) => (Q.classOf h).isSome
        | _ => false
      if vars.contains (.atom v) && !built && !Q.inputs.contains v && !chosen.contains (.atom v) then some (.atom v, u) else none
    | _ => none

/-- The definitions of `d` with the sorts of their parameters: `f ((x S) ..) R body` and
`(par (A ..) (f ((x S) ..) R body))`, as the function, the sort parameters and the sorts. -/
def paramSortsOf : Sexp → Option (String × List Sexp × List Sexp)
  | .expr [.atom "define-fun", .atom f, .expr xs, _, _]
  | .expr [.atom "define-fun-rec", .atom f, .expr xs, _, _] => some (f, [], sortsOf xs)
  | .expr [.atom "define-fun", .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, _, _]]]
  | .expr [.atom "define-fun-rec", .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, _, _]]] =>
    some (f, ps, sortsOf xs)
  | _ => none
where
  sortsOf (xs : List Sexp) : List Sexp := xs.filterMap fun
    | .expr [_, S] => some S
    | _ => none

/-- The equations of the equivalences of the quotients of the script that no template defines, with
the declarations of their parameters. The solver only unfolds an equivalence where it compares
representations whose classes it relates, but the clauses of a quotient mention it in any case. -/
def quotientEquations (certificate : Sexp) (checked : Checked) : List (Sexp × List Sexp) :=
  let defs := Input.sectionOf certificate "source-definitions"
  let rows := Input.sectionOf certificate "solver-symbols"
  match Lowering.Tables.make (checked.script ++ checked.templateScript) rows defs
      (Input.sectionOf certificate "source-symbols") (Input.sectionOf certificate "lowering") with
  | .error _ => []
  | .ok t =>
    let heads := checked.sources.filterMap sourceHead
    rows.filterMap fun
      | .expr [_, .atom "quotient-class", _, T] => do
        let (s, targs) ← match T with
          | .atom s => some (s, [])
          | .expr (.atom s :: targs) => some (s, targs)
          | _ => none
        let f ← defs.findSome? fun
          | .expr [.atom "datatype-equality", .atom s', .atom f] => if s' == s then some f else none
          | _ => none
        let (_, ps, sorts) ← (defs.filterMap paramSortsOf).find? (·.1 == f)
        let θ : Std.HashMap String Sexp := Std.HashMap.ofList <| (ps.zip targs).filterMap fun
          | (.atom p, T) => some (p, T)
          | _ => none
        let xs := (List.range sorts.length).map fun i => s!"quotarg.{f}.{s}.{i}"
        let bound : Std.HashSet String := Std.HashSet.ofList xs
        let head := if targs.isEmpty then .atom f else Sexp.expr [.atom "as", .atom f, .expr targs]
        let call := Sexp.expr (head :: xs.map .atom)
        let get {α : Type} (x : Except String α) : Option α := x.toOption
        let decls ← get <| (xs.zip sorts).mapM fun (x, S) => do
          pure (Sexp.expr [.atom "declare-fun", .atom x, .expr [], ← t.lowerSort (substitute θ [] S)])
        let left ← get (t.lower bound call)
        let right ← get (t.defined call [] >>= t.lower bound)
        let e := testers (.expr [.atom "=", left, right])
        if (sourceHead e).any heads.contains then none else some (e, decls)
      | _ => none

/-- `checked` with the classes of the constructions of quotients in its source expressions, the
bodies of its functions and the meanings of its local symbols, and these of the representations that
values are read as defined as these. -/
def quotientReadWith (Q : QuotientSyms) (checked : Checked) : Checked :=
  if Q.ctors.isEmpty then checked else
  let reads := quotientReads Q checked
  let classes := quotientClassDefs Q checked
  -- a symbol that is a class of a construction is not one that the solver chooses
  let named := classes.flatten.map Prod.fst
  let ties := (quotientTies Q checked).map (·.filter fun p => !named.contains p.1)
  let Q := { Q with ties := ties.flatten.map Prod.fst }
  let defined := checked.defined.map (·.map fun (v, m) => (v, (reads.lookup v).getD (Q.wrap false m)))
  -- the equations that say that the representations of calls are the calls are not those of this reading
  let sources := checked.sources.filter fun e => (sourceHead e).all fun f => Q.calls.all (·.2 != f)
  { checked with
    expressions := Q.wrapAll false checked.expressions
    sources := Q.wrapAll false sources ++ Q.callEquations (quotientWhole Q checked) sources
    lambdaSources := Q.wrapAll false checked.lambdaSources
    defined := (defined.zipIdx).map fun (ds, i) => ds ++ classes.getD i [] ++ ties.getD i [] }

/-- `quotientReadWith` of the quotients of the certificate, with the equations of their equivalences. -/
def quotientRead (certificate : Sexp) (checked : Checked) : Checked :=
  let Q := (quotientSyms certificate).withDatas certificate checked.script
  if Q.ctors.isEmpty then checked else
  let checked := { checked with
    script := checked.script ++ Q.added.map fun (S, g) => .expr [.atom "declare-fun", .atom g, .expr [S], S] }
  let eqs := quotientEquations certificate checked
  let read := quotientReadWith Q { checked with
    sources := checked.sources ++ eqs.map (·.1)
    templateScript := checked.templateScript ++ eqs.flatMap (·.2) }
  -- the functions that say that values are their own classes, which guard the quantifiers
  let called := (read.expressions ++ read.sources ++ read.lambdaSources).flatMap atomsS
  let all := Q.holders.filterMap fun S => (Q.ownEquation S).map (ownName S, ·)
  let used := (List.range all.length).foldl (fun (U : List String) _ => U ++ (all.filter fun (f, _) => !U.contains f &&
    all.any fun (g, e, _) => U.contains g && (atomsS e).contains f).map Prod.fst) (all.map Prod.fst |>.filter called.contains)
  let owns := (all.filter fun p => used.contains p.1).map Prod.snd
  { read with
    sources := read.sources ++ owns.map (·.1)
    script := read.script ++ owns.flatMap (·.2) }

end Inox
