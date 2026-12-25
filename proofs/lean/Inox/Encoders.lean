/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
public import Inox.Lowering
import all Logos.Sexp

@[expose] public section


/-!
The check of the input of a certificate: that each of its constraints is encoded as the
certificate states, by the encoders that it names. It is the port of
`inox.certificates.Encoders` of the Scala checker.

The input and the encoded terms are terms of Inox's SMT-LIB 3 syntax, the first over the symbols
of the input and the second over those of the sources. An encoder rewrites the terms of its
theory and leaves the others as they are, so the check goes through both terms at once: they have
the same shape, a symbol of the input facing the symbol of the sources that stands for the same
identifier, except where the input has a term of an encoder's theory, which faces what the encoder
makes of it. The sorts that an encoded term has and the input doesn't are not checked here.

The check knows the encoders `propositions`, which changes no term, `bags` and `map-merge`. With
`bags`, the sort `(Bag T)` is the datatype `Bag` of the encoder at `T`, the quotient of the trees
`BagTree` of bag operations by the equivalence of the trees that have the same multiplicities, and

    (as bag.empty T)            is  (Bag Leaf)
    (bag.insert b e)            is  (Bag (Node 0 <b> (Elem e 1)))
    (bag.union a b)             is  (Bag (Node 0 <a> <b>))
    (bag.difference a b)        is  (Bag (Node 1 <a> <b>))
    (bag.intersection a b)      is  (Bag (Node 2 <a> <b>))
    (bag.multiplicity e b)      is  (treeGet e <b>)
    (bag.singleton k v)         is  (Bag (ite false Leaf (Node 0 Leaf <elem>)))

where `<elem>` is `(Elem k v)` when `v` is a positive literal, `(Elem k 0)` when it is another
literal, and `(Elem k (ite (> v 0) v 0))` otherwise, and where the operand `<b>` is the tree `t` when
`b` is encoded as `(Bag t)`, `(ite c <b1> <b2>)` when `b` is `(ite c b1 b2)`, and `(tree b)`
otherwise. With `map-merge`, `(map.merge mask m1 m2)` is the call of the encoder's `mapMerge`.
The symbols of an encoder are those of the sources that stand for an identifier of its name that
the input doesn't have, and the source definitions of the datatypes `Bag` and `BagTree` and of the
functions `get`, `treeGet`, `sameOn`, `equals` and `inv` must be those of the encoder.

Each function of the source definitions comes with its body after the encoders, which is what the
encoders make of its definition in the input, and which is the original of the entry of the
function in the `simplifications` of the certificate, or the body of its source definition when it
has none.
-/

namespace Inox.Encoders

open Logos (Sexp)
open Inox.Lowering (Lower refuse Entry entry)

def known : List String := ["propositions", "bags", "map-merge"]

/-- The text of a string literal. -/
def unquote (d : String) : Option String :=
  if d.startsWith "\"" && d.endsWith "\"" && d.length ≥ 2
  then some (String.ofList (d.toList.drop 1).dropLast) else none

/-- The identifier `name$id` that a symbol is described with: a sort is described with a type
`name$id[..]` of its datatype. -/
def Entry.id (e : Entry) : Option String :=
  e.descriptions.head?.map fun d =>
    String.ofList (((unquote d).getD d).toList.takeWhile (· != '['))

/-- What a symbol stands for, whatever the types: its kind and its identifier, and for a selector
the index of its field. -/
def Entry.identifier (e : Entry) : String × Option String × Option String :=
  (e.kind, Entry.id e, if e.kind == "selector" then e.descriptions.getLast? else none)

/-- The name of an identifier `name$id`. -/
def nameOf (t : String) : String :=
  let cs := t.toList.reverse
  if cs.contains '$' then String.ofList (cs.dropWhile (· != '$')).tail.reverse else t

/-- A sort of the theories, which both sides name alike and only one table may have. -/
def Entry.builtin (e : Entry) : Bool :=
  e.kind == "sort" && (Entry.id e).any fun d => !d.toList.contains '$'

/-- A sort of no parameters, which the input names as the sources do: a declared sort, which the
input prints in the types of its terms without listing it among its symbols. The encoders have
no such sort: theirs, `Bag` and `BagTree`, have a parameter. -/
def Entry.plainSort (e : Entry) : Bool :=
  e.kind == "sort" && (Entry.id e).any fun d =>
    !d.toList.contains '[' && nameOf d != "Bag" && nameOf d != "BagTree"

/-- The input and the sources of a certificate, and the encoders between them. -/
structure Relation where
  encoders : List String
  inputs : List Entry
  outputs : List Entry

namespace Relation

def input (r : Relation) (a : String) : Option Entry := r.inputs.find? (·.name == a)
def output (r : Relation) (a : String) : Option Entry := r.outputs.find? (·.name == a)

/-- `a` is the symbol of an encoder: one of the sources of kind `kind` that stands for an
identifier of name `name` that the input doesn't have. -/
def theory (r : Relation) (a : Sexp) (kind name : String) : Bool :=
  match a with
  | .atom a => (r.output a).any fun e => e.kind == kind && (Entry.id e).any fun d =>
      nameOf d == name && !r.inputs.any fun i => i.kind == kind && Entry.id i == some d
  | _ => false

/-- `out` is `(as c S)` for the constructor `name` of the encoder of bags, and `S` is its
datatype. -/
def bagConstructor (r : Relation) (out : Sexp) (name : String) : Bool :=
  match out with
  | .expr [.atom "as", c, .expr [b, _]] =>
    r.theory c "constructor" name && r.theory b "sort" (if name == "Bag" then "Bag" else "BagTree")
  | _ => false

/-- The tree `t` of `out`, the bag `(Bag t)` of the encoder. -/
def wrapped (r : Relation) (out : Sexp) : Option Sexp :=
  match out with
  | .expr [head, t] => if r.bagConstructor head "Bag" then some t else none
  | _ => none

def node (r : Relation) (out : Sexp) : Option (Sexp × Sexp × Sexp) :=
  match out with
  | .expr [head, op, a, b] => if r.bagConstructor head "Node" then some (op, a, b) else none
  | _ => none

def isInt : Sexp → Option Int
  | .atom t => if t.isNat then some t.toNat! else none
  | .expr [.atom "-", .atom t] => if t.isNat then some (-(t.toNat! : Int)) else none
  | _ => none

def no {α : Type} (i o : Sexp) : Lower α :=
  refuse s!"{text o} is not what the encoders make of {text i}"

def bagOps : List String :=
  ["bag.empty", "bag.insert", "bag.union", "bag.difference", "bag.intersection",
   "bag.multiplicity", "bag.singleton"]

/-- `i` is a term of the input that builds a bag, which the encoder makes a bag `(Bag t)` of. -/
def isBagTerm : Sexp → Bool
  | .expr [.atom "as", .atom "bag.empty", _] => true
  | .expr (.atom h :: _) =>
    ["bag.insert", "bag.union", "bag.difference", "bag.intersection", "bag.singleton"].contains h
  | _ => false

def binders : List String := ["forall", "exists", "lambda", "choose"]

end Relation

def pattern (text : String) : Sexp :=
  match Sexp.Parser.sexp.run text with
  | .ok s => s
  | .error _ => .atom "?"

/-! The definitions of the encoder of bags (see `solvers.theories.BagEncoder`), as the sources
print them: each `?x` stands for a symbol, the same wherever it occurs. Those of a name of the
encoder (`?Bag`, `?Node`, `?op` ..) are its symbols, and the others are bound variables. -/

def bagDatatype : Sexp := pattern "(par (?T) ((?Wrap (?tree (?BagTree ?T)))))"

def treeDatatype : Sexp := pattern ("(par (?T) ((?Node (?op Int) (?left (?BagTree ?T)) " ++
  "(?right (?BagTree ?T))) (?Elem (?key ?T) (?value Int)) (?Leaf)))")

/-- The sort parameters, the parameters, the sort and the body of `get`. -/
def bagGet : Sexp := pattern ("((?T) ((?x ?T) (?b (?Bag ?T))) Int " ++
  "((as ?treeGet (?T)) ?x ((as ?tree (?Bag ?T)) ?b)))")

/-- The sort parameters, the parameters, the sort and the body of `treeGet`. -/
def treeGet : Sexp := pattern ("((?T) ((?x ?T) (?b (?BagTree ?T))) Int " ++
  "(ite ((as (_ is ?Node) (?BagTree ?T)) ?b) " ++
  "(let ((?v1 ((as ?treeGet (?T)) ?x ((as ?left (?BagTree ?T)) ?b)))) " ++
  "(let ((?v2 ((as ?treeGet (?T)) ?x ((as ?right (?BagTree ?T)) ?b)))) " ++
  "(ite (= ((as ?op (?BagTree ?T)) ?b) 0) (+ ?v1 ?v2) " ++
  "(ite (= ((as ?op (?BagTree ?T)) ?b) 1) (ite (<= ?v1 ?v2) 0 (- ?v1 ?v2)) " ++
  "(ite (<= ?v1 ?v2) ?v1 ?v2))))) " ++
  "(ite (and ((as (_ is ?Elem) (?BagTree ?T)) ?b) (= ((as ?key (?BagTree ?T)) ?b) ?x)) " ++
  "((as ?value (?BagTree ?T)) ?b) 0)))")

/-- The sort parameters, the parameters, the sort and the body of `sameOn`: whether two trees have
the same multiplicities at the keys of a third. -/
def sameOn : Sexp := pattern ("((?T) ((?keys (?BagTree ?T)) (?b1 (?BagTree ?T)) (?b2 (?BagTree ?T))) Bool " ++
  "(ite ((as (_ is ?Node) (?BagTree ?T)) ?keys) " ++
  "(and ((as ?sameOn (?T)) ((as ?left (?BagTree ?T)) ?keys) ?b1 ?b2) ((as ?sameOn (?T)) ((as ?right (?BagTree ?T)) ?keys) ?b1 ?b2)) " ++
  "(or (not ((as (_ is ?Elem) (?BagTree ?T)) ?keys)) " ++
  "(= ((as ?treeGet (?T)) ((as ?key (?BagTree ?T)) ?keys) ?b1) ((as ?treeGet (?T)) ((as ?key (?BagTree ?T)) ?keys) ?b2)))))")

/-- The sort parameters, the parameters, the sort and the body of `equals`, the equivalence of the
quotient: the trees have the same multiplicities, which the type of the result says, and which the
body decides at the keys of both. -/
def bagEquals : Sexp := pattern ("((?T) ((?b1 (?BagTree ?T)) (?b2 (?BagTree ?T))) " ++
  "(! Bool :var ?res :restrict (= ?res (forall ((?x ?T)) (= ((as ?treeGet (?T)) ?x ?b1) ((as ?treeGet (?T)) ?x ?b2))))) " ++
  "(and ((as ?sameOn (?T)) ?b1 ?b1 ?b2) ((as ?sameOn (?T)) ?b2 ?b1 ?b2)))")

/-- The invariant of the trees: multiplicities are not negative. -/
def bagInvariant : Sexp := pattern ("((?T) ((?b (?BagTree ?T))) Bool " ++
  "(or (not ((as (_ is ?Elem) (?BagTree ?T)) ?b)) (>= ((as ?value (?BagTree ?T)) ?b) 0)))")

/-- A function that commands of SMT-LIB 3 define: its sort parameters, its parameters, its sort
and its body. -/
structure Function where
  params : List Sexp
  args : List Sexp
  range : Sexp
  body : Sexp

/-- The functions that `commands`, declarations and definitions of SMT-LIB 3, define. -/
def functions (commands : List Sexp) : List (String × Function) :=
  let signature : Sexp → Option (String × List Sexp × List Sexp × Sexp)
    | .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, range]] => some (f, ps, xs, range)
    | .expr [.atom f, .expr xs, range] => some (f, [], xs, range)
    | _ => none
  commands.flatMap fun c =>
    match c with
    | .expr [.atom "define-fun", .atom f, .expr xs, range, body]
    | .expr [.atom "define-fun-rec", .atom f, .expr xs, range, body] =>
      [(f, ⟨[], xs, range, body⟩)]
    | .expr [.atom "define-fun", .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, r, b]]]
    | .expr [.atom "define-fun-rec",
        .expr [.atom "par", .expr ps, .expr [.atom f, .expr xs, r, b]]] =>
      [(f, ⟨ps, xs, r, b⟩)]
    | .expr [.atom "define-funs-rec", .expr decs, .expr bodies] =>
      (decs.zip bodies).filterMap fun (d, body) =>
        (signature d).map fun (f, ps, xs, range) => (f, ⟨ps, xs, range, body⟩)
    | _ => []

/-- The datatypes that `commands` declare: each sort with its sort parameters and
constructors. -/
def datatypes (commands : List Sexp) : List (String × Sexp) :=
  commands.flatMap fun c =>
    match c with
    | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
      if sorts.length != decls.length then []
      else (sorts.zip decls).filterMap fun (s, decl) =>
        match s with
        | .expr [.atom d, _] => some (d, decl)
        | _ => none
    | _ => []

namespace Relation

/-- The symbol of the input among `ins` that stands for the identifier that `a`, a symbol of the
sources, stands for. -/
def inputOf (r : Relation) (a : String) (ins : List String) : Option String :=
  (r.output a).bind fun y => ins.find? fun b =>
    (r.input b).any fun x => Entry.identifier x == Entry.identifier y

/-- The symbol of the sources among `outs` that stands for the identifier that `a`, a symbol of
the input, stands for. -/
def sourceOf (r : Relation) (a : String) (outs : List String) : Option String :=
  (r.input a).bind fun x => outs.find? fun b =>
    (r.output b).any fun y => Entry.identifier x == Entry.identifier y

/-- `a` is the selector of index `index` of the constructor `name` of an encoder: a selector of
the sources, described by a constructor of that name that the input doesn't have. -/
def selector (r : Relation) (a : String) (name : String) (index : Nat) : Bool :=
  (r.output a).any fun e =>
    e.kind == "selector" && e.descriptions.getLast? == some s!"\"{index}\"" &&
      (Entry.id e).any fun d =>
        nameOf d == name && !r.inputs.any fun i => i.kind == "constructor" && Entry.id i == some d

/-- The symbol of the encoder of bags that `x`, a name of its definitions, stands for. -/
def bagSymbol (r : Relation) (x a : String) : Option Bool :=
  match x with
  | "Bag" => some (r.theory (.atom a) "sort" "Bag")
  | "BagTree" => some (r.theory (.atom a) "sort" "BagTree")
  | "Wrap" => some (r.theory (.atom a) "constructor" "Bag")
  | "tree" => some (r.selector a "Bag" 0)
  | "Node" | "Elem" | "Leaf" => some (r.theory (.atom a) "constructor" x)
  | "op" => some (r.selector a "Node" 0)
  | "left" => some (r.selector a "Node" 1)
  | "right" => some (r.selector a "Node" 2)
  | "key" => some (r.selector a "Elem" 0)
  | "value" => some (r.selector a "Elem" 1)
  | "get" => some (r.theory (.atom a) "function" "get")
  | "treeGet" => some (r.theory (.atom a) "function" "treeGet")
  | "sameOn" => some (r.theory (.atom a) "function" "sameOn")
  | _ => none

/-- `t` is `p` where each `?x` of `p` is the atom that `binding` gives it, extended. -/
partial def matchPattern (p t : Sexp) (binding : List (String × String)) :
    Option (List (String × String)) :=
  match p, t with
  | .atom x, .atom a =>
    if x.startsWith "?" then
      match binding.lookup x with
      | some b => if a == b then some binding else none
      | none => some ((x, a) :: binding)
    else if x == a then some binding else none
  | .expr ps, .expr ts =>
    if ps.length != ts.length then none
    else (ps.zip ts).foldlM (init := binding) fun b (p, t) => matchPattern p t b
  | _, _ => none

/-- Checks that `definition`, of the sources, is `pattern`, a definition of an encoder. -/
def theoryDefinition (r : Relation) (pattern definition : Sexp) : Lower Unit :=
  match matchPattern pattern definition [] with
  | some binding =>
    if binding.all (fun (x, a) => (r.bagSymbol (x.drop 1).toString a).getD true) &&
        (binding.map (·.2)).eraseDups.length == binding.length then pure ()
    else refuse s!"{text definition} is not the definition of the encoder"
  | none => refuse s!"{text definition} is not the definition of the encoder"

/-- The bag `b` of `out`, its tree `(tree b)`. -/
def treeOf (r : Relation) (out : Sexp) : Option Sexp :=
  match out with
  | .expr [.expr [.atom "as", .atom sel, .expr [b, _]], arg] =>
    if r.selector sel "Bag" 0 && r.theory b "sort" "Bag" then some arg else none
  | _ => none

mutual

/-- Checks that `o` is what the encoders make of `i`, where the variables that `i` binds face
those that `bound` gives. -/
partial def relate (r : Relation) (i o : Sexp) (bound : List (String × String)) : Lower Unit :=
  let bags := r.encoders.contains "bags"
  let all (xs ys : List Sexp) : Lower Unit :=
    if xs.length != ys.length then no i o
    else (xs.zip ys).forM fun (x, y) => r.relate x y bound
  match i, o with
  | .atom a, .atom b =>
    match bound.lookup a with
    | some b' => if b' == b then pure () else no i o
    | none =>
      match r.input a, r.output b with
      | some x, some y => if Entry.identifier x == Entry.identifier y then pure () else no i o
      | none, none => if a == b then pure () else no i o
      | some x, none => if a == b && Entry.builtin x then pure () else no i o
      | none, some y => if a == b && (Entry.builtin y || Entry.plainSort y) then pure () else no i o
  | .expr (.atom h :: args), .expr outs =>
    if bags && h == "Bag" then
      match args, outs with
      | [t], [b, t2] => if r.theory b "sort" "Bag" then r.relate t t2 bound else no i o
      | _, _ => no i o
    else if bags && isBagTerm i then
      match r.wrapped o with
      | some t => r.tree i t bound
      | none => no i o
    else if bags && h == "bag.multiplicity" then
      match args, outs with
      | [e, b], [.expr [.atom "as", g, .expr [_]], e2, b2] =>
        if r.theory g "function" "treeGet" then do r.operand b b2 bound; r.relate e e2 bound
        else no i o
      | _, _ => no i o
    else if bags && bagOps.contains h then no i o
    else if r.encoders.contains "map-merge" && h == "map.merge" then
      match args, outs with
      | [mask, m1, m2], [.expr [.atom "as", f, .expr [_, _]], mask2, n1, n2] =>
        if r.theory f "function" "mapMerge" then do
          r.relate mask mask2 bound; r.relate m1 n1 bound; r.relate m2 n2 bound
        else no i o
      | _, _ => all (.atom h :: args) outs
    else if binders.contains h || h == "let" then
      match args, outs with
      | [.expr xs, body], [.atom h2, .expr ys, body2] =>
        if h != h2 || xs.length != ys.length then no i o
        else do
          let pairs ← (xs.zip ys).mapM fun p =>
            match p with
            | (.expr [.atom x, s], .expr [.atom y, s2]) => do r.relate s s2 bound; pure (x, y)
            | _ => no i o
          r.relate body body2 (pairs ++ bound)
      | _, _ => all (.atom h :: args) outs
    else all (.atom h :: args) outs
  | .expr xs, .expr ys => all xs ys
  | _, _ => no i o

/-- Checks that `o` is the tree that the bag `i` is an operand as: `(tree b)` of what the encoders
make of `i`, the tree of a bag that `i` builds, or the trees of the branches of a conditional. -/
partial def operand (r : Relation) (i o : Sexp) (bound : List (String × String)) : Lower Unit :=
  match r.treeOf o, i, o with
  | some b, _, _ => r.relate i b bound
  | none, .expr [.atom "ite", c, t, e], .expr [.atom "ite", c2, t2, e2] =>
    do r.relate c c2 bound; r.operand t t2 bound; r.operand e e2 bound
  | none, _, _ => r.tree i o bound

/-- Checks that `o` is the tree of the bag that the encoder makes of `i`, a term that builds a
bag. -/
partial def tree (r : Relation) (i o : Sexp) (bound : List (String × String)) : Lower Unit :=
  -- `v2` is the multiplicity that the encoder makes of `v`
  let multiplicity (v v2 : Sexp) : Lower Unit :=
    match isInt v with
    | some n => if n > 0 then r.relate v v2 bound else if v2 == .atom "0" then pure () else no i o
    | none =>
      match v2 with
      | .expr [.atom "ite", .expr [.atom ">", v3, .atom "0"], v4, .atom "0"] => do
        r.relate v v3 bound; r.relate v v4 bound
      | _ => no i o
  match i, o with
  | .expr [.atom "as", .atom "bag.empty", t], .expr [.atom "as", _, .expr [_, t2]] =>
    if r.bagConstructor o "Leaf" then r.relate t t2 bound else no i o
  | .expr [.atom "bag.insert", b, e], _ =>
    match r.node o with
    | some (.atom "0", b2, .expr [head, e2, .atom "1"]) =>
      if r.bagConstructor head "Elem" then do r.operand b b2 bound; r.relate e e2 bound
      else no i o
    | _ => no i o
  | .expr [.atom h, a, b], _ =>
    if h == "bag.union" || h == "bag.difference" || h == "bag.intersection" then
      let code := if h == "bag.union" then "0" else if h == "bag.difference" then "1" else "2"
      match r.node o with
      | some (.atom c, a2, b2) =>
        if c == code then do r.operand a a2 bound; r.operand b b2 bound else no i o
      | _ => no i o
    else if h == "bag.singleton" then
      match o with
      | .expr [.atom "ite", .atom "false", leaf, sum] =>
        match r.bagConstructor leaf "Leaf", r.node sum with
        | true, some (.atom "0", leaf2, .expr [head, k2, v2]) =>
          if r.bagConstructor leaf2 "Leaf" && r.bagConstructor head "Elem" then do
            r.relate a k2 bound; multiplicity b v2
          else no i o
        | _, _ => no i o
      | _ => no i o
    else no i o
  | _, _ => no i o

end

/-- The variables that `xs` bind face those that `ys` bind, the sorts of parameters under
`bound`. -/
def bind (r : Relation) (xs ys : List Sexp) (bound : List (String × String)) (i o : Sexp) :
    Lower (List (String × String)) :=
  if xs.length != ys.length then no i o
  else (xs.zip ys).mapM fun p =>
    match p with
    | (.atom x, .atom y) => pure (x, y)
    | (.expr [.atom x, s], .expr [.atom y, s2]) => do r.relate s s2 bound; pure (x, y)
    | _ => no i o

end Relation

/-- Checks the input `input` of a certificate whose sources have the definitions
`sourceDefinitions` and the symbols `sourceSymbols`, and whose simplifications are
`simplifications`, and gives the number of constraints and functions that it checked: none when
the certificate has no input. -/
def check (input sourceDefinitions sourceSymbols : List Sexp) (simplifications : List Sexp := []) :
    Lower Nat :=
  match input with
  | [] => pure 0
  | .expr (.atom "encoders" :: names) :: .expr (.atom "definitions" :: definitions) :: rest => do
    let (lines, symbols) ← match rest.getLast? with
      | some (.expr (.atom "symbols" :: lines)) => pure (rest.dropLast, lines)
      | _ => refuse "the input of the certificate has no symbols"
    let encoders ← names.mapM fun n =>
      match n with
      | .atom t =>
        match unquote t with
        | some n => pure n
        | none => refuse s!"{t} is not the name of an encoder"
      | other => refuse s!"{text other} is not the name of an encoder"
    for n in encoders do
      if !known.contains n then refuse s!"the checker doesn't check the encoder {n}"
    let r : Relation := ⟨encoders, ← symbols.mapM entry, ← sourceSymbols.mapM entry⟩
    let inFuns := functions definitions
    let outFuns := functions sourceDefinitions
    -- the bodies of the functions that the solver simplified, before it did
    let originals := simplifications.filterMap fun
      | .expr (.atom "function" :: .atom f :: original :: _) => some (f, original)
      | _ => none
    let mut defined : List String := []
    for line in lines do
      match line with
      | .expr [.atom "constraint", i, .expr [.atom "encoded", o]] =>
        r.relate i o []
      -- a function of the sources: its body after the encoders is the body of its definition in
      -- the input, and what the solver simplified into the body of its source definition
      | .expr [.atom "function", call, .expr [.atom "encoded", body]] =>
        let (f, args) ← match call with
          | .expr [.atom "as", .atom f, _] => pure (f, [])
          | .expr (.expr [.atom "as", .atom f, _] :: args) => pure (f, args)
          | .expr (.atom f :: args) => pure (f, args)
          | .atom f => pure (f, [])
          | other => refuse s!"{text other} is not the call of a function"
        let some out := outFuns.lookup f
          | refuse s!"{f} is not a function of the source definitions"
        let params := out.args.map fun x => match x with
          | .expr (p :: _) => p
          | p => p
        if params != args then refuse s!"{text call} is not the call of {f} on its parameters"
        if (originals.lookup f).getD out.body != body then
          refuse s!"the body of {f} is not the simplification of its encoded body"
        match r.inputOf f (inFuns.map (·.1)) with
        | some g =>
          let some inp := inFuns.lookup g | pure ()
          let tparams ← r.bind inp.params out.params [] (.atom g) (.atom f)
          let ps ← r.bind inp.args out.args tparams (.atom g) (.atom f)
          r.relate inp.range out.range (ps ++ tparams)
          r.relate inp.body body (ps ++ tparams)
        | none => pure ()
        defined := f :: defined
      | other => refuse s!"{text other} is not a constraint or a function of the input"
    for (f, _) in outFuns do
      if !defined.contains f then refuse s!"the input doesn't say what {f} is the simplification of"
    -- the datatypes of the input are those of the sources
    let outData := datatypes sourceDefinitions
    for (d, decl) in datatypes definitions do
      match (r.sourceOf d (outData.map (·.1))).bind (List.lookup · outData) with
      | some decl2 =>
        match decl, decl2 with
        | .expr [.atom "par", .expr ps, cs], .expr [.atom "par", .expr ps2, cs2] =>
          r.relate cs cs2 (← r.bind ps ps2 [] decl decl2)
        | _, _ => r.relate decl decl2 []
      | none => pure ()
    -- the datatype and the functions of the encoder of bags are those of the encoder
    if encoders.contains "bags" then
      for (d, decl) in outData do
        if r.theory (.atom d) "sort" "Bag" then r.theoryDefinition bagDatatype decl
        if r.theory (.atom d) "sort" "BagTree" then r.theoryDefinition treeDatatype decl
      for (f, fn) in outFuns do
        for (name, pattern) in [("get", bagGet), ("treeGet", treeGet), ("sameOn", sameOn), ("equals", bagEquals),
            ("inv", bagInvariant)] do
          if r.theory (.atom f) "function" name then
            r.theoryDefinition pattern (.expr [.expr fn.params, .expr fn.args, fn.range, fn.body])
    pure lines.length
  | _ => refuse "the input of the certificate is not one"

end Inox.Encoders
