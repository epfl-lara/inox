/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Share
import all Inox.Certify.Share
import all Logos.Sexp

@[expose] public section

/-!
# Functions of the script that the certificate doesn't define

The solver compares two lambdas by the terms that they capture, and these may call functions that the solver has
no reason to unfold, as nothing applies the lambdas. The certificate has the definitions of the functions that it unfolds
only, as templates, so the other ones are symbols of the script that mean nothing, and the terms that call
them can't be those of the input.

`withDefs` adds the templates of these functions, which are read of their definitions in the sources
(`source-definitions`): the applications of function values are those of the dispatch functions of their types.
The lambdas of a body are symbols of the template, with their definitions (`names`), as Inox has them. There is no template for
a function whose body has quantifiers, or lambdas whose types nothing tells. It also adds those of the lambdas that Inox makes of operations of the bodies of
lambdas, such as `fun v => h v c` in `fun x => h (x c) c + 1`, where the certificate has none as the solver never needs their
values: it finds the operation in the lambda of the input. As with `shareTuples`, the certificate is only a witness: the input is the same
(`readInput_withDefs`), and the templates are checked as those of the certificate are.
-/

namespace Inox.Certify

open Inox Logos Inox.Joined
open Inox.Input (sectionOf)

/-- A function of the sources, or an instance of one: its name and that of its instance in the script, its
type parameters or the type arguments of the instance, its parameters, with their sorts, its result and its body. -/
structure SourceDef where
  name : String
  types : List Sexp
  params : List (String × Sexp)
  ret : Sexp
  body : Sexp

/-- The term `t` with the terms that `θ` has for its atoms, `n` deep. -/
def substAtoms (θ : List (String × Sexp)) : Nat → Sexp → Sexp
  | 0, t => t
  | n + 1, t => match t with
    | .atom a => (θ.lookup a).getD t
    | .expr ts => .expr (ts.map (substAtoms θ n))

/-- The functions of `source-definitions`. -/
def sourceDefs (certificate : Sexp) : List SourceDef :=
  let def_ (types : List Sexp) (f : String) (ps : List Sexp) (T b : Sexp) : List SourceDef :=
    match ps.mapM fun | .expr [.atom x, S] => some (x, S) | _ => none with
    | some ps => [⟨f, types, ps, T, b⟩]
    | none => []
  (sectionOf certificate "source-definitions").flatMap fun
    | .expr [.atom "define-fun", .atom f, .expr ps, T, b] | .expr [.atom "define-fun-rec", .atom f, .expr ps, T, b] =>
      def_ [] f ps T b
    | .expr [.atom "define-fun", .expr [.atom "par", .expr Xs, .expr [.atom f, .expr ps, T, b]]]
    | .expr [.atom "define-fun-rec", .expr [.atom "par", .expr Xs, .expr [.atom f, .expr ps, T, b]]] => def_ Xs f ps T b
    | .expr [.atom "define-funs-rec", .expr heads, .expr bodies] => (heads.zip bodies).flatMap fun
      | (.expr [.atom "par", .expr Xs, .expr [.atom f, .expr ps, T]], b) => def_ Xs f ps T b
      | (.expr [.atom f, .expr ps, T], b) => def_ [] f ps T b
      | _ => []
    | _ => []

/-- A datatype of the sources, or an instance of one: its name, its type parameters or the type arguments of the
instance, and its constructors, with their fields and their types. -/
structure SourceData where
  name : String
  types : List Sexp
  ctors : List (String × List (String × Sexp))

/-- The datatypes of `source-definitions`. -/
def sourceDatas (certificate : Sexp) : List SourceData :=
  let ctors (cs : List Sexp) : List (String × List (String × Sexp)) := cs.filterMap fun
    | .expr (.atom c :: fs) => some (c, fs.filterMap fun | .expr [.atom g, T] => some (g, T) | _ => none)
    | .atom c => some (c, [])
    | _ => none
  (sectionOf certificate "source-definitions").flatMap fun
    | .expr [.atom "declare-datatypes", .expr heads, .expr bodies] => (heads.zip bodies).filterMap fun
      | (.expr (.atom s :: _), .expr [.atom "par", .expr Xs, .expr cs]) => some ⟨s, Xs, ctors cs⟩
      | (.expr (.atom s :: _), .expr cs) => some ⟨s, [], ctors cs⟩
      | _ => none
    | _ => []

/-- The constructors of the instance `T` of a datatype of `ds`. -/
def ctorsAt (ds : List SourceData) (T : Sexp) : Option (List (String × List (String × Sexp))) :=
  let (s, Ts) := match T with
    | .expr (.atom s :: Ts) => (s, Ts)
    | .atom s => (s, [])
    | _ => ("", [])
  (ds.find? fun d => d.name == s && d.types.length == Ts.length).map fun d =>
    let θ := (d.types.zip Ts).filterMap fun
      | (.atom X, T) => some (X, T)
      | _ => none
    d.ctors.map fun (c, fs) => (c, fs.map fun (g, F) => (g, if θ.isEmpty then F else substAtoms θ 1000 F))

/-- The datatype without type parameters that the constructor or the field `f` is of. -/
def sortOfSym (ds : List SourceData) (f : String) : Option Sexp :=
  (ds.find? fun d => d.types.isEmpty && d.ctors.any fun (c, fs) => c == f || fs.any (·.1 == f)).map (.atom ·.name)

/-- A function of the sources at type arguments. -/
abbrev Inst := String × List Sexp

/-- The instance of the function `d` at the type arguments `Ts`. -/
def SourceDef.at (d : SourceDef) (Ts : List Sexp) : Option SourceDef :=
  if d.types.length != Ts.length then none else if Ts.isEmpty then some d else
  let θ := (d.types.zip Ts).filterMap fun
    | (.atom X, T) => some (X, T)
    | _ => none
  let on := substAtoms θ 1000
  some ⟨d.name, Ts, d.params.map fun (x, S) => (x, on S), on d.ret, on d.body⟩

/-- The dispatch functions that apply the function values, with their types, without refinements. -/
def dispatchTypes (certificate : Sexp) : List (Sexp × String) :=
  (sectionOf certificate "solver-symbols").filterMap fun
    | .expr [.atom d, .atom "application", _, T] => some (Lowering.erase T, d)
    | _ => none

/-- The names that the script has for the symbols of the sources that depend on types, from the tables of symbols, where the
two of a definition have one description. -/
structure ScriptNames where
  /-- the instances of functions -/
  insts : List (Inst × String)
  /-- the constructors and the selectors of the datatypes with type parameters, at a type -/
  heads : List ((String × Sexp) × String)
  sorts : List (Sexp × String)
  /-- the dispatch functions that apply the function values of a type -/
  dispatch : List (Sexp × String)
  /-- the functions of the sources -/
  defs : List SourceDef
  /-- the datatypes of the sources -/
  datas : List SourceData
  /-- the variables of the sources -/
  vars : List String

def scriptNames (certificate : Sexp) : ScriptNames :=
  let solver := sectionOf certificate "solver-symbols"
  let sources := (sectionOf certificate "source-symbols").filterMap fun
    | .expr (.atom f :: .atom "function" :: d :: _) => some ([.atom "function", d], f)
    | .expr (.atom c :: .atom "constructor" :: d :: _) => some ([.atom "constructor", d], c)
    | .expr (.atom g :: .atom "selector" :: d :: _ :: i :: _) => some ([.atom "selector", d, i], g)
    | _ => none
  { insts := solver.filterMap fun
      | .expr [.atom g, .atom "function", d] => (sources.lookup [.atom "function", d]).map fun f => ((f, []), g)
      -- a function with type parameters has a description of each of its type arguments, and then these
      | .expr (.atom g :: .atom "function" :: d :: Ds) => do
        let .expr Ts ← Ds.getLast? | none
        (sources.lookup [.atom "function", d]).map fun f => ((f, Ts.map Lowering.erase), g)
      | _ => none
    heads := solver.filterMap fun
      | .expr [.atom g, .atom "constructor", d, _, T] =>
        (sources.lookup [.atom "constructor", d]).map fun c => ((c, Lowering.erase T), g)
      | .expr [.atom g, .atom "selector", d, _, i, T] =>
        (sources.lookup [.atom "selector", d, i]).map fun c => ((c, Lowering.erase T), g)
      | _ => none
    sorts := solver.filterMap fun
      | .expr [.atom g, .atom "sort", _, T] => some (Lowering.erase T, g)
      | _ => none
    dispatch := dispatchTypes certificate
    defs := sourceDefs certificate
    datas := sourceDatas certificate
    vars := (sectionOf certificate "source-symbols").filterMap fun
      | .expr (.atom x :: .atom "variable" :: _) => some x
      | _ => none }

/-- The name in the script of an instance, which is its own where the tables have none. -/
def ScriptNames.inst (N : ScriptNames) (i : Inst) : String :=
  (N.insts.lookup (i.1, i.2.map Lowering.erase)).getD
    (if i.2.isEmpty then i.1 else "inox.instance." ++ i.1 ++ "." ++ hexOf (text (.expr i.2)))

/-- The sort that the script has for a sort of the sources: function values are their codes. -/
def scriptSort (N : ScriptNames) (types : List String) : Nat → Sexp → Option Sexp
  | 0, _ => none
  | n + 1, T => match N.sorts.lookup (Lowering.erase T) with
    | some S => some (.atom S)
    | none => match Lowering.erase T with
      | .atom a => if ["Int", "Bool", "Real", "String"].contains a || types.contains a then some (.atom a)
        else if a == "Char" then some (Lowering.bitVector 16) else none
      | .expr (.atom "->" :: _) => some (.atom "Int")
      | .expr [.atom "Array", K, V] =>
        do some (.expr [.atom "Array", ← scriptSort N types n K, ← scriptSort N types n V])
      | .expr [.atom "Set", E] => do some (.expr [.atom "Set", ← scriptSort N types n E])
      | .expr (.atom "_" :: is) => some (.expr (.atom "_" :: is))
      | _ => none

/-- A lambda of the body of a function: its symbol in the script, its type and its term in the sources. -/
structure BodyLam where
  name : String
  type : Sexp
  term : Sexp

/-- The types of the arguments and of the result of the constructor or the field `f` of the datatype `T`. -/
def ScriptNames.symType (N : ScriptNames) (f : String) (T : Sexp) : Option (List Sexp × Sexp) := do
  let cs ← ctorsAt N.datas T
  match cs.find? (·.1 == f) with
  | some (_, fs) => some (fs.map (·.2), T)
  | none => ((cs.flatMap (·.2)).find? (·.1 == f)).map fun p => ([T], p.2)

/-- `symType` of a symbol of a datatype without type parameters. -/
def ScriptNames.symType0 (N : ScriptNames) (f : String) : Option (List Sexp × Sexp) :=
  (sortOfSym N.datas f).bind (N.symType f)

/-- The types of the arguments of the head of a call: of the application of function values of the type `T`, or of a function,
a constructor or a field of the sources. -/
def ScriptNames.argTypes (N : ScriptNames) : Sexp → List (Option Sexp)
  | .expr [.atom "as", .atom "@", T@(.expr (.atom "->" :: Ts))] => some T :: Ts.map some
  | .expr [.atom "as", .atom f, T] => match N.symType f T, T with
    | some (Ts, _), _ => Ts.map some
    | none, .expr Ts =>
      (((N.defs.find? (·.name == f)).bind (·.at Ts)).map fun d => d.params.map (some ·.2)).getD []
    | none, _ => []
  | .atom f => match N.symType0 f with
    | some (Ts, _) => Ts.map some
    | none => ((N.defs.find? (·.name == f)).map fun d => d.params.map (some ·.2)).getD []
  | _ => []

/-- What a term of the sources has for a variable: its term in the script, its term in the sources, and its type, where
something tells it. -/
structure VarTerm where
  script : Sexp
  source : Sexp
  type : Option Sexp

/-- The type of a term of the sources, where the variables have the types of `Γ` and something tells it, `n` deep. -/
def ScriptNames.typeOf (N : ScriptNames) : Nat → List (String × Option Sexp) → Sexp → Option Sexp
  | 0, _, _ => none
  | n + 1, Γ, t => match t with
    | .atom a => if a == "true" || a == "false" then some (.atom "Bool") else
      if a.isNat then some (.atom "Int") else
      match Γ.lookup a with
      | some T => T
      | none => ((N.symType0 a).map (·.2)).or (((N.defs.find? (·.name == a)).filter (·.params.isEmpty)).map (·.ret))
    | .expr [.atom "lambda", .expr ps, b] =>
      let ps := ps.filterMap fun | .expr [.atom x, S] => some (x, S) | _ => none
      (N.typeOf n (ps.map (fun p => (p.1, some p.2)) ++ Γ) b).map fun U => .expr (.atom "->" :: (ps.map (·.2) ++ [U]))
    | .expr [.atom "let", .expr bs, b] =>
      N.typeOf n ((bs.filterMap fun | .expr [.atom x, e] => some (x, N.typeOf n Γ e) | _ => none) ++ Γ) b
    | .expr [.atom "ite", _, a, b] => (N.typeOf n Γ a).or (N.typeOf n Γ b)
    | .expr [.atom "as", .atom "emptyset", T] => some (.expr [.atom "Set", T])
    | .expr [.expr [.atom "as", .atom "const", T], _] => some T
    | .expr (.atom "insert" :: s :: _) | .expr [.atom "union", s, _] | .expr [.atom "intersection", s, _]
    | .expr [.atom "setminus", s, _] | .expr (.atom "store" :: s :: _) => N.typeOf n Γ s
    | .expr [.atom "select", m, _] => match N.typeOf n Γ m with
      | some (.expr [.atom "Array", _, V]) => some V
      | _ => none
    | .expr (.expr [.atom "as", .atom "@", .expr (.atom "->" :: Ts)] :: _) => Ts.getLast?
    | .expr (.expr [.atom "as", .expr _, _] :: _) | .expr (.expr [.atom "_", .atom "is", _] :: _) => some (.atom "Bool")
    | .expr [.atom "as", .atom f, T] | .expr (.expr [.atom "as", .atom f, T] :: _) =>
      ((N.symType f T).map (·.2)).or <| match T with
        | .expr Ts => ((N.defs.find? (·.name == f)).bind (·.at Ts)).map (·.ret)
        | _ => none
    | .expr (.atom f :: args) =>
      if ["+", "-", "*", "div", "mod", "rem", "/"].contains f then args.head?.bind (N.typeOf n Γ) else
      if ["=", "<", "<=", ">", ">=", "not", "and", "or", "=>", "distinct", "member", "subset"].contains f then some (.atom "Bool") else
      ((N.symType0 f).map (·.2)).or (((N.defs.find? (·.name == f)).filter (·.types.isEmpty)).map (·.ret))
    | _ => none

/-- The atoms of a term, `n` deep. -/
def atomsOf : Nat → Sexp → List String
  | 0, _ => []
  | n + 1, t => match t with
    | .atom a => [a]
    | .expr ts => ts.flatMap (atomsOf n)

/-- The term of the script for a term of the sources, of the type `ty` where something tells it, where `θ` has for the
variables what stands for them, if it has no quantifiers. Its lambdas are symbols named
after `pre`, which it adds to those before (`BodyLam`). The applications of function values of a type that the script
applies none of are those of `Lowering.applyName`. -/
def scriptTerm (N : ScriptNames) (types : List String) (pre : String) :
    Nat → List (String × VarTerm) → Option Sexp → Sexp → StateT (List BodyLam) Option Sexp
  | 0, _, _, _ => failure
  | n + 1, θ, ty, t =>
    let head (f : String) (T : Sexp) : Option String :=
      if f == "@" then
        let T := Lowering.erase T
        some (((N.dispatch.find? (·.1 == T)).map (·.2)).getD (Inox.Lowering.applyName T)) else
      match N.heads.lookup (f, Lowering.erase T) with
      | some g => some g
      | none => match T with
        | .expr Ts => if N.sorts.any (·.1 == Lowering.erase T) then none else some (N.inst (f, Ts))
        | _ => none
    -- a symbol of a datatype without type parameters
    let head0 (f : String) : String := (((sortOfSym N.datas f).bind fun T => N.heads.lookup (f, T))).getD f
    let on (Ts : List (Option Sexp)) (es : List Sexp) : StateT (List BodyLam) Option (List Sexp) :=
      es.zipIdx.mapM fun (e, i) => scriptTerm N types pre n θ ((Ts[i]?).getD none) e
    let typed (e : Sexp) : Option Sexp := N.typeOf 1000 (θ.map fun p => (p.1, p.2.type)) e
    -- the types of the keys and of the values of a map, and of the elements of a set
    let parts (T : Option Sexp) : Option Sexp × Option Sexp := match T with
      | some (.expr [.atom "Array", K, V]) => (some K, some V)
      | some (.expr [.atom "Set", E]) => (some E, none)
      | _ => (none, none)
    match t with
    -- sets, as `Lowering.Tables.lower` writes them: a set begins with its first element where this has no variable
    | .expr [.atom "as", .atom "emptyset", T] => do
      return .expr [.atom "as", .atom "set.empty", .expr [.atom "Set", ← scriptSort N types 100 T]]
    | .expr (.atom "insert" :: s :: es) => do
      let E := (parts (ty.or (typed s))).1
      let es' ← on (es.map fun _ => E) es
      match s, es, es' with
      | .expr [.atom "as", .atom "emptyset", _], e :: _, e' :: rest =>
        if !(atomsOf 1000 e).any fun a => N.vars.contains a || (θ.lookup a).isSome then
          let one := Sexp.expr [.atom "set.singleton", e']
          return if rest.isEmpty then one else .expr (.atom "set.insert" :: (rest ++ [one]))
        else return .expr (.atom "set.insert" :: (es' ++ [← scriptTerm N types pre n θ ty s]))
      | _, _, _ => return .expr (.atom "set.insert" :: (es' ++ [← scriptTerm N types pre n θ ty s]))
    -- maps
    | .expr [.expr [.atom "as", .atom "const", T], d] => do
      return .expr [.expr [.atom "as", .atom "const", ← scriptSort N types 100 T], ← scriptTerm N types pre n θ (parts (some T)).2 d]
    | .expr [.atom "store", m, k, v] => do
      let T := ty.or (typed m)
      return .expr [.atom "store", ← scriptTerm N types pre n θ T m, ← scriptTerm N types pre n θ (parts T).1 k,
        ← scriptTerm N types pre n θ (parts T).2 v]
    | .expr [.atom "select", m, k] => do
      return .expr [.atom "select", ← scriptTerm N types pre n θ none m, ← scriptTerm N types pre n θ (parts (typed m)).1 k]
    -- the sources give a substring by its end, and the script by its length
    | .expr [.atom "str.substr", x, i, j] => do
      let i' ← scriptTerm N types pre n θ none i
      let len ← match j with
        | .expr [.atom "+", i₂, k] =>
          if i₂ == i then scriptTerm N types pre n θ none k
          else return .expr [.atom "str.substr", ← scriptTerm N types pre n θ none x, i',
            .expr [.atom "-", ← scriptTerm N types pre n θ none j, i']]
        | _ => do pure (Sexp.expr [.atom "-", ← scriptTerm N types pre n θ none j, i'])
      return .expr [.atom "str.substr", ← scriptTerm N types pre n θ none x, i', len]
    -- the marks of literals, and the operations with indices
    | .expr [.atom "!", x, .atom ":unsigned"] | .expr [.atom "!", x, .atom ":signed"] | .expr [.atom "!", x, .atom ":char"] =>
      scriptTerm N types pre n θ ty x
    | .atom a => pure (((θ.lookup a).map (·.script)).getD (.atom (head0 a)))
    | .expr [.atom "as", .atom f, T] => (head f T).map .atom
    | .expr (h@(.expr [.atom "as", .atom f, T]) :: args) => do
      return .expr (.atom (← head f T) :: (← on (N.argTypes h) args))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom c], T], e] => do
      return .expr [.expr [.atom "_", .atom "is", .atom (← N.heads.lookup (c, Lowering.erase T))], ← scriptTerm N types pre n θ none e]
    | .expr [.expr [.atom "_", .atom "is", .atom c], e] => do
      return .expr [.expr [.atom "_", .atom "is", .atom (head0 c)], ← scriptTerm N types pre n θ none e]
    | .expr (.expr (.atom "_" :: .atom f :: is) :: args) => do
      if f == "is" then failure else
      return .expr (.expr (.atom "_" :: .atom f :: is) :: (← on [] args))
    | .expr [.atom "let", .expr bs, b] => do
      let bs ← bs.mapM fun
        | .expr [.atom x, e] => do
          let e' ← scriptTerm N types pre n θ none e
          return (x, ⟨e', match e with
            | .expr (.atom "lambda" :: _) => e'
            | _ => substAtoms (θ.map fun p => (p.1, p.2.source)) 1000 e, N.typeOf 1000 (θ.map fun p => (p.1, p.2.type)) e⟩)
        | _ => failure
      scriptTerm N types pre n (bs ++ θ) ty b
    | .expr [.atom "ite", c, a, b] => do
      return .expr [.atom "ite", ← scriptTerm N types pre n θ none c, ← scriptTerm N types pre n θ ty a, ← scriptTerm N types pre n θ ty b]
    | .expr [.atom "lambda", ps@(.expr xs), b] => do
      let ty ← ty.or (N.typeOf 1000 (θ.map fun p => (p.1, p.2.type)) t)
      let own := xs.filterMap fun | .expr [.atom x, _] => some x | _ => none
      let θs := (θ.map fun p => (p.1, p.2.source)).filter fun p => !own.contains p.1
      let l := pre ++ toString (← get).length
      modify (· ++ [⟨l, ty, .expr [.atom "lambda", ps, substAtoms θs 1000 b]⟩])
      return .atom l
    | .expr (.atom f :: args) =>
      if ["forall", "exists", "choice", "assume", "as", "match", "!", "error"].contains f then failure else do
        return .expr (.atom ((Lowering.Tables.setOperations.lookup f).getD (head0 f)) :: (← on (N.argTypes (.atom f)) args))
    | _ => failure

/-- The names that the commands declare functions or constants as, with the sorts of their arguments. -/
def declared (commands : List Sexp) : List (String × List Sexp × Sexp) :=
  commands.filterMap fun
    | .expr [.atom "declare-fun", .atom f, .expr Ts, U] => some (f, Ts, U)
    | _ => none

/-- The functions that a term may call, `n` deep, with their type arguments. -/
def calledInsts : Nat → Sexp → List Inst
  | 0, _ => []
  | n + 1, t => match t with
    | .atom a => [(a, [])]
    | .expr (.expr [.atom "as", .atom f, .expr Ts] :: args) => (f, Ts) :: args.flatMap (calledInsts n)
    | .expr ts => ts.flatMap (calledInsts n)

/-- The functions of `ds` that `fs` and their bodies call, other than those of `seen`, `n` at most. -/
def calledDefs (ds : List SourceDef) : Nat → List Inst → List Inst → List SourceDef
  | 0, _, _ => []
  | n + 1, seen, fs =>
    let next := (fs.filter (!seen.contains ·)).findSome? fun (f, Ts) => (ds.find? (·.name == f)).bind (·.at Ts)
    match next with
    | none => []
    | some d => d :: calledDefs ds n ((d.name, d.types) :: seen) (calledInsts 1000 d.body ++ fs)

/-- A template to add to a certificate: the declarations and the clause of the script, what the template has after its
number, and what it is the body of. -/
structure NewTemplate where
  decls : List Sexp
  clause : Sexp
  params : List Sexp
  content : Sexp
  tag : String
  /-- The rows of the parameters that the certificate doesn't have, in the tables of symbols. -/
  symbols : List Sexp := []
  /-- The rows of the functions that the certificate doesn't have, in the table of the symbols of the solver. -/
  functions : List Sexp := []

/-- Two rows of a table of symbols are of the same symbol. -/
def headIs : Sexp → Sexp → Bool
  | .expr (.atom f :: _), .expr (.atom g :: _) => f == g
  | _, _ => false

/-- The datatypes that the commands declare. -/
def datatypesOf (commands : List Sexp) : List String :=
  commands.flatMap fun
    | .expr [.atom "declare-datatypes", .expr heads, _] => heads.filterMap fun
      | .expr [.atom a, .atom "0"] => some a
      | _ => none
    | _ => []

/-- The template of the function `d`, the `i`th, where the script and the templates declare `known` and the datatypes `types`,
if its definition can be read. -/
def defTemplate (N : ScriptNames) (types : List String) (known : List (String × List Sexp × Sexp)) (d : SourceDef)
    (i : Nat) (row : List Sexp) : Option NewTemplate := do
  let start := "start!def" ++ toString i
  let g := N.inst (d.name, d.types)
  let decl ← match known.find? (·.1 == g) with
    | some (_, Ts, _) => some (Ts, [])
    | none => do
      let Ts ← d.params.mapM fun p => scriptSort N types 100 p.2
      some (Ts, [Sexp.expr [.atom "declare-fun", .atom g, .expr Ts, ← scriptSort N types 100 d.ret]])
  if decl.1.length != d.params.length then none else
  let xs := if d.types.isEmpty then d.params.map (·.1)
    else (List.range d.params.length).map fun k => "v!def" ++ toString i ++ "!" ++ toString k
  let vars := xs.map Sexp.atom
  let call (f : Sexp) : Sexp := if vars.isEmpty then f else .expr (f :: vars)
  let (body, lams) ← (scriptTerm N types ("lambda!def" ++ toString i ++ "!") 1000
    ((d.params.zip vars).map fun (p, v) => (p.1, ⟨v, v, some p.2⟩)) (some d.ret) d.body).run []
  some {
    decls := decl.2 ++ .expr [.atom "declare-fun", .atom start, .expr [], .atom "Bool"] ::
      (((xs.zip decl.1).filter fun p => !known.any (·.1 == p.1)).map fun p =>
        .expr [.atom "declare-fun", .atom p.1, .expr [], p.2]) ++
      lams.map fun l => .expr [.atom "declare-fun", .atom l.name, .expr [], .atom "Int"]
    clause := .expr [.atom "=>", .atom start, .expr [.atom "=", call (.atom g), body]]
    params := .atom start :: vars
    content := .expr (.atom "definition" ::
      call (if d.types.isEmpty then .atom d.name else .expr [.atom "as", .atom d.name, .expr d.types]) ::
      if lams.isEmpty then [] else [.expr (.atom "names" :: lams.map fun l => .expr [.atom l.name, l.term])])
    tag := "function"
    symbols := (if d.types.isEmpty then [] else
      (xs.zip d.params).map fun (x, p) => .expr [.atom x, .atom "variable", .atom "\"v\"", .atom "\"\"", p.2]) ++
      lams.map fun l => .expr [.atom l.name, .atom "variable", .atom "\"lambda\"", .atom "\"\"", l.type]
    functions := if N.insts.any (·.2 == g) then [] else row }

/-- The lambdas of a term of the input, `n` deep, with the names of their parameters. -/
def inputLams : Nat → Sexp → List (List String × Sexp)
  | 0, _ => []
  | n + 1, t => match t with
    | .expr [.atom "lambda", .expr ps, b] =>
      (ps.filterMap fun | .expr [.atom x, _] => some x | _ => none, b) :: inputLams n b
    | .expr ts => ts.flatMap (inputLams n)
    | _ => []

/-- The functions of the sources that have templates, and those that the script declares or that the lambdas of the
constraint call. -/
def defRoots (certificate : Sexp) : List Inst × List Inst :=
  let N := scriptNames certificate
  let have_ := (sectionOf certificate "templates").flatMap fun
    | .expr (_ :: _ :: .expr (.atom "definition" :: .expr (.atom f :: _) :: _) :: _) => [(f, [])]
    | .expr (_ :: _ :: .expr (.atom "definition" :: .expr (.expr [.atom "as", .atom f, .expr Ts] :: _) :: _) :: _) =>
      [(f, Ts)]
    | _ => []
  let script := (declared (sectionOf certificate "script")).map (·.1)
  let lams := (sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: t :: _) => (inputLams 1000 t).flatMap fun p => calledInsts 1000 p.2
    | _ => []
  (have_, List.eraseDups (N.insts.filterMap (fun (i, g) => if script.contains g then some i else none) ++
    (script.map fun f => (f, [])) ++ lams))

/-- The templates of the functions of `defRoots` that have none, and of those that their bodies call. The script and the
templates have the commands `cmds`. A function has one only if those that it calls can be read. -/
def defTemplates (certificate : Sexp) (cmds : List Sexp) : List NewTemplate :=
  let N := scriptNames certificate
  let ds := sourceDefs certificate
  let types := datatypesOf cmds
  let known := declared cmds
  let (have_, roots) := defRoots certificate
  let rows := (sectionOf certificate "source-symbols").filterMap fun
    | .expr (.atom f :: .atom "function" :: d :: _) => some (f, d)
    | _ => none
  let (_, out) := roots.foldl (init := (have_, ([] : List NewTemplate))) fun (seen, out) (i : Inst) =>
    let new := calledDefs ds 200 seen [i]
    let made := new.zipIdx.mapM fun (d, k) => defTemplate N types known d (out.length + k)
      (((rows.lookup d.name).map fun desc => Sexp.expr <|
        [Sexp.atom (N.inst (d.name, d.types)), Sexp.atom "function", desc] ++
          (if d.types.isEmpty then [] else d.types.map (fun _ => Sexp.atom "\"\"") ++ [Sexp.expr d.types])).toList)
    match made with
    | some ts => (seen ++ new.map fun d => (d.name, d.types), out ++ ts)
    | none => (seen, out)
  out

/-- The datatypes that a sort or a term mentions, `n` deep, without refinements. -/
def datasIn (ds : List SourceData) : Nat → Sexp → List Sexp
  | 0, _ => []
  | n + 1, t =>
    let here := if (ctorsAt ds t).isSome then [Lowering.erase t] else []
    here ++ match t with
      | .atom _ => []
      | .expr ts => ts.flatMap (datasIn ds n)

/-- The datatypes `todo` and those that their fields mention, other than those of `seen`, `n` at most. -/
def closeDatas (ds : List SourceData) : Nat → List Sexp → List Sexp → List Sexp
  | 0, _, _ => []
  | n + 1, seen, todo => match todo.find? (!seen.contains ·) with
    | none => []
    | some T =>
      let fields := ((ctorsAt ds T).getD []).flatMap fun p => p.2.flatMap fun q => datasIn ds 1000 q.2
      T :: closeDatas ds n (T :: seen) (todo ++ fields)

/-- `certificate` with the datatypes that its script doesn't declare and that the functions of `defRoots`, and those that
these call, mention where they have no template: the declarations are in the script of the templates, and the rows of
the datatypes, of their constructors and of their fields in the table of the solver's symbols. -/
def withSorts (certificate : Sexp) : Sexp :=
  let N := scriptNames certificate
  let (have_, roots) := defRoots certificate
  let used := (calledDefs N.defs 200 have_ roots).flatMap fun d =>
    (d.ret :: d.body :: d.params.map (·.2)).flatMap (datasIn N.datas 1000)
  let new := closeDatas N.datas 100 (N.sorts.map (·.1)) used.eraseDups
  if new.isEmpty then certificate else
  let named (x : String) (T : Sexp) : String := "inox.sort." ++ x ++ "." ++ hexOf (text T)
  let datas := new.filterMap fun T => (ctorsAt N.datas T).map fun cs => (T, cs)
  let N := { N with sorts := N.sorts ++ new.map fun T => (T, named "" T) }
  let bodies : Option (List Sexp) := datas.mapM fun (T, cs) =>
    (cs.mapM fun (c, (fs : List (String × Sexp))) => do
      let Fs ← fs.mapM fun (g, F) => do some (Sexp.expr [.atom (named g T), ← scriptSort N [] 100 F])
      some (Sexp.expr (.atom (named c T) :: Fs))).map Sexp.expr
  match bodies with
  | none => certificate
  | some bodies =>
    let data := Sexp.expr [.atom "declare-datatypes",
      .expr (datas.map fun (T, _) => .expr [.atom (named "" T), .atom "0"]), .expr bodies]
    let descr := (sectionOf certificate "source-symbols").filterMap fun
      | .expr (.atom c :: .atom "constructor" :: d :: _) => some (c, d)
      | _ => none
    let rows : List Sexp := datas.flatMap fun (T, cs) => Sexp.expr [.atom (named "" T), .atom "sort", .atom "\"\"", T] ::
      cs.flatMap fun (c, fs) =>
        let d := (descr.lookup c).getD (.atom "\"\"")
        Sexp.expr [.atom (named c T), .atom "constructor", d, .atom "\"\"", T] :: fs.zipIdx.map fun ((g, _), i) =>
          Sexp.expr [.atom (named g T), .atom "selector", d, .atom "\"\"", .atom ("\"" ++ toString i ++ "\""), T]
    mapSections (fun
      | "templates", .expr (.atom "script" :: cmds) :: ts => .expr (.atom "script" :: (cmds ++ [data])) :: ts
      | "solver-symbols", items => items ++ rows
      | _, items => items) certificate

/-- The operands of an operation that Inox makes a lambda of its own, the function first for an application, and the operation
on others (`Inox.Joined.opArgs`). -/
def opKids : Sexp → Option (List Sexp × (List Sexp → Sexp))
  | .expr (.expr [.atom "as", .atom "@", T] :: es) => some (es, fun es => .expr (.expr [.atom "as", .atom "@", T] :: es))
  | .expr [.atom f, a, b] => if ["div", "mod", "rem"].contains f then some ([a, b], fun es => .expr (.atom f :: es)) else none
  | _ => none

/-- The applications in the body `e` of a lambda of the script of the lambdas that `lams` has, with their types and
the operations that they stand for in the body `b` of the lambda of the input of the parameters `ys`: Inox makes the operands
that mention these the arguments of such a lambda. -/
def opsOf (lams : String → Bool) (ys : List String) : Nat → Sexp → Sexp → List (String × Sexp × Sexp)
  | 0, _, _ => []
  | n + 1, e, b =>
    let under (es bs : List Sexp) : List (String × Sexp × Sexp) :=
      if es.length != bs.length then [] else (es.zip bs).flatMap fun (e, b) => opsOf lams ys n e b
    match e with
    | .expr (.expr [.atom "as", .atom "@", T] :: .atom l :: args) =>
      if lams l then
        let own := ((opKids b).map (·.1)).getD [] |>.filter fun k => (atomsOf 1000 k).any ys.contains
        if own.length != args.length || args.isEmpty then [] else (l, T, b) :: under args own
      else match b with
        | .expr (_ :: bs) => under (.atom l :: args) bs
        | _ => []
    | .expr es => match b with
      | .expr bs => under es bs
      | _ => []
    | _ => []

/-- The lambdas that the script names without a template of their applications, which are of operations of the lambdas of
the input that have templates (`opsOf`): each with its type, the variable that starts the lambda and the operation, and the
variables of the lambda around it. -/
def missingLams (certificate : Sexp) : List (String × Sexp × String × List String × Sexp) :=
  let have_ := (sectionOf certificate "templates").filterMap fun
    | .expr (_ :: _ :: .expr [.atom "function", .expr (.expr [.atom "as", .atom "@", _] :: .atom l :: _), e] :: _) => some (l, e)
    | _ => none
  let starts := (sectionOf certificate "rules").filterMap fun
    | .expr (.atom "SameLambda" :: .expr (.atom "args" :: .expr [.atom "start", .atom s] ::
        .expr [.atom "lambda", .atom l] :: _) :: _) => some (l, s)
    | _ => none
  let lams := fun l => (starts.lookup l).isSome && (have_.lookup l).isNone
  if starts.all fun p => (have_.lookup p.1).isSome then [] else
  let inputs := (sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: t :: _) => inputLams 1000 t
    | _ => []
  let all := have_.flatMap fun (_, e) => inputs.flatMap fun (ys, b) =>
    (opsOf lams ys 1000 e b).filterMap fun (l, T, t) => (starts.lookup l).map fun s => (l, T, s, ys, t)
  all.foldl (fun acc q => if acc.any (·.1 == q.1) then acc else acc ++ [q]) []

/-- The templates of the lambdas of `missingLams` whose operations can be read. -/
def lamTemplates (certificate : Sexp) (cmds : List Sexp) : List NewTemplate :=
  let types := datatypesOf cmds
  let N := scriptNames certificate
  (missingLams certificate).zipIdx.filterMap fun ((l, T, start, ys, t), i) => do
    let (es, op) ← opKids t
    let d ← (N.dispatch.find? (·.1 == Lowering.erase T)).map (·.2)
    let Ts ← match T with
      | .expr (.atom "->" :: Ts) => Ts.dropLast.mapM (scriptSort N types 100)
      | _ => none
    let (own, es) := es.foldl (init := (0, [])) fun (k, acc) e =>
      if (atomsOf 1000 e).any ys.contains then (k + 1, acc ++ [Sexp.atom ("v!op" ++ toString i ++ "!" ++ toString k)])
      else (k, acc ++ [e])
    if own != Ts.length then none else
    let xs := (List.range own).map fun k => Sexp.atom ("v!op" ++ toString i ++ "!" ++ toString k)
    let body := op es
    some {
      decls := (xs.zip Ts).map fun (x, S) => .expr [.atom "declare-fun", x, .expr [], S]
      clause := .expr [.atom "=>", .atom start,
        .expr [.atom "=", .expr (.atom d :: .atom l :: xs), ← (scriptTerm N types "" 1000 [] none body).run' []]]
      params := .atom start :: xs
      content := .expr [.atom "function", .expr (.expr [.atom "as", .atom "@", T] :: .atom l :: xs), body]
      tag := "lambda"
      symbols := (xs.zip (match T with | .expr (.atom "->" :: Ts) => Ts | _ => [])).map fun (x, S) =>
        .expr [x, .atom "variable", .atom "\"v\"", .atom "\"\"", S] }

/-- The templates `ts` of the certificate, whose script is `cmds`, with the ones `new`. -/
def addTemplates (new : List NewTemplate) (cmds ts : List Sexp) : List Sexp :=
  let asserts := (cmds.filter fun | .expr (.atom "assert" :: _) => true | _ => false).length
  .expr (.atom "script" :: (cmds ++ new.flatMap (·.decls) ++ new.map fun t => .expr [.atom "assert", t.clause])) :: ts ++
    new.zipIdx.map fun (t, i) => .expr [.atom (toString (ts.length + i)), .expr (.atom "params" :: t.params), t.content,
      .atom (toString (asserts + i)), .expr [.atom "tags", .expr [.atom t.tag, .atom "body"]]]

/-- `certificate` with templates, whose parameters the table of the solver's symbols has (`template-symbols`), with the
functions that only they apply function values with, for the functions of its script that have none (`defTemplates`), where their definitions can
be read, and for its lambdas of operations that have none (`missingLams`), if there are some. -/
def withDefs (certificate : Sexp) : Option Sexp :=
  let certificate := withSorts certificate
  match sectionOf certificate "templates" with
  | .expr (.atom "script" :: cmds) :: ts =>
    let all := sectionOf certificate "script" ++ cmds
    let new := defTemplates certificate all ++ lamTemplates certificate all
    if new.isEmpty then none else
    -- the functions that apply function values of types that nothing else of the certificate applies
    let applies := ((new.flatMap fun t => atomsOf 1000 t.clause).eraseDups).filterMap fun g =>
      (Inox.Lowering.applySort g).map fun T => Sexp.expr [.atom g, .atom "application", .atom "\"\"", T]
    some (mapSections (fun
      | "templates", _ => addTemplates new cmds ts
      | "solver-symbols", items => items ++ ((new.flatMap (·.functions) ++ applies).filter fun r => !items.any (headIs r)) ++
          [.expr (.atom "template-symbols" :: new.flatMap (·.symbols))]
      | _, items => items) certificate)
  | _ => none

theorem readInputKinds_withSorts (certificate : Sexp) :
    readInputKinds (withSorts certificate) = readInputKinds certificate := by
  unfold withSorts
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact readInputKinds_mapSections _ certificate

/-- The input that a certificate reads is that of `withDefs` of it. -/
theorem readInputKinds_withDefs {certificate c : Sexp} (h : withDefs certificate = some c) :
    readInputKinds c = readInputKinds certificate := by
  unfold withDefs at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      exact (readInputKinds_mapSections _ _).trans (readInputKinds_withSorts certificate)
  · cases h

theorem readInput_withDefs {certificate c : Sexp} (h : withDefs certificate = some c) (sk gd ps : Bool) :
    readInput c sk gd ps = readInput certificate sk gd ps := by
  unfold readInput
  rw [readInputKinds_withDefs h]

/-- `certificate` with the declarations in its script of the functions and of the variables of the input that only its templates
declare, as those that nothing but a lambda captures and those that only the bodies of functions call: Logos names a constant by the place of its declaration, which the functions that lift the lambdas
come before for a template's. -/
def withVarDecls (certificate : Sexp) : Sexp :=
  let script := sectionOf certificate "script"
  match sectionOf certificate "templates" with
  | .expr (.atom "script" :: cmds) :: _ =>
    let vars := (sectionOf certificate "lowering").flatMap fun
      | .expr (.atom "names" :: ps) => ps.filterMap fun
        | .expr [.atom _, .atom b] => some b
        | _ => none
      | _ => []
    let new := cmds.filter fun
      | c@(.expr [.atom "declare-fun", _, .expr (_ :: _), _]) => !script.contains c
      | c@(.expr [.atom "declare-fun", .atom x, .expr [], _]) | c@(.expr [.atom "declare-const", .atom x, _]) =>
        vars.contains x && !script.contains c
      | _ => false
    if new.isEmpty then certificate else
    let data := cmds.filter fun
      | c@(.expr (.atom "declare-datatypes" :: _)) => !script.contains c
      | _ => false
    mapSections (fun
      | "script", items => items ++ data ++ new
      | _, items => items) certificate
  | _ => certificate

theorem readInput_withVarDecls (certificate : Sexp) (sk gd ps : Bool) :
    readInput (withVarDecls certificate) sk gd ps = readInput certificate sk gd ps := by
  unfold readInput
  have : readInputKinds (withVarDecls certificate) = readInputKinds certificate := by
    unfold withVarDecls
    dsimp only
    split
    · split
      · rfl
      · exact readInputKinds_mapSections _ certificate
    · rfl
  rw [this]

/-- The atoms of `s`, and those of `acc`. -/
partial def atomsInto (acc : Std.HashSet String) : Sexp → Std.HashSet String
  | .atom a => acc.insert a
  | .expr es => es.foldl atomsInto acc

/-- The proof `cpc` without the assumptions that none of its steps mentions: the solver states all the asserts of its script,
also those that its proof doesn't use. -/
def dropUnused (cpc : List Sexp) : List Sexp :=
  let steps := cpc.filter fun
    | .expr (.atom "step" :: _) | .expr (.atom "step-pop" :: _) => true
    | _ => false
  if steps.isEmpty then cpc else
  let used := steps.foldl atomsInto {}
  cpc.filter fun
    | .expr (.atom "assume" :: .atom name :: _) => used.contains name
    | _ => true

/-- `certificate` without the assumptions that its proof doesn't use (`dropUnused`), marked so that the facts of its script that
aren't among the others needn't hold (`usedSteps`). -/
def withUsed (certificate : Sexp) : Sexp :=
  mapSections (fun
    | "cpc", items => usedMark :: dropUnused items
    | _, items => items) certificate

theorem readInput_withUsed (certificate : Sexp) (sk gd ps : Bool) :
    readInput (withUsed certificate) sk gd ps = readInput certificate sk gd ps := by
  unfold readInput
  rw [show readInputKinds (withUsed certificate) = readInputKinds certificate from readInputKinds_mapSections _ certificate]

/-- The certificates to read for `certificate`, which have its input: with templates for the functions that have none
(`withDefs`), if there are such functions, and without. The script declares the functions and the variables of the input
(`withVarDecls`), and the types of tuples whose components the script gives the same sorts
share a datatype in them (`shareTuples`). Those whose proofs only assume what they use (`withUsed`) need fewer facts of the
script to hold. Those with all the facts may still be accepted where they aren't, as one fact can follow from another that the
proof doesn't use. The former are first where the certificate has quotients, bags or lambdas, as their facts are slow to show, and last otherwise,
as the search for a fact that needs one left out may take long: this only changes the time. -/
def certificatesOf (certificate : Sexp) : List Sexp :=
  let c := withVarDecls (shareTuples certificate)
  let cs := ((withDefs c).map withVarDecls).toList ++ [c]
  if (atomsInto {} certificate).toList.any (fun a => a == "quotient" || a == "lambda" || a == "Bag" || a.startsWith "bag.") then cs.map withUsed ++ cs else cs ++ cs.map withUsed

theorem readInput_certificatesOf {certificate c : Sexp} (h : c ∈ certificatesOf certificate) (sk gd ps : Bool) :
    readInput c sk gd ps = readInput certificate sk gd ps := by
  have hc : readInput (withVarDecls (shareTuples certificate)) sk gd ps = readInput certificate sk gd ps :=
    (readInput_withVarDecls _ _ _ _).trans (readInput_shareTuples _ _ _ _)
  have key : ∀ c ∈ ((withDefs (withVarDecls (shareTuples certificate))).map withVarDecls).toList ++
      [withVarDecls (shareTuples certificate)], readInput c sk gd ps = readInput certificate sk gd ps := by
    intro c h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
      exact ((readInput_withVarDecls _ _ _ _).trans (readInput_withDefs hd _ _ _)).trans hc
    · cases List.mem_singleton.mp h
      exact hc
  have key' : ∀ {c}, c ∈ (((withDefs (withVarDecls (shareTuples certificate))).map withVarDecls).toList ++
      [withVarDecls (shareTuples certificate)]).map withUsed → readInput c sk gd ps = readInput certificate sk gd ps := by
    intro c h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    exact (readInput_withUsed _ _ _ _).trans (key d hd)
  unfold certificatesOf at h
  dsimp only at h
  split at h
  · exact (List.mem_append.mp h).elim key' (key c)
  · exact (List.mem_append.mp h).elim (key c) key'

end Inox.Certify
