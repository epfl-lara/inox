/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reading
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The refinements of the types of variables

A variable of the input of a refined type is read as one of the type without its refinements, and
these as a constraint of the input (`varRefs`): the values of the refined type are those of the type
where the constraint holds. The reading of the input (`Inox.Joined.readInput`) and that of its
encoding (`Inox.Input.readInput`) read them in this way.
-/

namespace Inox.Joined

open Inox.Semantics Logos

/-- The type of a sort of a variable or of a function of the input that is read. -/
def primTy : Sexp → Option Ty
  | .atom "Int" => some .IntegerType
  | .atom "Bool" => some .BooleanType
  | .atom "Real" => some .RealType
  | .expr [.atom "_", .atom "BitVec", .atom n] =>
    if !n.isEmpty && n.all Char.isDigit && n.toNat! > 0 then some (.BVType true n.toNat!)
    else none
  | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", .atom n], .atom ":unsigned"] =>
    if !n.isEmpty && n.all Char.isDigit && n.toNat! > 0 then some (.BVType false n.toNat!)
    else none
  | _ => none

/-- The sort of a nested refinement `(! (! B :var y :restrict p) :var x :restrict q)`, without its
refinements, and the variables and predicates of these, innermost first. -/
def peelRefs : Nat → Sexp → Sexp × List (String × Sexp)
  | 0, s => (s, [])
  | n + 1, s => match s with
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
      let (b, rs) := peelRefs n base
      (b, rs ++ [(y, p)])
    | s => (s, [])

/-- Peel `k + 1` nested `(Set ... (Set (! base :var y :restrict p)))` wrappers from a sort Sexp. -/
def peelSetRef : Sexp → Option (Nat × Sexp × String × Sexp)
  | .expr [.atom "Set", .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p]] =>
    some (0, base, y, p)
  | .expr [.atom "Set", inner] =>
    (peelSetRef inner).map fun (k, base, y, p) => (k + 1, base, y, p)
  | _ => none

/-- The `(k + 1)`-nested set type `.SetType (... (.SetType T))`. -/
def nestSetTy : Nat → Ty → Ty
  | 0, T => .SetType T
  | k + 1, T => .SetType (nestSetTy k T)

def padA : Nat → String
  | 0 => ""
  | n + 1 => padA n ++ "a"

/-- Build the `(k + 1)`-nested universal set-membership constraint on `cur` with innermost
element predicate `e` over `y : T`, using fresh intermediate binders derived from `x` and `y`. -/
def nestSetPred (x y : Id) (T : Ty) (e : Expr) : Nat → Id → Expr
  | 0, cur => .Forall [.Param y T] (.Implies (.ElementOfSet (.Variable y) (.Variable cur)) e)
  | k + 1, cur =>
    let s := x ++ "_" ++ y ++ "_s" ++ padA k
    .Forall [.Param s (nestSetTy k T)]
      (.Implies (.ElementOfSet (.Variable s) (.Variable cur)) (nestSetPred x y T e k s))

/-- The type without refinements of a variable `x` of the sort `s`, where this sort is refined, with the
variables and the predicates of its refinements, and the constraint that these give once they are read. A
refinement of a primitive sort is `(let y x p)`, several, or those of another sort that `sortTy` reads, are
the conjunction of such constraints, and a set of refined elements is a set of the base sort whose
members satisfy the predicate, `(forall ((y B)) (=> (member y x) p))`, also in nested sets. A tuple
with refined components, whose predicates may mention the components before them, is the tuple of the
base sorts, and its constraint binds each named component to its variable around the conjunction of the
predicates. -/
def varRefs (sortTy : Sexp → Option Ty) (x : Id) (s : Sexp) :
    Option (Ty × List (String × Sexp) × (List Expr → Expr)) :=
  match s with
  | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] =>
    match primTy base with
    | some T => some (T, [(y, p)], fun es => .Let y (.Variable x) (es.headD (.BooleanLiteral true)))
    | none =>
      let (b, rs) := peelRefs 100 s
      let T? := match primTy b with
        | some T => some T
        | none => sortTy b
      T?.map fun T => (T, rs, fun es => .And ((rs.zip es).map fun (r, e) => .Let r.1 (.Variable x) e))
  | .expr (.atom "Tuple" :: xs) =>
    -- a tuple with a refined component is read as the tuple of the base sorts of its components, and
    -- the refinements as the predicates of its named components, each at the component and those
    -- before it, which the predicates of the components after them may mention
    let comps := xs.map fun
      | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => (some (y, p), base)
      | .expr [.atom "!", base, .atom ":var", .atom y] => (some (y, .atom "true"), base)
      | c => (none, c)
    if !xs.any (fun | .expr [.atom "!", _, .atom ":var", _, .atom ":restrict", _] => true | _ => false)
    then none else do
      let Ts ← comps.mapM fun (_, b) => (primTy b).orElse fun _ => sortTy b
      let named := comps.zipIdx.filterMap fun ((r, _), i) => r.map fun (y, p) => (y, p, i + 1)
      some (.TupleType Ts, named.map fun (y, p, _) => (y, p), fun es =>
        named.foldr (fun (y, _, i) e => .Let y (.TupleSelect (.Variable x) i) e) (.And es))
  | .expr [.atom "Set", _] => match peelSetRef s with
    | some (k, base, y, p) => (primTy base).map fun T => (nestSetTy k T, [(y, p)], fun es =>
        nestSetPred x y T (es.headD (.BooleanLiteral true)) k x)
    | none => none
  | _ => none

end Inox.Joined
