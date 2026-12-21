/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Value → Int}

/-! ## Matching the names -/

/-- The names of the input matched with those of the lowered expressions: of variables, of
functions, of constructors and of fields. -/
structure Names where
  vars : List (Id × Id) := []
  funs : List (Id × Id) := []
  ctors : List (Id × Id) := []
  fields : List (Id × Id) := []
  /-- the variables of function values, with the functions that their applications call -/
  apps : List (Id × Id) := []
  /-- the uninterpreted functions, with the functions of no parameters that give the codes of
  their interpretations -/
  unints : List (Id × Id) := []
  /-- the variables of curried function values, with the functions that the applications of
  the results of their applications call -/
  rapps : List (Id × Id) := []
  /-- the variables of the query that name the closures of lambdas, with the parameters and the
  bodies of the lambdas -/
  lams : List (Id × List Param × Expr) := []

def Names.app (a b : Names) : Names :=
  ⟨a.vars ++ b.vars, a.funs ++ b.funs, a.ctors ++ b.ctors, a.fields ++ b.fields,
    a.apps ++ b.apps, a.unints ++ b.unints, a.rapps ++ b.rapps, a.lams ++ b.lams⟩

/-- The expressions that hold where `q` does: the conjuncts of a conjunction, and the premise
and the negation of the conclusion of the negation of an implication, `n` deep. -/
def conjs : Nat → Expr → List Expr
  | 0, q => [q]
  | n + 1, .And qs => qs.flatMap (conjs n)
  | n + 1, .PropAnd qs => qs.flatMap (conjs n)
  | n + 1, .Not (.Implies a b) => conjs n a ++ conjs n (.Not b)
  | _ + 1, q => [q]

/-- Whether there are no names. -/
def Names.isEmpty (N : Names) : Bool :=
  N.vars.isEmpty && N.funs.isEmpty && N.ctors.isEmpty && N.fields.isEmpty && N.apps.isEmpty &&
    N.unints.isEmpty && N.rapps.isEmpty

/-- The names of the expressions `es'` with those of `es` that `pr` gives, where each of `es'`
is matched with the first of `es` after the previous match that gives names. -/
def alignBy (pr : Expr → Expr → Names) : List Expr → List Expr → Names
  | [], _ | _, [] => {}
  | a :: as, a' :: as' =>
    let p := pr a a'
    if p.isEmpty then alignBy pr as (a' :: as') else p.app (alignBy pr as as')

/-- The graph that the applications of the typed function variable `y` of the query call (the
reading with the hints for function values), a name that is no function of Logos. -/
def fnGraph (y : Id) : Id := "fn$" ++ y

/-- The names of `e` with those of `e'` at the same positions. They are only candidates, which
the check checks. A call of a function that `I` inlines, which isn't lowered to a call, is
inlined: its parameters are then its arguments. -/
def pairsI (I : Id → Option (List Id × Expr)) : Nat → Expr → Expr → Names
  | 0, _, _ => {}
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Names :=
      (es.zip es').foldl (fun acc (a, a') => acc.app (pairsI I n a a')) {}
    match e, e' with
    | .Variable x, .Variable y => { vars := [(x, y)] }
    | .Lambda ps b, .Variable y => { lams := [(y, ps, b)] }
    | .Let x a b, e' =>
      match findVar x 1000 b e', e' with
      | some a', _ => (pairsI I n b e').app (pairsI I n a a')
      | none, .And [.Equals a1 _, b'] => (pairsI I n a a1).app (pairsI I n b b')
      | none, _ => pairsI I n b e'
    | .FunctionInvocation f _ es, .FunctionInvocation g _ es' =>
      ({ funs := [(f, g)] } : Names).app (all es es')
    | .FunctionInvocation f [] es, e' => match I f with
      | some (ps, b) =>
        let N := pairsI I n b e'
        let rn (l : List (Id × Id)) : List (Id × Id) := l.filterMap fun (x, y) =>
          match (ps.zip es).lookup x with
          | some (.Variable z) => some (z, y)
          | some _ => none
          | none => some (x, y)
        { N with vars := rn N.vars, apps := rn N.apps, rapps := rn N.rapps }
      | none => {}
    | .UninterpretedCall f _ es, .FunctionInvocation g _ (.FunctionInvocation c _ [] :: es') =>
      ({ apps := [(f, g)], unints := [(f, c)] } : Names).app (all es es')
    | .UninterpretedCall f _ es,
        .Assume _ (.FunctionInvocation g _ (.FunctionInvocation c _ [] :: es')) =>
      ({ apps := [(f, g)], unints := [(f, c)] } : Names).app (all es es')
    | .Application (.Variable x) es, .FunctionInvocation g _ (.Variable y :: es') =>
      ({ vars := [(x, y)], apps := [(x, g)] } : Names).app (all es es')
    | .Application (.Application (.Variable x) es1) es2,
        .FunctionInvocation g0 _ (.FunctionInvocation g1 _ (.Variable y :: es1') :: es2') =>
      ({ vars := [(x, y)], apps := [(x, g1)], rapps := [(x, g0)] } : Names).app
        ((all es1 es1').app (all es2 es2'))
    | .Application (.Variable x) es, .Application (.Variable y) es' =>
      ({ vars := [(x, y)], apps := [(x, fnGraph y)] } : Names).app (all es es')
    | .Application (.ADTSelector a f) es, .FunctionInvocation g _ (.ADTSelector a' f' :: es') =>
      ({ fields := [(f, f')], apps := [(f, g)] } : Names).app ((pairsI I n a a').app (all es es'))
    | .ADT c _ es, .ADT c' _ es' => ({ ctors := [(c, c')] } : Names).app (all es es')
    | .ADT c _ es, .Assume _ (.ADT c' _ es') => ({ ctors := [(c, c')] } : Names).app (all es es')
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => pairsI I n a a'
    | .BVUnsignedToSigned a, e' => pairsI I n a e'
    | .BVSignedToUnsigned a, e' => pairsI I n a e'
    | .IsConstructor a c, .IsConstructor a' c' =>
      ({ ctors := [(c, c')] } : Names).app (pairsI I n a a')
    | .ADTSelector a f, .ADTSelector a' f' =>
      ({ fields := [(f, f')] } : Names).app (pairsI I n a a')
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    | .Forall _ b, .Forall _ b' => pairsI I n b b'
    | e, .Assume p (.BooleanLiteral true) => pairsI I n e p
    | .Forall _ b, e' => pairsI I n b e'
    | .Not (.Implies a b), .And [a', b'] => all [a, .Not b] [a', b']
    | .Not (.Implies a b), .And qs' => alignBy (pairsI I n) (conjs 1000 (.Not (.Implies a b))) qs'
    | .Not (.Forall [.Param _ (.RefinementType _ _ _)] b), .Not (.Implies _ b') => pairsI I n b b'
    | .Not (.Forall _ b), .Not b' => pairsI I n b b'
    | .Not (.Not a), e' => pairsI I n a e'
    | .Implies a b, .Implies (.BooleanLiteral true) (.Or [na, b']) => all [.Not a, b] [na, b']
    | .Implies a b, .Or [na, b'] => all [.Not a, b] [na, b']
    | .Not a, .Implies (.BooleanLiteral true) a' => pairsI I n (.Not a) a'
    | .Not (.And es), .Or es' => all (es.map .Not) es'
    | .Not (.GreaterThan a b), .LessEquals a' b' => all [a, b] [a', b']
    | .Not (.GreaterEquals a b), .LessThan a' b' => all [a, b] [a', b']
    | .Not (.LessThan a b), .GreaterEquals a' b' => all [a, b] [a', b']
    | .Not (.LessEquals a b), .GreaterThan a' b' => all [a, b] [a', b']
    | .ExtEquals a b, .Equals a' b' => all [a, b] [a', b']
    | .PropNot a, .Not a' => pairsI I n a a'
    | .PropNot a, e' => pairsI I n (.Not a) e'
    | .PropAnd es, .And es' => all es es'
    | .PropOr es, .Or es' => all es es'
    | .PropImplies a b, .Implies (.BooleanLiteral true) (.Or [na, b']) =>
      all [.PropNot a, b] [na, b']
    | .PropImplies a b, .Or [na, b'] => all [.PropNot a, b] [na, b']
    | .PropImplies a b, .Implies a' b' => all [a, b] [a', b']
    | e, .Implies (.BooleanLiteral true) e' => pairsI I n e e'
    | e, e' =>
      match kids e, kids e' with
      | some (i, es), some (j, es') => if i == j then all es es' else {}
      | _, _ => {}

/-- `pairsI` without inlining. -/
def pairs : Nat → Expr → Expr → Names := pairsI fun _ => none

/-- The functions of the input with those that they are lowered to: those that the constraints
call, and those that their bodies call, `n` calls deep. -/
def funPairs (R : InputRead) (P : List FunDef) : Nat → Names → Names
  | 0, N => N
  | n + 1, N =>
    let more := N.funs.map fun (f, g) =>
      match lookup_fun R.funs f, lookup_fun P g with
      | .Ok (.FunDef _ _ _ _ _ b), .Ok (.FunDef _ _ _ _ _ b') => pairs 1000 b b'
      | _, _ => {}
    let N' := more.foldl Names.app N
    let φ' := N'.funs.eraseDups
    if φ'.length == N.funs.eraseDups.length then N' else funPairs R P n N'

/-- The fields of the constructor `c` of the constructors `cs`. -/
def fieldsOf (cs : List Constructor) (c : Id) : List Id :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ _ fs) => fieldNames fs
  | _ => []

/-- A map-merge function of the equations: `g` is defined by `Inox.MergeFn.mergeBody` calling the
free function `h` and nullary code function `c`, merging maps from `keyTy` to `valTy` (in Logos
types). -/
structure MergeEntry where
  g : Id
  h : Id
  c : Id
  keyTy : Ty
  valTy : Ty

/-- The matching of the names of the input with those of the query of Logos. -/
structure Link where
  /-- the variables of the input, with those of the query -/
  ρ : List (Id × Id)
  /-- the functions of the input, with those of the program of Logos -/
  φ : List (Id × Id)
  /-- the constructors of the input, with those of the program of Logos -/
  κ : List (Id × Id)
  /-- the fields of the input, with those of the program of Logos -/
  σ : List (Id × Id)
  /-- the types of datatypes of the input, with the datatypes of Logos -/
  μ : List (Ty × Id)
  /-- the variables of function values of the input, with the functions of Logos that their
  applications call -/
  ψ : List (Id × Id)
  /-- the parameters of the quantifiers of the input, with the variables of the query that
  witness them -/
  ω : List (Id × Id)
  /-- the type parameters of the input, with the constructors of Logos that wrap their values -/
  τ : List (Id × Id)
  /-- the type parameters of the input, with the datatypes of Logos of their wrappers -/
  τs : List (Id × Id)
  /-- the uninterpreted functions that definitions call, with the functions of no parameters of
  Logos that give the codes of their interpretations -/
  υ : List (Id × Id) := []
  /-- the uninterpreted functions with type parameters, and the functions with type parameters
  whose bodies call them with type arguments, with the type arguments of the one instance of
  each that the lowering lowers -/
  θs : List (Id × List Ty) := []
  /-- the uninterpreted functions without type parameters whose results are refined, which the
  lowering assumes of their calls, with the parameters, the result and the refinement -/
  ur : List (Id × List Id × Id × Expr) := []
  /-- the functions of `φ` whose bodies are lowered without assuming refinements of results of
  calls -/
  rf : List Id := []
  /-- the variables of curried function values of the input, with the functions of Logos that
  the applications of the results of their applications call -/
  ψr : List (Id × Id) := []
  /-- the functions of the equations that merge maps (`Inox.MergeFn.mergeBody`), with the free
  functions whose results their bodies constrain and the free functions of no parameters of
  the codes that they pass them -/
  mg : List MergeEntry := []
  /-- the free functions that the constant maps of the input are lowered to calls of, which Logos
  reads where it doesn't read constant arrays, with the types of the keys and of the values of
  their maps, whose graph is the constant map of their argument (`Inox.Lowered.constG`) -/
  cs : List (Id × Ty × Ty) := []
  /-- the functions of the input whose bodies call an uninterpreted function of integers and
  Booleans on their parameters, with the free functions of the query that they are lowered to
  calls of, whose graph is the evaluation of that uninterpreted function (`gfGraph`) -/
  gf : List (Id × Id) := []
  /-- the functions of `ψ` whose applications the query reads as applications of typed function
  variables (the reading with the hints for function values), with the numbers of their
  arguments: the variables of `ψ` are lowered to closures that apply their values through them
  (`Inox.Lowered.mkClo`) -/
  fnT : List (Id × Nat) := []
  /-- the variables of the query that name the closures of lambdas without captures, with the
  parameters and the body of the lambda and the function of `fnT` that applications of its
  closures call: the graph answers the call of the variable with the closure that applies the
  code of the lambda through that function (`Inox.Lowered.mkClo`) -/
  lm : List (Id × List Param × Expr × Id) := []
  /-- the variables of the input that the lambdas of `lm` capture, each with the variable of the
  query of integers that witnesses it, in the order of the arguments that the call of the variable
  of the lambda takes: the graph answers the call with the closure in the environment of these
  values -/
  la : List (Id × List (Id × Id)) := []
  /-- the functions of `fnT` that apply the function values of parameters of function values
  and the closures of the lambdas of `lm`, one for each type without refinements, with the types
  of these function values: arguments of these types are lowered to the closures that apply their
  codes through these functions (`Inox.Lowered.mkClo`) -/
  gt : List (Id × Ty) := []
  /-- the free functions that the operations on floating-point numbers of the input are lowered
  to calls of, which Logos reads where it doesn't read floating-point numbers, with the operation
  that they stand for on the bits of their arguments, whose graph is that operation
  (`Inox.Lowered.FpFn.graph`) -/
  fps : List (Id × Inox.Lowered.FpFn) := []
  /-- the functions of Logos that the certificate states apply function values (its `application`
  solver-symbols), which no variable of `ψ` or `ψr` and no graph of `gt` owns, with the types of
  their function values: the codes of the function values of witnesses of parameters of these
  types are passed to them (`.code`) -/
  wa : List (Id × Ty) := []
  /-- the instances of datatypes of the input with refined type arguments whose quantifiers the
  query guards by calls of typing functions, with these functions and their datatypes of Logos
  (`Inox.Joined.typFnOk`) -/
  typFns : List (Ty × Id × Id) := []
  /-- the sorts of the input whose invariants refine the fields of their sort in the program of
  Logos, by the functions that `invLowFn` checks the invariants are lowered to -/
  iv : List Id := []
  /-- the variables of the query of integers that name the codes of the closures of lambdas, with
the parameters and the body of the lambda and the dispatcher of codes that the lowering compares
them with, a function of `ψ` that is no function of `fnT`: the graph answers the call of the
variable with the code of the closure in the environment of the values of the variables of `la`
-/
  lc : List (Id × List Param × Expr × Id) := []
  /-- The parameters of negated quantifiers whose witnesses are no variables of the query, with
  names for these witnesses: lambdas may capture them, and their closures then capture the
  witnesses. -/
  ωg : List (Id × Id) := []
  /-- the typing symbols of the query, functions of one parameter to the Booleans without
  definitions, with the kind and the type of the input whose typing they state: the graph answers
  them with the typing of the lowered values of the type, up to the SMT values of the datatypes of
  the query (`Inox.Joined.typingGS`) -/
  tys : List (Id × LK × Ty) := []
  /-- the variables of the query that the unfolded typing of a set of integers of the input
  names: the variable of the input, and those of the query for an element of it and for the rest
  of it, which the model gives the first element of the set and the others -/
  sd : List (Id × Id × Id) := []

/-- The types without refinements of the function values that the graphs of `gt` apply, with
these graphs. -/
def Link.fg (L : Link) : List (Ty × Id) := L.gt.map fun (h, T) => (erase T, h)

/-- The type parameter that a type is. -/
def tpOf : Ty → Option Id
  | .TypeParameter a => some a
  | _ => none

/-- Whether `e` calls an uninterpreted function with type arguments, `n` deep. -/
def hasUnintT : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .UninterpretedCall _ (_ :: _) _ => true
    | .UninterpretedCall _ [] es | .FunctionInvocation _ _ es => es.any (hasUnintT n)
    | .Let _ a b => hasUnintT n a || hasUnintT n b
    | e => match Inox.Lowered.kids e with
      | some (_, es) => es.any (hasUnintT n)
      | none => false

/-- The types of the type parameters `tps`, the integers or the Booleans, of the parameters of
`pos` that are type parameters, which are those of `Ts'` at the same positions. -/
def instOf (tps : List Id) (pos : List (Option Id)) (Ts' : List Ty) : Option (List Ty) :=
  tps.mapM fun a => ((pos.zip Ts').find? (·.1 == some a)).bind fun (_, T) =>
    if Inox.Lowered.atomTy T then some T else none

/-- Whether an expression of the query is a Boolean variable or its negation, which the solver
may assume of its own, or `true`. -/
def litShape : Expr → Bool
  | .Variable _ | .Not (.Variable _) | .BooleanLiteral true => true
  | _ => false

/-- The names of the input that `pairs` matches with those of the query, position by position,
and those that the bodies of the functions that they match call. -/
def Link.found (R : InputRead) (r : TermSteps) : Names :=
  let P := r.equations.map funOf
  let Qt := queryOf r.tuples (appIds r) r.query
  -- the expressions of the query that are those of the constraints, position by position
  let Qc := if Qt.length == R.final.length then Qt else Qt.filter (!litShape ·)
  -- under an assumption that is not `true`, the names of `typings`, which it may assume
  let under (q q' : Expr) : Names := match q' with
    | .Assume _ (.BooleanLiteral true) => {}
    | .Assume p b' =>
      (typings R).foldl (fun acc e => acc.app (pairs 1000 e p)) (pairs 1000 q b')
    | _ => {}
  -- the functions of the input, which a constraint may call where the query has their bodies
  let I : Id → Option (List Id × Expr) := fun f => match lookup_fun R.funs f with
    | .Ok (.FunDef f0 _ ps _ _ b) => if f0 = f then some (ps, b) else none
    | _ => none
  let N0 := ((R.final.zip Qc).map fun (q, q') => (pairsI I 1000 q q').app (under q q')).foldl
    Names.app {}
  funPairs R P (R.funs.length + 1) N0

/-- The types of datatypes of the components of a type of tuples of the input, with the
datatypes of Logos of the components of the type of tuples `T'`, position by position. -/
def tupPairs : Nat → Ty → Ty → List (Ty × Id)
  | 0, _, _ => []
  | _ + 1, .ADTType s tps, .ADTType s' [] => [(.ADTType s tps, s')]
  | n + 1, .TupleType Ts, .TupleType Ts' => (Ts.zip Ts').flatMap fun (T, T') => tupPairs n T T'
  | _, _, _ => []

/-- The parameters of the quantifiers of `e`, with their types, `n` deep. -/
def qParams : Nat → Expr → List (Id × Ty)
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall ps b => (ps.map fun | .Param x T => (x, T)) ++ qParams n b
    | .PropAssume p b | .Assume p b | .PropImplies p b | .Let _ p b => qParams n p ++ qParams n b
    | .PropNot a => qParams n a
    | .PropAnd es | .PropOr es => es.flatMap (qParams n)
    | e => match kids e with
      | some (_, es) => es.flatMap (qParams n)
      | none => []

/-- A type argument of a quantifier's datatype that a datatype of Logos may stand for: the
integers, the Booleans, or a refinement of one of these, maybe of a refinement in turn. -/
def qArgTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .RefinementType _ T _ => qArgTy T
  | _ => false

/-- The type `T` is of the sort `s`. -/
def sortIs (s : Id) : Ty → Bool
  | .ADTType s0 _ => s0 == s
  | _ => false

/-- The type of datatype `T` of the parameter `x` of a quantifier of the input, of type arguments
of `qArgTy`, with the datatype of Logos of the parameter `x` of a quantifier of the query among
`qs`, unless `seen` has an instance of its sort. -/
def qSortPair (seen : Id → Bool) (qs : List (Id × Ty)) (x : Id) : Ty → Option (Ty × Id)
  | .ADTType s tps@(_ :: _) =>
    if !tps.all qArgTy || seen s then none
    else match qs.lookup x with
      | some (.ADTType s' []) => some (.ADTType s tps, s')
      | _ => none
  | _ => none

/-- The constructors of the constructions of `e`, with their type arguments, `n` deep. -/
def ctorInsts : Nat → Expr → List (Id × List Ty)
  | 0, _ => []
  | n + 1, e => match e with
    | .ADT c tps es => (c, tps) :: es.flatMap (ctorInsts n)
    | .FunctionInvocation _ _ es => es.flatMap (ctorInsts n)
    | .Application f es => ctorInsts n f ++ es.flatMap (ctorInsts n)
    | .Let _ a b => ctorInsts n a ++ ctorInsts n b
    | .ADTSelector a _ | .IsConstructor a _ => ctorInsts n a
    | .PropAnd es | .PropOr es => es.flatMap (ctorInsts n)
    | .PropImplies a b | .PropEquals a b | .PropAssume a b => ctorInsts n a ++ ctorInsts n b
    | .PropNot a | .Forall _ a => ctorInsts n a
    | .PropIf c a b => ctorInsts n c ++ ctorInsts n a ++ ctorInsts n b
    | e => match kids e with
      | some (_, es) => es.flatMap (ctorInsts n)
      | none => []

/-- The link of the names `N` of the input with those of the query: the names themselves, and
what follows from them, the constructors of the sorts of the variables and of their fields, the
fields of the constructors, the datatypes of the types of the variables and the wrappers of the
type parameters. -/
def Link.ofNames (R : InputRead) (r : TermSteps) (N : Names) : Link :=
  let D := dataOf r
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let cs := D.flatMap ctorsOfData
  -- the constructor of a field
  let ctorOfField (cs : List Constructor) (f : Id) : Option (Id × Id) := cs.findSome? fun
    | .Constructor c s fs => if (fieldNames fs).contains f then some (c, s) else none
  -- the constructors of the sorts of the variables of the query, of their fields, and of the
  -- fields that are matched
  let κ0 := N.ctors ++ (N.fields.filterMap fun (f, f') =>
      match ctorOfField R.ctors f, ctorOfField cs f' with
      | some (c, _), some (c', _) => some (c, c')
      | _, _ => none) ++ N.vars.flatMap fun (x, y) =>
    match (R.vars.lookup x).bind sortOfTy, (Γt.lookup y).bind sortOfTy with
    | some s, some s' => sortPairs R.ctors D s s'
    | _, _ => []
  let κ1 := ctorClosure R.ctors D (R.ctors.length + 1) κ0.eraseDups
  -- the parameters of quantifiers, which are not variables of the input, are left out
  let ρ := N.vars.eraseDups.filter fun (x, _) => (R.vars.lookup x).isSome
  -- the types of the datatypes of the variables of the query, and of their fields, and the sorts
  -- without type parameters of the fields that are matched
  -- (and of the elements of sets and the keys and values of maps of datatypes)
  let dataOfEl (A A' : Ty) : List (Ty × Id) := match A, A' with
    | .ADTType s [], .ADTType s' [] => [(.ADTType s [], s')]
    | _, _ => []
  let μ0 := (Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => match R.vars.lookup x, T' with
      | some (.ADTType s tps), .ADTType s' [] => [(.ADTType s tps, s')]
      | some (.SetType A), .SetType A' => dataOfEl A A'
      | some (.MapType A B), .MapType A' B' => dataOfEl A A' ++ dataOfEl B B'
      | _, _ => []
    | none => []) ++ (Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => match R.vars.lookup x with
      | some (.TupleType Ts) => tupPairs 100 (.TupleType Ts) T'
      | _ => []
    | none => []) ++ N.fields.filterMap fun (f, f') =>
      match ctorOfField R.ctors f, ctorOfField cs f' with
      | some (_, s), some (_, s') => match lookup_sort R.sorts s with
        | .Ok (.Sort _ [] _ _) => some (.ADTType s [], s')
        | _ => none
      | _, _ => none
  -- and the types of datatypes of the parameters of the quantifiers of the constraints, of type
  -- arguments of `argTys`, such as refinements of the integers, with the datatypes of the
  -- parameters of the same names of the quantifiers of the query, of the sorts that nothing
  -- above gives an instance of (their refinements, which the
  -- constructions erase, decide where the quantifiers are lowered)
  let qs := (queryOf r.tuples (appIds r) r.query).flatMap (qParams 1000)
  let μ0 := μ0 ++ ((R.final.flatMap (qParams 1000)).filterMap fun (x, T) =>
    qSortPair (fun s => μ0.any fun p => sortIs s p.1) qs x T)
  -- and the instances of the sorts with type parameters of the constructions of the
  -- constraints, at integers and Booleans, of the sorts that nothing above gives an instance of
  let μ0 := μ0 ++ ((R.query ++ R.final).flatMap (ctorInsts 1000)).filterMap fun (c, tps) =>
    if tps.isEmpty || !tps.all intOrBool then none else
    match lookup_ctor R.ctors c, κ1.lookup c with
    | .Ok (.Constructor _ s _), some c' =>
      if μ0.any (fun (p : Ty × Id) => match p.1 with | .ADTType s0 _ => s0 == s | _ => false)
      then none else
      (cs.findSome? fun | .Constructor c0 s' _ => if c0 == c' then some s' else none).map
        fun s' => (.ADTType s tps, s')
    | _, _ => none
  let μ1 := tyClosure R.ctors R.sorts (fun c => κ1.lookup c) D (R.ctors.length + 1) μ0
  -- the constructors of the sorts of the types of `μ1`, and of their fields
  let κ := ctorClosure R.ctors D (R.ctors.length + 1) (κ1 ++ μ1.flatMap fun
    | (.ADTType s _, s') => sortPairs R.ctors D s s'
    | _ => []).eraseDups
  let μ := tyClosure R.ctors R.sorts (fun c => κ.lookup c) D (R.ctors.length + 1) μ0
  -- the fields of the constructors, position by position
  let σ := (N.fields ++
    κ.flatMap fun (c, c') => (fieldsOf R.ctors c).zip (fieldsOf cs c')).eraseDups
  -- the wrappers of the type parameters: of the variables of the query, and of the parameters
  -- and the results of the functions that applications of function values call
  let wrapOf (T T' : Ty) : Option (Id × Id × Id) := match T, T' with
    | .TypeParameter a, .ADTType s [] => (findData D s).bind fun d => match d.ctors with
      | [(c, [(_, .IntegerType)])] => some (a, c, s)
      | _ => none
    | _, _ => none
  -- (and of the elements of sets and the keys and values of maps)
  let wrapsOf (T T' : Ty) : List (Id × Id × Id) := match T, T' with
    | .SetType A, .SetType A' => (wrapOf A A').toList
    | .MapType A B, .MapType A' B' => (wrapOf A A').toList ++ (wrapOf B B').toList
    | T, T' => (wrapOf T T').toList
  let τv := Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => ((R.vars.lookup x).map (wrapsOf · T')).getD []
    | none => []
  -- the instances of the uninterpreted functions with type parameters, and of the functions
  -- with type parameters whose bodies call them with type arguments, of the types of the
  -- parameters of the functions of Logos that they are matched with
  let θu := N.unints.eraseDups.filterMap fun (f, _) =>
    match R.unintTys.find? (·.1 == f), N.apps.lookup f with
    | some (_, tps@(_ :: _), T), some g => match (freeSigs r).find? (·.name == g) with
      | some s =>
        (instOf tps ((paramTys T).map tpOf) ((s.params.map Prod.snd).drop 1)).map (f, ·)
      | none => none
    | _, _ => none
  let θf := N.funs.eraseDups.filterMap fun (f, g) =>
    match lookup_fun R.funs f, R.ptps.lookup f with
    | .Ok (.FunDef _ tps@(_ :: _) _ _ _ _b), some (pos, pk) =>
      match (sigsR r).find? (·.name == g) with
        | some s => (instOf tps (pos ++ [pk]) (s.params.map Prod.snd ++ [s.ret])).map (f, ·)
        | none => none
    | _, _ => none
  let τf := N.apps.eraseDups.flatMap fun (x, g) => match R.vars.lookup x with
    | some (.FunctionType Ts U) => match (freeSigs r).find? (·.name == g) with
      | some s => ((U :: Ts).zip (s.ret :: (s.params.map Prod.snd).drop 1)).filterMap
          fun (T, T') => wrapOf T T'
      | none => []
    | _ => []
  ⟨ρ, N.funs.eraseDups, κ, σ, μ, N.apps.eraseDups,
    N.vars.eraseDups, ((τv ++ τf).eraseDups).map (fun (a, c, _) => (a, c)),
    ((τv ++ τf).eraseDups).map (fun (a, _, s) => (a, s)), N.unints.eraseDups, θu ++ θf, [], [],
    N.rapps.eraseDups, [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

/-- The link of the input with the query that `pairs` finds. -/
def Link.of (R : InputRead) (r : TermSteps) : Link := Link.ofNames R r (Link.found R r)

/-- The names that Logos reads the symbols `ss` of the session with, after the declarations of
the certificate `checked`, as the equations are read: a constructor or a selector by its position in its datatype
(`ctorName`, `fieldName`), and a constant as what Logos reads it as, in an `assume` of its
equality with itself. A symbol that Logos doesn't read is left out. -/
def logosNames (checked : Checked) (ss : List String) : List (String × Id) :=
  -- as the equations are read (`equationText`): the declarations of the clauses, then those of
  -- the templates' script that declare other names
  let decls0 := declarations checked
  let names : Std.HashSet String :=
    Std.HashSet.ofList (decls0.flatMap fun c => (declaredNames c).getD [])
  let decls := decls0 ++ checked.templateScript.filter fun c => match declaredNames c with
    | some ns => !ns.isEmpty && ns.all (!names.contains ·)
    | none => false
  let ofData : List (String × Id) := decls.flatMap fun
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] =>
      (sorts.zip bodies).flatMap fun
        | (.expr (.atom d :: _), .expr cs) => cs.zipIdx.flatMap fun
          | (.expr (.atom c :: fs), i) =>
            (c, d ++ "#" ++ toString i) :: fs.zipIdx.filterMap fun
              | (.expr [.atom f, _], j) => some (f, d ++ "#" ++ toString i ++ "." ++ toString j)
              | _ => none
          | (.atom c, i) => [(c, d ++ "#" ++ toString i)]
          | _ => []
        | _ => []
    | _ => []
  let consts := ss.filter fun x => !ofData.any (·.1 == x)
  let probes := consts.zipIdx.map fun (x, i) =>
    Sexp.expr [.atom "assume", .atom s!"inox.witness.{i}", .expr [.atom "=", .atom x, .atom x]]
  match Eo.parseProof ("\n".intercalate ((decls ++ probes).map text) ++ "\n") with
  | .ok (terms, _) =>
    if terms.length != consts.length then ofData else
    ofData ++ (consts.zip terms).filterMap fun (x, t) => match back [] {} (__eo_to_smt t) with
      | .Equals (.Variable y) _ => some (x, y)
      | .Equals (.FunctionInvocation y _ []) _ => some (x, y)
      | _ => none
  | .error _ => ofData

/-- The names `N` with the names of the query that `ρ` gives for theirs, without those that it
gives none for. -/
def Names.rename (N : Names) (ρ : List (String × Id)) : Names :=
  let r (ps : List (Id × String)) : List (Id × Id) :=
    ps.filterMap fun (a, b) => (ρ.lookup b).map (a, ·)
  ⟨r N.vars, r N.funs, r N.ctors, r N.fields, r N.apps, r N.unints, r N.rapps, N.lams⟩

/-- The names of the lowering witness of a certificate (the section `lowering`, which Inox
prints), as the names of the input are read (`readInput`): the identifiers of its functions and
constructors, the fields of its selectors, and its variables, among which the uninterpreted
functions that no definition calls, with the names that Logos reads the symbols of the session
with (`logosNames`); none when the certificate has no witness. -/
def readLowering (certificate : Sexp) (checked : Checked) : Option Names :=
  let rows := sectionOf certificate "lowering"
  if rows.isEmpty then none else
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  let us := ((unintsOf definitions).filter fun (f, _, _) => !calledIn definitions f).map (·.1)
  let t := unintTable us symbols
  let pairsOf (name : String) : List (String × String) := rows.flatMap fun
    | .expr (.atom n :: ps) =>
      if n == name then ps.filterMap fun | .expr [.atom a, .atom b] => some (a, b) | _ => none
      else []
    | _ => []
  let names := pairsOf "names"
  let ofKind (k : String) := names.filter fun (a, _) => t.kind a == k
  -- an uninterpreted function that no definition calls is read as a variable
  let asVar (a : String) : Bool := us.contains a || t.kind a == "variable"
  let W : Names := {
    vars := ofKind "variable" ++ (pairsOf "interpretations").filter (asVar ·.1)
    -- the invariant of the sort `s` is read as the function `s$inv`
    funs := (ofKind "function").map (fun (a, b) => (t.id a, b)) ++
      (pairsOf "invariants").map fun (a, b) => (t.id a ++ "$inv", b)
    ctors := (ofKind "constructor").map fun (a, b) => (t.id a, b)
    fields := (ofKind "selector").map fun (a, b) => (t.field a, b)
    apps := (pairsOf "dispatchers").map fun (a, b) =>
      (if asVar a then a else if t.kind a == "selector" then t.field a else t.id a, b)
    unints := ((pairsOf "interpretations").filter (!asVar ·.1)).map fun (a, b) => (t.id a, b) }
  let session := (W.vars ++ W.funs ++ W.ctors ++ W.fields ++ W.apps ++ W.unints).map (·.2)
  some (W.rename (logosNames checked session.eraseDups))

/-- The type of a sort of the session's table of symbols: the integers, the Booleans, or the
function values of these. -/
partial def symbolTy : Sexp → Option Ty
  | .atom "Int" => some .IntegerType
  | .atom "Bool" => some .BooleanType
  | .expr (.atom "->" :: ts) => match ts.reverse with
    | res :: args => match args.reverse.mapM symbolTy, symbolTy res with
      | some As, some B => some (.FunctionType As B)
      | _, _ => none
    | [] => none
  | _ => none

/-- The functions that the certificate states apply function values (its `application`
solver-symbols), with the types of these function values, as Logos reads their names
(`logosNames`). A function whose type the table doesn't give as one of `symbolTy` is left out. -/
def readApps (certificate : Sexp) (checked : Checked) : List (Id × Ty) :=
  let apps := (sectionOf certificate "solver-symbols").filterMap fun
    | .expr [.atom f, .atom "application", _, ty] => match symbolTy ty with
      | some T@(.FunctionType _ _) => some (f, T)
      | _ => none
    | _ => none
  let names := logosNames checked (apps.map (·.1)).eraseDups
  apps.filterMap fun (f, T) => (names.lookup f).map (·, T)

/-- The witnesses that the certificate gives of the parameters of the quantifiers of the input,
with the variables of the query that witness them. A source abstracts a quantifier to the
literal of its instances, whose meaning its `where` gives: the quantifier, with the parameters
of the input. The source of a counterexample instance's template defines the literal, `(= l e)`,
with the parameters of its template after the first in place of those of the quantifier, in
order, and the `Instance` rule of kind `counterexample` binds them to variables of the query, which
Logos reads as `logosNames` gives. The link is a guess, which the checks refute if it is wrong
(`no_input_solution`), so that nothing here is trusted. -/
def readWitnesses (certificate : Sexp) (checked : Checked) : List (Id × Id) :=
  let templates := (sectionOf certificate "templates").filterMap fun
    | .expr (.atom i :: .expr (.atom "params" :: ps) :: s :: _) =>
      match i.toNat?, Lowering.Source.ofSexp s with
      | some i, some s => some (i, ps, s)
      | _, _ => none
    | _ => none
  let meanings : List (Sexp × Sexp) := templates.flatMap fun (_, _, s) => match s with
    | .function _ _ ms | .definition _ _ ms | .expression _ ms => ms
  -- the parameters of the quantifier that the literal `l` means
  let quantified (l : Sexp) : List String := match meanings.lookup l with
    | some (.expr [.atom "forall", .expr ps, _]) => ps.filterMap fun
      | .expr [.atom p, _] => some p
      | _ => none
    | _ => []
  -- the parameters of the quantifier of the template `i`, with those of the template
  let paramsOf (i : Nat) : List (String × String) :=
    match templates.find? (·.1 == i) with
    | some (_, _ :: ps, .expression (.expr [.atom "=", l, _]) _) =>
      let qs := quantified l
      if qs.length == ps.length then
        qs.zip (ps.filterMap fun | .atom p => some p | _ => none)
      else []
    | _ => []
  let witnesses := (sectionOf certificate "rules").flatMap fun
    | .expr (.atom "Instance" :: .expr [.atom "args", .expr (.atom "counterexample" :: _)] ::
        .expr (.atom "instance" :: .atom i :: .expr binding :: _) :: _) =>
      let binding := binding.filterMap fun | .expr [.atom a, .atom b] => some (a, b) | _ => none
      match i.toNat? with
      | some i => (paramsOf i).filterMap fun (q, p) => (binding.lookup p).map (q, ·)
      | none => []
    | _ => []
  let names := logosNames checked (witnesses.map (·.2)).eraseDups
  (witnesses.filterMap fun (q, x) => (names.lookup x).map (q, ·)).eraseDups

/-- The link of the input with the query of the lowering witness `W`: its names, and what the
witness doesn't name, which `pairs` matches: the parameters of the quantifiers of the input, with
variables of the query, the fields of function values of types with type parameters, with the
functions of Logos that the applications of the instances that the query selects them from
call, the codes of the results of the applications of curried variables, and the uninterpreted
functions that the session interprets with a variable of a function type rather than with a
function, as a polymorphic one is. -/
def Link.ofWitness (R : InputRead) (r : TermSteps) (W : Names)
    (F : Names := Link.found R r) : Link :=
  Link.ofNames R r { W with
    vars := W.vars ++ F.vars
    apps := W.apps ++ F.apps.filter fun (x, _) => W.apps.all (·.1 != x)
    rapps := W.rapps ++ F.rapps.filter fun (x, _) => W.rapps.all (·.1 != x)
    unints := W.unints ++ F.unints.filter fun (x, _) => W.unints.all (·.1 != x) }

/-- The type of the function value `x` that the input applies: that of the variable `x`, or that
of the uninterpreted function `x` without type parameters, without the refinements and the
dependency of its result. -/
def InputRead.fvTy (R : InputRead) (x : Id) : Option Ty :=
  match R.vars.lookup x with
  | some T => some T
  | none => match R.unintTys.find? (·.1 == x) with
    | some (_, [], T) => some (plainTy T)
    | _ => none

theorem fvTy_var {R : InputRead} {x : Id} {T : Ty} (h : R.vars.lookup x = some T) :
    R.fvTy x = some T := by simp [InputRead.fvTy, h]

theorem fvTy_unint {R : InputRead} {f f' : Id} {T : Ty} (hv : R.vars.lookup f = none)
    (h : R.unintTys.find? (·.1 == f) = some (f', [], T)) : R.fvTy f = some (plainTy T) := by
  simp [InputRead.fvTy, hv, h]

/-- The integers, the Booleans, and refinements of types of `refBase`. -/
def refBase : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .RefinementType _ T _ => refBase T
  | _ => false

mutual
/-- A type argument of a sort of the input that is matched with a sort of Logos: the integers,
the Booleans, refinements of them (also of refinements of them), and sorts of such type
arguments. -/
def argTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType _ Ts => argTys Ts
  | .RefinementType _ T _ => refBase T
  | _ => false
/-- `argTy` of each type. -/
def argTys : List Ty → Bool
  | [] => true
  | T :: Ts => argTy T && argTys Ts
end

/-- The sorts of the input, of their type arguments, that `μ` matches with datatypes of Logos. -/
def Link.sortPairs (L : Link) : List (Id × List Ty × Id) :=
  L.μ.filterMap fun
    | (.ADTType s Ts, s') => if argTys Ts then some (s, Ts, s') else none
    | _ => none

/-- The type arguments of the instance of the sort `s` of the input that `μ` matches with a
datatype of Logos, or none. -/
def Link.sortTargs (L : Link) (s : Id) : List Ty :=
  match L.sortPairs.find? (·.1 == s) with
  | some (_, Ts, _) => Ts
  | none => []

/-- The type arguments, without their refinements, of the values of the sort `s` of the input
that are lowered to the datatype of Logos that `μ` matches with it: none for a sort without type
parameters. -/
def Link.instTargs (L : Link) (R : InputRead) (s : Id) : List Ty :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ tps _ _) => if tps.isEmpty then [] else erase_all (L.sortTargs s)
  | _ => []

/-- The fields `fs` of a constructor of the sort `s` of the input, at the type arguments of the
instance of `s` that is matched, without their refinements. -/
def Link.instFields (L : Link) (R : InputRead) (s : Id) (fs : List Param) : List Param :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ tps _ _) => Inox.Simplified.substParams (tps.zip (erase_all (L.sortTargs s))) fs
  | _ => fs

/-- The type of function values `T` of a field of the sort `s`, at the type arguments of the
instance of `s` that is matched. -/
def Link.instArrow (L : Link) (R : InputRead) (s : Id) (T : Ty) : Ty :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort _ tps _ _) => arrowAt (tps.zip (erase_all (L.sortTargs s))) T
  | _ => T

/-- The type of the field `f` of the input of function values, at the type arguments of the
instance of its sort that is matched, where `f` is not a variable or an uninterpreted
function. -/
def Link.fieldFnTy (L : Link) (R : InputRead) (f : Id) : Option Ty :=
  if (R.fvTy f).isSome then none else
  R.ctors.findSome? fun
    | .Constructor _ s fs => ((L.instFields R s fs).find? (paramName · == f)).bind fun
      | .Param _ T => if isArrow T then some (fnFieldTy (L.instArrow R s T)) else none

/-- The type of the uninterpreted function `f` with type parameters at its instance, without
the refinements and the dependency of its result. -/
def Link.unintAtTy (L : Link) (R : InputRead) (f : Id) : Option Ty :=
  match L.θs.lookup f, R.unintTys.find? (·.1 == f) with
  | some θ, some (_, tps, T) => some (plainTy (tyAt (tps.zip θ) T))
  | _, _ => none

/-- The quantifiers of the constraint `q`, and the calls of functions, whose negations
`holdsCheck` may find where `q` holds. -/
def topEx : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .And qs => qs.flatMap (topEx n)
  | n + 1, .Not (.Implies a b) => topEx n a ++ topEx n (.Not b)
  | n + 1, .IfExpr _ a b => topEx n a ++ topEx n b
  | n + 1, .Or qs => qs.flatMap (topEx n)
  | n + 1, .PropAnd qs => qs.flatMap (topEx n)
  | _ + 1, .PropNot (.Forall ps b) => [.Forall ps b]
  | _ + 1, .Not (.FunctionInvocation f tps es) => [.FunctionInvocation f tps es]
  | _ + 1, .PropNot (.FunctionInvocation f tps es) => [.FunctionInvocation f tps es]
  | _ + 1, _ => []

/-- The quantifiers of the constraints of the input whose negations may hold. -/
def Link.exs (R : InputRead) : List Expr := R.final.flatMap (topEx 1000)

/-- The type, without its refinements, of the parameter `x` of a function type of a quantifier of
one parameter whose negation may hold: its witness is a function value that the input applies. -/
def InputRead.witFnTy (R : InputRead) (x : Id) : Option Ty :=
  (Link.exs R).findSome? fun e => match e with
    | .Forall [.Param x' T] _ => if x' == x && isFunTy (plainTy T) then some (plainTy T) else none
    | _ => none

/-- The type of the function values `x` that the input applies: of the variable or the
uninterpreted function `x` (`InputRead.fvTy`), of the field `x` (`Link.fieldFnTy`), or of the
uninterpreted function `x` at its instance (`Link.unintAtTy`). -/
def Link.xTy (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  match R.fvTy x with
  | some T => some T
  | none => match L.fieldFnTy R x with
    | some T => some T
    | none => match L.unintAtTy R x with
      | some T => some T
      | none => R.witFnTy x

theorem xTy_fv {L : Link} {R : InputRead} {x : Id} {T : Ty} (h : R.fvTy x = some T) :
    L.xTy R x = some T := by simp [Link.xTy, h]

/-- The type of the result of a type of function values. -/
def resTyOf : Ty → Option Ty
  | .FunctionType _ U => some U
  | _ => none

/-- The type of the function values whose applications call `g`: that of the first function
value that `ψ` matches with it, or the type of the results of the applications of the first that
`ψr` matches with it. -/
def Link.appTy (L : Link) (R : InputRead) (g : Id) : Option Ty :=
  match L.ψ.find? (·.2 == g) with
  | some (x, _) => L.xTy R x
  | none => match L.ψr.find? (·.2 == g) with
    | some (x, _) => (L.xTy R x).bind resTyOf
    | none => match L.gt.lookup g with
      | some T => some T
      | none => L.wa.lookup g

/-- The functions that apply the function values of a type read as codes, for each type
without refinements (`fnTyGraph`): the functions of `ψ` that are no graphs of typed function
variables (`fnT`), at the type of their function values. A function value passed as an argument
of a type of these is the code of a closure that they apply (`.code`). -/
def Link.cg (L : Link) (R : InputRead) : List (Ty × Id) :=
  L.ψ.filterMap fun (_, g) => if (L.fnT.lookup g).isSome then none else
    match L.appTy R g with
    | some (.FunctionType Ts U) => some (erase (.FunctionType Ts U), g)
    | _ => none

/-- The function that `cg` gives the function values of a type applies function values of a
type with the same erasure. -/
theorem fnTyGraph_cg {L : Link} {R : InputRead} {T : Ty} {h : Id}
    (hf : fnTyGraph (L.cg R) T = some h) :
    ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ erase (.FunctionType Ts U) = erase T ∧
      (L.fnT.lookup h).isNone = true := by
  unfold fnTyGraph at hf
  obtain ⟨⟨T0, h0⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hm := List.mem_of_find?_eq_some hp
  have he := Inox.Lowered.tyEq_eq _ _ _ (by simpa using List.find?_some hp)
  obtain ⟨⟨x, g⟩, -, hq⟩ := List.mem_filterMap.mp hm
  simp only at hq ⊢
  split at hq
  · cases hq
  · next hn =>
    split at hq
    · next Ts U hT =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      refine ⟨Ts, U, hT, he, ?_⟩
      cases hl : L.fnT.lookup g with
      | none => rfl
      | some n => rw [hl] at hn; cases hn rfl
    · cases hq

/-- The types of parameters and of the result of a type of function values that `wg` applies:
parameters of `argFnOk` and a result of `resTyOk` that is no function value. -/
def wgOk (R : InputRead) (Ts : List Ty) (U : Ty) : Bool :=
  Ts.all (argFnOk R.ctors R.sorts) && resTyOk R.ctors R.sorts U && !R.total &&
    match U with
    | .FunctionType _ _ => false
    | _ => true

/-- The functions of `wa` at the types without refinements of the function values that they
apply (`fnTyGraph`): a witness of a parameter of a quantifier of a type of these is the code of a
closure that they apply (`.code`). -/
def Link.wg (L : Link) (R : InputRead) : List (Ty × Id) :=
  L.wa.filterMap fun (g, _) => match L.appTy R g with
    | some (.FunctionType Ts U) =>
      if wgOk R Ts U then
        some (erase (.FunctionType Ts U), g)
      else none
    | _ => none

/-- The function that `wg` gives the function values of a type is a function of `wa` that
applies function values of a type with the same erasure, of parameters of `argFnOk` and of a
result of `resTyOk` that is no function value. -/
theorem fnTyGraph_wg {L : Link} {R : InputRead} {T : Ty} {h : Id}
    (hf : fnTyGraph (L.wg R) T = some h) :
    ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ erase (.FunctionType Ts U) = erase T ∧
      (∀ A ∈ Ts, argFnOk R.ctors R.sorts A = true) ∧ resTyOk R.ctors R.sorts U = true ∧
      (∀ As W, U ≠ .FunctionType As W) ∧ R.total = false ∧ ∃ T0, (h, T0) ∈ L.wa := by
  unfold fnTyGraph at hf
  obtain ⟨⟨T0, h0⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hm := List.mem_of_find?_eq_some hp
  have he := Inox.Lowered.tyEq_eq _ _ _ (by simpa using List.find?_some hp)
  obtain ⟨⟨g, T1⟩, hg, hq⟩ := List.mem_filterMap.mp hm
  simp only at hq ⊢
  split at hq
  · next Ts U hT =>
    by_cases hc : wgOk R Ts U = true
    · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      simp only [wgOk, Bool.and_eq_true, List.all_eq_true] at hc
      obtain ⟨⟨⟨hTs, hU⟩, hP⟩, hF⟩ := hc
      refine ⟨Ts, U, hT, he, hTs, hU, ?_, by simpa using hP, T1, hg⟩
      rintro As W rfl; simp at hF
    · simp [hc] at hq
  · cases hq

/-- The applications that call `g` are of function values of the type of `x`. -/
def Link.sameApp (L : Link) (R : InputRead) (g x : Id) : Bool :=
  match L.appTy R g, L.xTy R x with
  | some A, some B => tyEq 100 A B
  | _, _ => false

theorem sameApp_appTy {L : Link} {R : InputRead} {g x : Id} {T : Ty}
    (h : L.sameApp R g x = true) (hx : L.xTy R x = some T) : L.appTy R g = some T := by
  unfold Link.sameApp at h
  split at h
  · next A B hA hB =>
    rw [hx] at hB
    cases hB
    rw [hA, Inox.Lowered.tyEq_eq _ _ _ h]
  · cases h

/-- The function that the applications of the results of the applications that call `g`
call: that which `ψr` matches with the first function value that `ψ` matches with `g`. -/
def Link.resCode (L : Link) (g : Id) : Option Id :=
  (L.ψ.find? (·.2 == g)).bind fun (x, _) => L.ψr.lookup x

theorem appTy_cases {L : Link} {R : InputRead} {g : Id} {T : Ty} (h : L.appTy R g = some T) :
    (∃ x, L.ψ.find? (·.2 == g) = some (x, g) ∧ L.xTy R x = some T) ∨
      (L.ψ.find? (·.2 == g) = none ∧ ∃ x T0, L.ψr.find? (·.2 == g) = some (x, g) ∧
        L.xTy R x = some T0 ∧ resTyOf T0 = some T) ∨
      (L.ψ.find? (·.2 == g) = none ∧ L.ψr.find? (·.2 == g) = none ∧
        L.gt.lookup g = some T) ∨
      (L.ψ.find? (·.2 == g) = none ∧ L.ψr.find? (·.2 == g) = none ∧
        L.gt.lookup g = none ∧ L.wa.lookup g = some T) := by
  unfold Link.appTy at h
  split at h
  · next x g' hf =>
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    subst he
    exact .inl ⟨x, hf, h⟩
  · next hf =>
    split at h
    · next x g' hf' =>
      obtain ⟨T0, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      have he := List.find?_some hf'
      simp only [beq_iff_eq] at he
      subst he
      exact .inr (.inl ⟨hf, x, T0, hf', h1, h2⟩)
    · next hf' =>
      split at h
      · next T' hg => cases h; exact .inr (.inr (.inl ⟨hf, hf', hg⟩))
      · next hg => exact .inr (.inr (.inr ⟨hf, hf', hg, h⟩))

theorem appTy_none {L : Link} {R : InputRead} {g : Id} (h1 : ∀ p ∈ L.ψ, p.2 ≠ g)
    (h2 : (∀ p ∈ L.ψr, p.2 ≠ g) ∧ ∀ p ∈ L.gt, p.1 ≠ g) (h3 : ∀ p ∈ L.wa, p.1 ≠ g) :
    L.appTy R g = none := by
  unfold Link.appTy
  rw [List.find?_eq_none.mpr fun q hq he => h1 q hq (by simpa using he),
    List.find?_eq_none.mpr fun q hq he => h2.1 q hq (by simpa using he)]
  simp only
  cases hl : L.gt.lookup g with
  | none =>
    cases hw : L.wa.lookup g with
    | none => rfl
    | some T => exact absurd rfl (h3 _ (Inox.Lowered.mem_of_lookup hw))
  | some T => exact absurd rfl (h2.2 _ (Inox.Lowered.mem_of_lookup hl))

/-- The kind of a field of the input, at the type arguments of the instance of its sort that is
matched: the code kind of the function that `ψ` matches with it, for a field of function values
that is not a variable or an uninterpreted function, or that of its type. -/
def Link.fieldKind (L : Link) (R : InputRead) : Param → LK
  | .Param f T =>
    if isArrow T && (R.fvTy f).isNone then
      match L.ψ.lookup f with
      | some g => .code g
      | none => fieldKindOfTy T
    else fieldKindOfTy T

theorem fieldKind_nfn (L : Link) (R : InputRead) {f : Id} {T : Ty}
    (h : isArrow T = false) : L.fieldKind R (.Param f T) = fieldKindOf (.Param f T) := by
  simp [Link.fieldKind, h, fieldKindOf]

/-- The fields have no function types. -/
def noFnParams (ps : List Param) : Prop := ∀ f T, Param.Param f T ∈ ps → isArrow T = false

theorem fieldKinds_nfn (L : Link) (R : InputRead) : ∀ {ps : List Param}, noFnParams ps →
    ps.map (L.fieldKind R) = ps.map fieldKindOf
  | [], _ => rfl
  | .Param f T :: ps, h => by
    simp only [List.map_cons]
    rw [fieldKind_nfn L R (h f T (by simp)),
      fieldKinds_nfn L R (ps := ps) fun g U hm => h g U (by simp [hm])]

/-- A type of sets or maps at the instance `θ` of the type parameters, through the sets and maps
of its elements. -/
def smAt (θ : List (Id × Ty)) : Ty → Ty
  | .SetType A => .SetType (smAt θ A)
  | .MapType A B => .MapType (smAt θ A) (smAt θ B)
  | T => Inox.Simplified.substTy θ T

/-- The kinds `ks` of the parameters and `k` of the result of the function `f`, at its instance,
if it has one: those of the types of the instance where they are type parameters. -/
def Link.instKinds0 (L : Link) (R : InputRead) (f : Id) (ks : List LK) (k : LK) :
    List LK × LK :=
  match L.θs.lookup f, R.ptps.lookup f, lookup_fun R.funs f with
  | some θ, some (pos, pk), .Ok (.FunDef _ tps _ _ _ _) =>
    let atK (k : LK) : Option Id → LK := fun
      | some a => (((tps.zip θ).lookup a).map kindOfTy).getD k
      | none => k
    ((ks.zip pos).map (fun (k, o) => atK k o), atK k pk)
  | _, _, _ => (ks, k)

/-- `instKinds0`, where the parameters of function values whose type, at the instance, is one
that `fg` gives a graph `h` of are closures that apply them through `h` (`.fn`), as `paramKind`
gives them, or else one that `cg` gives a function to apply its values are of the code kind of
that function. -/
def Link.instKinds (L : Link) (R : InputRead) (f : Id) (ks : List LK) (k : LK) :
    List LK × LK :=
  let (ks, k) := L.instKinds0 R f ks k
  -- a parameter or a result of sets or maps, at the instance, where the reading reads the kinds
  -- of sets and maps: those of their elements at the instance, as the reading reads them
  let (ks, k) := match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ pts ret _) =>
      let θ := tps.zip ((L.θs.lookup f).getD [])
      let ds : Id → Bool := fun s => R.sorts.any fun | .Sort s' _ _ _ => s' == s
      let atSM : LK → Ty → LK := fun
        | .any, T =>
          if R.reading.1 && !θ.isEmpty then
            match smKind [] ds (smAt θ T) with
            | some (.set e) => if R.reading.2.1 then .mset e else .set e
            | some k => k
            | none => .any
          else .any
        | k, _ => k
      (if pts.length == ks.length then (ks.zip pts).map fun (k, T) => atSM k T else ks,
        atSM k ret)
    | _ => (ks, k)
  match lookup_fun R.funs f with
  | .Ok (.FunDef _ tps _ pts _ _) =>
    if ks.length != pts.length then (ks, k) else
    let σ := fun a => (tps.zip ((L.θs.lookup f).getD [])).lookup a
    ((ks.zip pts).map (fun (k, T) => match k, T with
      | .any, .FunctionType As B =>
        let T := esubst σ (.FunctionType As B)
        match fnTyGraph L.fg T with
        | some h => .fn h As.length
        | none => match fnTyGraph (L.cg R) T with
          | some h => .code h
          | none => k
      | _, _ => k), k)
  | _ => (ks, k)

/-- The fields of the constructors of the datatypes of `l` that are matched are of the kinds
whose equality the lowering keeps, where the equality of the datatypes of `E` is kept. -/
def Link.eqFields (L : Link) (R : InputRead) (E : Id → Bool) (l : Id → Bool) : Bool :=
  L.κ.all fun (c, _) => match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s fs) =>
      !l s || ((L.instFields R s fs).map (L.fieldKind R)).all (eqKind E)
    | _ => true

/-- The datatypes of the input whose values the lowering keeps the equality of: the largest
set of datatypes whose fields are integers, primitive values, Booleans or values of these
datatypes, found by removing the others as many times as there are sorts, and none unless
the result is such a set and no sort has an equality of its own. -/
def Link.eqList (L : Link) (R : InputRead) : List Id :=
  let step := fun (l : List Id) => l.filter fun s => L.eqFields R (l.contains ·) (· == s)
  let l := Nat.iterate step R.sorts.length (R.sorts.map fun | .Sort s _ _ _ => s)
  if R.sorts.all (fun | .Sort _ _ _ eq => eq.isNone) && L.eqFields R (l.contains ·) (l.contains ·)
  then l else []

mutual
/-- The type of a field of a sort of the input that is matched with a sort of Logos, of which the
type parameters are not yet the type arguments: the integers, the Booleans, a type parameter,
refinements of the integers or the Booleans, and sorts of such type arguments. -/
def instTy : Ty → Bool
  | .IntegerType | .BooleanType | .TypeParameter _ => true
  | .ADTType _ Ts => instTys Ts
  | .RefinementType _ T _ => intOrBool T
  | _ => false
/-- `instTy` of each type. -/
def instTys : List Ty → Bool
  | [] => true
  | T :: Ts => instTy T && instTys Ts
end

/-- The sorts of the input whose values, at the type arguments of the instance that is matched,
are integers and values of such sorts. -/
def Link.plainSorts (L : Link) (R : InputRead) : List Id :=
  plainOf R.ctors R.sorts (L.instTargs R) (R.sorts.length + 1)
    (R.sorts.map fun | .Sort s _ _ _ => s)

/-- The plain sorts of the input whose constructors `κ` all matches, and whose fields are of
such sorts. -/
def Link.dataSorts (L : Link) (R : InputRead) : List Id :=
  let ok := fun s => R.ctors.all fun
    | .Constructor c s0 _ => s0 != s || (L.κ.lookup c).isSome
  plainOf R.ctors R.sorts (L.instTargs R) (R.sorts.length + 1) ((L.plainSorts R).filter ok)

/-- The sort `s` of the input is one of the sorts `dataSorts`, which `plainSort` holds of, and
whose constructors `κ` all matches. -/
def Link.dataKind (L : Link) (R : InputRead) (s : Id) : Bool :=
  let S := L.dataSorts R
  S.contains s && S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
  R.ctors.all fun | .Constructor c s0 _ => !S.contains s0 || (L.κ.lookup c).isSome

/-- The fields of the constructors of the sorts of `dataSorts` are of `instTy`. -/
def Link.instCtorsOk (L : Link) (R : InputRead) : Bool :=
  R.ctors.all fun c => match c with
    | .Constructor _ s0 fs => !(L.dataSorts R).contains s0 || fs.all fun p => match p with
      | .Param _ T => instTy T

/-- The type of a key or value of a constant map in Logos: without refinements, with unsigned
bit-vectors, and with type parameters and datatypes replaced as in `lowTy`. -/
def lowConstTy (τs : List (Id × Id)) (M : List (Ty × Id)) (T : Ty) : Ty :=
  match erase T with
  | .BVType _ w => .BVType false w
  | U => lowTy τs M U

/-- Whether a Logos type `T` of a map-merge function matches the element kind `e`: primitive types
match their primitive kinds, and a wrapper datatype `s` matches `.wrap c` when `τ`/`τs` pair some
type parameter with constructor `c` and datatype `s`. -/
def mergeEkMatch (τ τs : List (Id × Id)) : Ty → EK → Bool
  | .IntegerType, .prim .int => true
  | .BooleanType, .prim .bool => true
  | .RealType, .prim .real => true
  | .BVType s w, .prim (.bv s' w') => s == s' && w == w'
  | .ADTType s [], .wrap c => τ.any fun (a, c') => c' == c && τs.lookup a == some s
  | _, _ => false

/-- The datatypes whose values are elements of the sets and the maps of the variables of the input
that are read at their kinds: those of `dataKind` without type parameters whose equality the
lowering keeps (`eqList`), and that `μ` matches with a datatype of Logos. -/
def Link.elemData (L : Link) (R : InputRead) (s : Id) : Bool :=
  L.dataKind R s && (L.instTargs R s).isEmpty && (L.eqList R).contains s &&
    fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s) [])

/-- The typing symbol of the query, of primitive values, whose type is that of the
interpretation of the uninterpreted function `f` without type parameters and without its
refinements: the lowering of the calls of `f` assumes it of the code of the interpretation
(`LSig.utyp`), as Inox does where the result of `f` is refined. -/
def Link.utypOf (L : Link) (R : InputRead) (f : Id) : Option Id :=
  match R.unintTys.find? (·.1 == f) with
  | some (_, [], T) =>
    if isFnTy T && (!R.total || totalFnTy T) then
      L.tys.findSome? fun (t, _, _) => match L.tys.find? (·.1 == t) with
        | some (_, .prim, U) => if tyEq 100 U (erase T) then some t else none
        | _ => none
    else none
  | _ => none

/-- The typing symbol of the query, of the integers or the Booleans, whose type is the one that
the result of the uninterpreted function `f`, without type parameters, refines: the lowering of
the refinements of the calls of `f` assumes it of their results (`LSig.rtyp`), as Inox does. -/
def Link.rtypOf (L : Link) (R : InputRead) (f : Id) : Option Id :=
  match R.unintTys.find? (·.1 == f) with
  | some (_, [], .PiType _ U) =>
    if intOrBool (baseTy U) then
      L.tys.findSome? fun (t, _, _) => match L.tys.find? (·.1 == t) with
        | some (_, k, U') => if k.primLike && tyEq 100 U' (baseTy U) then some t else none
        | _ => none
    else none
  | _ => none

/-- The kind of the values of a type of integers or Booleans. -/
def primK : Ty → LK
  | .BooleanType => .bool
  | _ => .int

/-- The parameter types and the result type of a type of function values. -/
def unintSigTys : Ty → Option (List Ty × Ty)
  | .FunctionType Ts U => some (Ts, U)
  | .PiType ps U => some (param_types ps, U)
  | _ => none

/-- The arguments `es` are the variables `xs`. -/
def argsAreVars : List Id → List Expr → Bool
  | [], [] => true
  | x :: xs, .Variable y :: es => x == y && argsAreVars xs es
  | _, _ => false

theorem argsAreVars_eq : ∀ {xs : List Id} {es : List Expr}, argsAreVars xs es = true →
    es = xs.map .Variable
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [argsAreVars] at h
  | _ :: _, [], h => by simp [argsAreVars] at h
  | x :: xs, e :: es, h => by
    cases e <;> simp only [argsAreVars, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, h.1, argsAreVars_eq h.2]

/-- The function `f` of the input, without type parameters, whose body calls the uninterpreted
function `u`, without type parameters, of the parameter types `Ts` of integers and Booleans and of
a result type `U` of integers or Booleans (up to its refinements), on its distinct parameters. -/
def gfInfo (R : InputRead) (f : Id) : Option (Id × List Ty × Ty) :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef f0 [] ps _ _ (.UninterpretedCall u [] es)) =>
    if f0 == f && argsAreVars ps es && decide ps.Nodup then
      match R.unintTys.find? (·.1 == u) with
      | some (_, [], T) => match unintSigTys T with
        | some (Ts, U) =>
          if Ts.length == ps.length && Ts.all (· matches .IntegerType | .BooleanType) &&
            intOrBool (baseTy U) then some (u, Ts, U) else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- The signature of the names of the input that are matched. -/
def Link.sig (L : Link) (R : InputRead) : LSig where
  eqSorts s := (L.eqList R).contains s
  funs f := match L.φ.lookup f, R.sigs.lookup f with
    | some g, some (ks, k) => some (g, L.instKinds R f ks k)
    | _, _ => none
  finst f := L.θs.lookup f
  merges g kk := L.mg.any fun m => m.g == g && Inox.Lowered.mergeKeyMatch m.keyTy kk
  consts g := L.cs.any (·.1 == g)
  fps g := (L.fps.find? (·.1 == g)).map (·.2)
  mergeOf kk w :=
    ((L.mg.find? fun m => mergeEkMatch L.τ L.τs m.keyTy kk && mergeEkMatch L.τ L.τs m.valTy w) <|>
     (L.mg.find? fun m => Inox.Lowered.mergeKeyMatch m.keyTy kk &&
       Inox.Lowered.mergeKeyMatch m.valTy w) <|>
     (L.mg.find? fun m => Inox.Lowered.mergeKeyMatch m.keyTy kk)).map (·.g)
  constOf K V := (L.cs.find? fun p =>
    Inox.Lowered.tyEq 100 p.2.1 (lowConstTy L.τs L.μ K) &&
    Inox.Lowered.tyEq 100 p.2.2 (lowConstTy L.τs L.μ V)).map (·.1)
  fpOf o := (L.fps.find? fun p => Inox.Lowered.fpFnEqB p.2 o).map (·.1)
  ctors c := L.κ.lookup c
  fields f := L.σ.lookup f
  kinds c := match L.κ.lookup c, lookup_ctor R.ctors c with
    | some _, .Ok (.Constructor _ s fs) =>
      some (s, L.instTargs R s, (L.instFields R s fs).map (L.fieldKind R))
    | _, _ => none
  wraps a := match L.τ.lookup a, L.τs.lookup a with
    | some c, some s => some (c, s)
    | _, _ => none
  fieldKinds f := R.ctors.findSome? fun
    | .Constructor _ s fs =>
      ((L.instFields R s fs).find? (paramName · == f)).map fun p => (s, L.fieldKind R p)
  dsorts s := L.dataKind R s && L.instCtorsOk R
  dtargs s := L.instTargs R s
  invs c := match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s fs) => match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ (some inv) _) => match lookup_fun R.funs inv with
        | .Ok (.FunDef g _ [p] _ _ B) => if g = inv then some (p, fs, B) else none
        | _ => none
      | _ => none
    | _ => none
  apps g := (L.appTy R g).bind fun T => (funKinds L.τ (L.elemData R) L.fg (L.cg R) T).map fun (ks, k) =>
    (ks, ((L.resCode g).map LK.code).getD k)
  unints f := match L.υ.lookup f, L.ψ.lookup f, L.θs.lookup f with
    | some c, some g, none => some (c, g)
    | _, _, _ => none
  unintsT f := match L.υ.lookup f, L.ψ.lookup f, L.θs.lookup f with
    | some c, some g, some θ => some (θ, c, g)
    | _, _, _ => none
  utyp f := L.utypOf R f
  rtyp f := L.rtypOf R f
  gfuns f := match L.gf.lookup f, gfInfo R f with
    | some g, some (_, Ts, U) => some (g, Ts.map primK, primK (baseTy U))
    | _, _ => none
  tysI t := match L.tys.find? (·.1 == t) with
    | some (_, .int, T) => some T
    | _ => none
  inl f := match lookup_fun R.funs f with
    | .Ok (.FunDef f0 _ ps _ _ b) => if f0 = f then some (ps, b) else none
    | _ => none
  inlT f := match lookup_fun R.funs f with
    | .Ok (.FunDef f0 tps _ _ _ _) => if f0 = f then some tps else none
    | _ => none
  urefs := L.ur
  rfuns f := match L.rf.contains f, L.φ.lookup f, R.sigs.lookup f with
    | true, some g, some (ks, k) => some (g, L.instKinds R f ks k)
    | _, _, _ => none
  held := heldSet R.funs
  typFns := L.typFns
  lams c := (L.lm.lookup c).map fun (ps, b, h) => (ps, b, h, ps.length, [])
  lamArgs c := (L.la.lookup c).getD []
  lcode c := (L.lc.lookup c).map fun (_, _, h) => h
  lamsC c := L.lc.lookup c
  lamFn _ x := L.ψ.lookup x

theorem elemData_spec {L : Link} {R : InputRead} {s : Id} (h : L.elemData R s = true) :
    (L.dataKind R s = true ∧ L.instTargs R s = []) ∧ (L.sig R).eqSorts s = true ∧
      fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s) []) = true := by
  simp only [Link.elemData, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The variables of the query that name the closures of the lambdas of `lm` and the codes of
those of `lc`, each with the variables of the query whose values the closures capture
(`Link.la`). -/
def Link.lmArgs (L : Link) : List (Id × List Id) :=
  ((L.lm ++ L.lc).filter fun q => ((L.la.lookup q.1).getD []).all fun p => !L.ωg.any (·.2 == p.2)).map
    fun q => (q.1, ((L.la.lookup q.1).getD []).map Prod.snd)

/-- The uninterpreted functions of the input without type parameters whose results are refined,
of parameters of integers and Booleans, that have codes: their parameters, the result and the
refinement. -/
def Link.refsOf (L : Link) (R : InputRead) : List (Id × List Id × Id × Expr) :=
  L.υ.filterMap fun (f, _) => match R.unintTys.find? (·.1 == f) with
    | some (_, [], .PiType ps (.RefinementType r _ pred)) =>
      if (L.θs.lookup f).isNone &&
          (param_types ps).all (fun T => T matches .IntegerType | .BooleanType) &&
          boolExpr R.funs pred && heldE (heldSet R.funs) pred then
        some (f, param_ids ps, r, pred)
      else none
    | _ => none

theorem refsOf_spec {L : Link} {R : InputRead} {f : Id} {xs : List Id} {y : Id} {pred : Expr}
    (h : (L.refsOf R).lookup f = some (xs, y, pred)) :
    ∃ f' ps B, R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps (.RefinementType y B pred)) ∧
      xs = param_ids ps ∧
      (param_types ps).all (fun T => T matches .IntegerType | .BooleanType) = true ∧
      boolExpr R.funs pred = true ∧ heldE (heldSet R.funs) pred = true := by
  have hm := Inox.Lowered.mem_of_lookup h
  simp only [Link.refsOf, List.mem_filterMap] at hm
  obtain ⟨⟨f0, c0⟩, -, he⟩ := hm
  split at he
  · next f1 ps y0 B pred0 hfd =>
    split at he
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp only [Bool.and_eq_true] at hc
      exact ⟨f1, ps, B, hfd, rfl, hc.1.1.2, hc.1.2, hc.2⟩
    · cases he
  · cases he

/-- The kind of a variable of the input of the type `T`: that of the values of `T`, and for a
bit-vector its signedness and its width. -/
def varKindOfTy : Ty → LK
  | .BVType s w => .bv s w
  | .CharType => .char
  | .UnitType => .unit
  | .FPType e s => .fp e s
  | .RoundingModeType => .rm
  | .RealType => .real
  | T => kindOfTy T

/-- The types of the characters and of the unit type, whose values are lowered to others. -/
def isConvTy : Ty → Bool
  | .CharType | .UnitType | .FPType _ _ | .RoundingModeType => true
  | _ => false

theorem varKindOfTy_plain {T : Ty} (h : isConvTy T = false) : (varKindOfTy T).plain = true := by
  cases T <;> first | rfl | exact kindOfTy_plain _ | simp [isConvTy] at h

/-- A variable of the input of the type `T` of characters or of the unit type is lowered to a
variable of Logos of the type `T'`: bit-vectors of 16 bits for the characters, and the empty
tuple for the unit type. -/
def convEq (D : List Data) (M : List (Ty × Id)) : Ty → Ty → Bool
  | .CharType, .BVType s w => !s && w == 16
  | .FPType e s, .BVType b w => !b && w == e + s && decide (0 < w)
  | .RoundingModeType, .BVType b w => !b && w == 3
  | .UnitType, T => tupTyOk D M (.TupleType []) T
  | _, _ => false

theorem convEq_conv {D : List Data} {M : List (Ty × Id)} {T T' : Ty}
    (h : convEq D M T T' = true) : isConvTy T = true := by
  cases T <;> simp_all [convEq, isConvTy]

/-- What a variable of the input of the type `T` is lowered to, where it is matched with the
variable `y` of the query, with its kind: the signed view of `y` for a signed bit-vector. -/
def ctxOf (y : Id) (T : Ty) : Expr × LK :=
  if isSignedTy T then (.BVUnsignedToSigned (.Variable y), varKindOfTy T)
  else (.Variable y, varKindOfTy T)

/-- The variable of the query in what a variable of the input is lowered to. -/
def ctxVar : Expr → Option Id
  | .Variable y => some y
  | .BVUnsignedToSigned (.Variable y) => some y
  | _ => none

theorem ctxVar_ctxOf (y : Id) (T : Ty) : ctxVar (ctxOf y T).1 = some y := by
  unfold ctxOf; split <;> rfl

/-- The sort `s` of the input is not one of `dataSorts` but has fields of function values: its
constructors are those that `κ` matches, and their fields, at the type arguments of the instance
that is matched, are of the types of `plainField` of the sorts of `dataSorts`, as `dataKind`
checks them, or of function values of the code kinds of functions of Logos. -/
def Link.fnSort (L : Link) (R : InputRead) (s : Id) : Bool :=
  let S := L.dataSorts R
  S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
  R.ctors.all (fun | .Constructor c s0 _ => !S.contains s0 || (L.κ.lookup c).isSome) &&
  (match lookup_sort R.sorts s with
    | .Ok (.Sort s' tps _ _) => s' == s && tps.length == (L.instTargs R s).length &&
      tysEqB (erase_all (L.instTargs R s)) (L.instTargs R s)
    | _ => false) &&
  R.ctors.all fun
    | .Constructor c s0 fs => s0 != s || (L.κ.lookup c).isSome &&
      (L.instFields R s fs).all fun
        | .Param f T => plainField S (L.instTargs R) T ||
          isArrow T && (L.fieldKind R (.Param f T) matches .code _) &&
            match L.fieldFnTy R f with
            | some U => tyEq 100 U (fnFieldTy (L.instArrow R s T))
            | none => false

/-- The sorts of `dataKind`, at the type arguments of the instance that is matched. -/
def Link.dataArg (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Bool :=
  L.dataKind R s && tysEqB (erase_all Us) (L.instTargs R s)

mutual
/-- The kind of a component of a variable of a type of tuples: the integers, the Booleans and
the reals, the values of a sort that `dk` holds of at its type arguments, and tuples of these. -/
def compKind (dk : Id → List Ty → Bool) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType | .RealType => some .prim
  | .ADTType s Us => if dk s Us then some (.data s) else none
  | .TupleType Ts => (compKinds dk Ts).map .tuple
  | _ => none
/-- `compKind` of each component. -/
def compKinds (dk : Id → List Ty → Bool) : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match compKind dk T, compKinds dk Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

/-- What a variable of the input of the type `T` is lowered to, where it is matched with the
variable `y` of the query: of the kind of the values of its sort for a sort of `dataKind` or of
`fnSort`, and of the kinds of its components for a type of tuples of `compKind`. -/
def Link.ctxD (L : Link) (R : InputRead) (y : Id) (T : Ty) : Expr × LK :=
  match T with
  | .ADTType s Us =>
    if (L.dataKind R s || L.fnSort R s) && tysEqB (erase_all Us) (L.instTargs R s) then
      (.Variable y, .data s)
    else ctxOf y T
  | .TupleType Ts => match compKinds (L.dataArg R) Ts with
    | some ks => (.Variable y, .tuple ks)
    | none => ctxOf y T
  | _ => ctxOf y T

theorem ctxVar_ctxD (L : Link) (R : InputRead) (y : Id) (T : Ty) :
    ctxVar (L.ctxD R y T).1 = some y := by
  unfold Link.ctxD; split
  · split
    · rfl
    · exact ctxVar_ctxOf _ _
  · split
    · rfl
    · exact ctxVar_ctxOf _ _
  · exact ctxVar_ctxOf _ _

theorem ctxD_cases (L : Link) (R : InputRead) (y : Id) (T : Ty) :
    L.ctxD R y T = ctxOf y T ∨
      (∃ s Us, T = .ADTType s Us ∧ (L.dataKind R s || L.fnSort R s) = true ∧
        tysEqB (erase_all Us) (L.instTargs R s) = true ∧
        L.ctxD R y T = (.Variable y, .data s)) ∨
      ∃ Ts ks, T = .TupleType Ts ∧ compKinds (L.dataArg R) Ts = some ks ∧
        L.ctxD R y T = (.Variable y, .tuple ks) := by
  unfold Link.ctxD; split
  · split
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨_, _, rfl, h.1, h.2, rfl⟩)
    · exact .inl rfl
  · split
    · next ks h => exact .inr (.inr ⟨_, _, rfl, h, rfl⟩)
    · exact .inl rfl
  · exact .inl rfl


/-- The variables of the input that are matched, with their kinds. -/
def Link.ctx (L : Link) (R : InputRead) : Id → Option (Expr × LK) := fun x =>
  match L.ρ.lookup x, R.vars.lookup x with
  | some y, some T =>
    if isFunTy T then (L.ψ.lookup x).map fun g => (.Variable y, match L.fnT.lookup g with
      | some n => .fn g n
      | none => .code g) else
      match smKind L.τ (L.elemData R) T with
      | some k => some (.Variable y, k)
      | none => match wrapTy L.τ T with
        | some c => some (.Variable y, .wrap c)
        | none => some (L.ctxD R y T)
  | _, _ => none

/-- The value of the query of a variable `x` of a function type of the input, of the code `j`: the
closure that applies the value of the code through the function of `ψ` where `fnT` has it
(`Inox.Lowered.mkClo`), and the code otherwise. -/
def Link.fnVal (L : Link) (x : Id) (j : Int) : Value :=
  match L.ψ.lookup x with
  | some g => match L.fnT.lookup g with
    | some n => Inox.Lowered.mkClo g (Inox.Lowered.fnParams n) j
    | none => .IntV j
  | none => .IntV j

theorem fnVal_typed {L : Link} {x h : Id} {n : Nat} (hh : L.ψ.lookup x = some h)
    (hn : L.fnT.lookup h = some n) (j : Int) :
    L.fnVal x j = Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) j := by
  simp [Link.fnVal, hh, hn]

theorem fnVal_code {L : Link} {x : Id} (h : (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone))
    (j : Int) : L.fnVal x j = .IntV j := by
  unfold Link.fnVal
  split
  · next g hg =>
    simp only [hg, Option.all_some, Option.isNone_iff_eq_none] at h
    simp [h]
  · rfl

/-- The results of the type `U` of signed bit-vectors are lowered to those of the type `T'` of the
unsigned bit-vectors of the same width. -/
def sbvEq : Ty → Ty → Bool
  | .BVType true w, .BVType b w' => !b && w' == w
  | _, _ => false

/-- The results of the type `U` of function values are lowered to those of the type `T'` of
Logos: they are the integers, the Booleans, the reals, the strings or the unsigned bit-vectors,
or the wrappers of a type parameter, or values of a sort that `M` matches with the datatype `T'`,
or tuples of such values (`tupTyOk`), or characters, the value of the unit type, floating-point
numbers or rounding modes lowered as variables are (`convEq`), or signed bit-vectors (`sbvEq`), or
sets and maps of integers, Booleans, reals or unsigned bit-vectors, which lower to themselves
(`collRes`), or sets of type parameters or datatypes whose elements the query reads as it reads
those of its variables of sets (`smTyOk`: wrappers of type parameters, datatypes of `ds`). -/
def resOk (D : List Data) (M : List (Ty × Id)) (τ τs : List (Id × Id)) (ds : Id → Bool)
    (U T' : Ty) : Bool :=
  match wrapTy τ U with
  | some c => match T' with
    | .ADTType d [] => wrapOk D c d
    | _ => false
  | none => tyEq 100 T' U && (U matches .IntegerType || U matches .BooleanType || U matches .RealType ||
      U matches .StringType || U matches .BVType false _) ||
    (U matches .ADTType _ _) && fieldTyOk M U T' || tupTyOk D M U T' ||
    convEq D M U T' || sbvEq U T' || tyEq 100 T' U && collRes U ||
    (match U with | .SetType E => smElTy E | .MapType A B => smMapTy A B | _ => false) &&
      smTyOk D τ τs ds M U T'

theorem baseTy_of_resOk {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)}
    {ds : Id → Bool} {U T' : Ty}
    (h : resOk D M τ τs ds U T' = true) : baseTy U = U := by
  unfold resOk at h
  cases U <;> simp_all [wrapTy, baseTy, tupTyOk, convEq, sbvEq, collRes]

/-- The variable of the input that is matched with the variable `y` of the query. -/
def Link.pre (L : Link) (y : Id) : Option Id := (L.ρ.find? (·.2 == y)).map (·.1)

/-- A type of an argument of a function variable whose applications the link relates to those of
the query: of a field of the plain sorts `S`, a type parameter that `τ` wraps, or of `primArg`. -/
def argW (S : List Id) (A : Id → List Ty) (τ : List (Id × Id)) (T : Ty) : Bool :=
  plainField S A T || (wrapTy τ T).isSome || primArg T

/-- `argW`, a tuple of types of `argW`, or a set of `setArg`. -/
def argL (S : List Id) (A : Id → List Ty) (τ : List (Id × Id)) (T : Ty) : Bool :=
  argW S A τ T || (match T with
    | .TupleType Us => Us.all (argW S A τ)
    | _ => false) || setArg T

/-- What `argW` checks. -/
def ArgW (S : List Id) (A : Id → List Ty) (τ : List (Id × Id)) (T : Ty) : Prop :=
  plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true

/-- What `argL` checks. -/
def ArgL (S : List Id) (A : Id → List Ty) (τ : List (Id × Id)) (T : Ty) : Prop :=
  plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true ∨
    (∃ Us, T = .TupleType Us ∧ ∀ U ∈ Us,
      plainField S A U = true ∨ (wrapTy τ U).isSome = true ∨ primArg U = true) ∨
    setArg T = true

theorem argL_isFnTy {S : List Id} {A : Id → List Ty} {τ : List (Id × Id)} {T : Ty}
    (h : ArgL S A τ T) : isFnTy T = false := by
  rcases h with h | h | h | ⟨Us, h, -⟩ | h
  · exact plainField_isFnTy T h
  · cases T <;> simp_all [wrapTy, isFnTy]
  · cases T <;> simp_all [primArg, isFnTy]
  · subst h; rfl
  · cases T <;> simp_all [setArg, mapArg, isFnTy]

theorem argW_spec {S : List Id} {A : Id → List Ty} {τ : List (Id × Id)} {T : Ty}
    (h : argW S A τ T = true) :
    plainField S A T = true ∨ (wrapTy τ T).isSome = true ∨ primArg T = true := by
  simp only [argW, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem argL_spec {S : List Id} {A : Id → List Ty} {τ : List (Id × Id)} {T : Ty}
    (h : argL S A τ T = true) : ArgL S A τ T := by
  simp only [argL, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rcases argW_spec h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · split at h
    · next Us =>
      simp only [List.all_eq_true] at h
      exact .inr (.inr (.inr (.inl ⟨Us, rfl, fun U hU => argW_spec (h U hU)⟩)))
    · cases h
  · exact .inr (.inr (.inr (.inr h)))

/-- A type of a parameter of function values whose arguments are function values that a graph
of `fg` applies: a type of function values, of any parameters and result. -/
def fnArg (fg : List (Ty × Id)) (T : Ty) : Bool :=
  (fnTyGraph fg T).isSome && T matches .FunctionType _ _

theorem fnArg_spec {fg : List (Ty × Id)} {T : Ty} (h : fnArg fg T = true) :
    (∃ g, fnTyGraph fg T = some g) ∧ ∃ As B, T = .FunctionType As B := by
  unfold fnArg at h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · next As B => exact ⟨As, B, rfl⟩
  · cases h2

/-- The applications of the variable `x` of the input call the function `g` of Logos: `x` is of
the type of function values of `g`, and `g` is a function that no equation defines and that
the lowering doesn't call otherwise, whose parameters are the code of the function value, an
integer, and its arguments, and whose result is of the type of the result of the function value,
or no function of the query, where the query doesn't apply `x`. The arguments are integers or values of sorts whose values are integers and values of such sorts,
and so are the parameters of `g` after the first, with Booleans also, so that values of them
that are the same SMT values are the same. -/
def appCheck (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunTy T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := plainDatas (dataOf r)
      S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
      (Ts.all (argL S (L.instTargs R) L.τ) ||
        Ts.all (fun T => argL S (L.instTargs R) L.τ T || fnArg (L.cg R) T) &&
          (L.resCode g).isNone) &&
      SD.all (plainData (dataOf r) SD) &&
      (((freeSigs r).any fun s => s.name == g &&
        (match L.resCode g with
          | some _ => (s.ret matches .IntegerType)
          | none => resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret) &&
        (match s.params.map Prod.snd with
          | .IntegerType :: Ts' => Ts'.all (qArg SD)
          | _ => false)) ||
        (freeSigs r).all (·.name != g) && (L.resCode g).isNone &&
          resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U U)
    | _ => false
  | _, _ => false

/-- The variable `x` of the input, of a type of function values, is lowered to a typed function
variable of the query of type `T` (the reading with the hints for function values): `ψ` maps it
to a graph `h` of `fnT` of as many arguments as `T`, the closure that calls `h`, and the results
of `h` are of the result type of `T` (`resOk`). -/
def Link.typedVar (L : Link) (R : InputRead) (r : TermSteps) (x : Id) (T : Ty) : Bool :=
  (kind (dataOf r) T).isSome &&
  match T, L.ψ.lookup x with
  | .FunctionType As B, some h => L.fnT.lookup h == some As.length &&
      match L.appTy R h with
      | some (.FunctionType _ U) => resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U B
      | _ => false
  | _, _ => false

/-- The variable `y` of the query of the type `T` names the closures of a closed lambda of the
link (`lm`), which the link lowers to the closure that applies their code through the function `h`
of `fnT` of the lambda, of as many arguments as `T`: as `typedVar` asks of `h`. -/
def Link.lamVar (L : Link) (R : InputRead) (r : TermSteps) (y : Id) (T : Ty) : Bool :=
  (kind (dataOf r) T).isSome &&
  match T, L.lm.lookup y with
  | .FunctionType As B, some (_, _, h) => L.fnT.lookup h == some As.length &&
      match L.appTy R h with
      | some (.FunctionType _ U) => resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U B
      | _ => false
  | _, _ => false

theorem lamVar_spec {L : Link} {R : InputRead} {r : TermSteps} {y : Id} {T : Ty}
    (hv : L.lamVar R r y T = true) : (kind (dataOf r) T).isSome = true ∧
    ∃ As B ps b h Ts U, T = .FunctionType As B ∧ L.lm.lookup y = some (ps, b, h) ∧
      L.fnT.lookup h = some As.length ∧ L.appTy R h = some (.FunctionType Ts U) ∧
      resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U B = true := by
  unfold Link.lamVar at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨hk, hv⟩ := hv
  refine ⟨hk, ?_⟩
  split at hv
  · next As B ps b h hh =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨hn, hv⟩ := hv
    split at hv
    · next Ts U hT => exact ⟨As, B, ps, b, h, Ts, U, rfl, hh, hn, hT, hv⟩
    · cases hv
  · cases hv

theorem typedVar_spec {L : Link} {R : InputRead} {r : TermSteps} {x : Id} {T : Ty}
    (hv : L.typedVar R r x T = true) : (kind (dataOf r) T).isSome = true ∧
    ∃ As B h Ts U, T = .FunctionType As B ∧ L.ψ.lookup x = some h ∧
      L.fnT.lookup h = some As.length ∧ L.appTy R h = some (.FunctionType Ts U) ∧
      resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U B = true := by
  unfold Link.typedVar at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨hk, hv⟩ := hv
  refine ⟨hk, ?_⟩
  split at hv
  · next As B h hh =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨hn, hv⟩ := hv
    split at hv
    · next Ts U hT => exact ⟨As, B, h, Ts, U, rfl, hh, hn, hT, hv⟩
    · cases hv
  · cases hv


/-- The applications of the variable `x` of the input are applications of a typed function
variable of the query (the reading with the hints for function values), which the link lowers to
a closure that applies its value through the function `g` of the graph (`fnT`): `x` is of the type
of function values of `g`, `g` is no function of the query, of the equations or of `φ`, its
arguments are as `appCheck` asks, and a function of the query applies function values of the
lowered types of the arguments and of the result, integers and values of plain sorts. -/
def appCheckT (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunTy T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := plainDatas (dataOf r)
      S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
      (Ts.all (argL S (L.instTargs R) L.τ) ||
        Ts.all (fun T => argL S (L.instTargs R) L.τ T || fnArg L.fg T) &&
          (L.resCode g).isNone) &&
      SD.all (plainData (dataOf r) SD) &&
      (sigsR r).all (·.name != g) && (L.resCode g).isNone &&
      L.fnT.lookup g == some Ts.length &&
      (freeSigs r).any fun s => s.app && resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret &&
        match s.params.map Prod.snd with
        | .FunctionType As B :: As' => tysEqB As As' && tyEq 100 B s.ret &&
          As.length == Ts.length &&
          As.all (fun A => plainQField SD A || A matches .FunctionType _ _)
        | _ => false
    | _ => false
  | _, _ => false

/-- `appCheck`, or `appCheckT` where `fnT` has `g`. -/
def appCheckL (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  if (L.fnT.lookup g).isSome then appCheckT R r L x g else appCheck R r L x g

/-- The applications of the results of the applications of the curried function value `x` call
the function `g` of Logos: the results are of the type of function values of `g`, and `g` is
a function that no equation defines and that the lowering doesn't call otherwise, whose
parameters are the code of the function value, an integer, and its arguments, and whose result
is of the type of the result of the function value, as `appCheck` checks. The parameters of the
curried function value are of `argFnOk`, and its results are function values of `recOk` whose
arguments are as `appCheck` asks. -/
def rappCheck (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some (.FunctionType Ts0 (.FunctionType Ts U)), some T' =>
    Ts0.all (argFnOk R.ctors R.sorts) &&
    Ts.all (fun T => argL (L.plainSorts R) (L.instTargs R) L.τ T || fnArg (L.cg R) T) &&
    recOk R.ctors R.sorts (.FunctionType Ts U) &&
    tyEq 100 (.FunctionType Ts U) T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) && L.ψ.all (·.2 != g) &&
    let S := L.plainSorts R
    let SD := plainDatas (dataOf r)
    S.all (plainSort R.ctors R.sorts S (L.instTargs R)) &&
    SD.all (plainData (dataOf r) SD) &&
    (freeSigs r).any fun s => s.name == g && resOk (dataOf r) L.μ L.τ L.τs (L.elemData R) U s.ret &&
      match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (qArg SD)
      | _ => false
  | _, _ => false

end Inox.Joined
