/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Alpha
public import Inox.Joined.AlphaTypes
public import Inox.Joined.ContractMono
public import Inox.Joined.Read
public import Inox.Joined.LamBeta
public import Inox.Joined.LamRen
public import Inox.Joined.LamTR
public import Inox.Joined.LamInstances
public import Inox.Joined.EqCov
public import Inox.Joined.ClassTold
public import Inox.Joined.KnownTy
public import Inox.Joined.TypedTy
public import Inox.Joined.DfltFns
public import Inox.Joined.DeepDefs
public import Inox.Lowered.UnboundTy
public import Inox.Joined.CollPlain
public import Inox.Lowered.KindLike
public import Inox.ExprEqRefl
public import Inox.Lowered.Quots
public import Inox.Joined.CodedLams
public import Inox.Joined.SplitConjuncts
public import Inox.Joined.ClosedTrue
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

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
  /-- the functions of Logos that calls on variables are matched with lambdas, as those that
  lambdas are lifted to (`inox.lam.i`, applied to the parameters that the lambdas capture), with
  the lets around the lambdas, their parameters and bodies, and the variables of the call -/
  lfs : List (Id × List (Id × Expr) × List Param × Expr × List Id) := []
  /-- the calls of functions at type arguments, with the functions of Logos that they are matched
  with -/
  finsts : List (Id × List Ty × Id) := []
  /-- the calls of uninterpreted functions at type arguments, with the functions of no parameters
  that give the codes of their interpretations and the functions that the calls are matched with -/
  uinsts : List (Id × List Ty × Id × Id) := []
  /-- the constructions of constructors at type arguments, with the constructors of Logos that they
  are matched with -/
  cinsts : List (Id × List Ty × Id) := []
  /-- whether the datatypes at refined type arguments that the quantifiers of the input range over are
  read with the kinds of their fields (`richQTys`) -/
  rich : Bool := false

def Names.app (a b : Names) : Names :=
  ⟨a.vars ++ b.vars, a.funs ++ b.funs, a.ctors ++ b.ctors, a.fields ++ b.fields,
    a.apps ++ b.apps, a.unints ++ b.unints, a.rapps ++ b.rapps, a.lams ++ b.lams, a.lfs ++ b.lfs,
    a.finsts ++ b.finsts, a.uinsts ++ b.uinsts, a.cinsts ++ b.cinsts, a.rich || b.rich⟩

/-- The names `N` of an expression, where its type parameters are the types `Θ`. -/
def Names.at (N : Names) (Θ : List (Id × Ty)) : Names :=
  { N with
    finsts := N.finsts.map fun (f, tps, g) => (f, tysAt Θ tps, g)
    uinsts := N.uinsts.map fun (f, tps, c, g) => (f, tysAt Θ tps, c, g)
    cinsts := N.cinsts.map fun (c, tps, c') => (c, tysAt Θ tps, c') }

/-- The conjuncts `bs` with those of `pre ++ bs` before them. -/
def withBefore : List Expr → List Expr → List (List Expr × Expr)
  | _, [] => []
  | pre, b :: bs => (pre, b) :: withBefore (pre ++ [b]) bs

theorem withBefore_mem : ∀ {bs pre : List Expr} {q : List Expr × Expr}, q ∈ withBefore pre bs →
    (∀ e ∈ q.1, e ∈ pre ++ bs) ∧ q.2 ∈ pre ++ bs
  | b :: bs, pre, q, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨fun e he => List.mem_append_left _ he, by simp⟩
    · have := withBefore_mem h
      simpa using this

/-- The expressions that hold where `q` does: the conjuncts of a conjunction, the premise and the
negation of the conclusion of the negation of an implication, what an assumption assumes and what
it gives, the quantifiers of the conjuncts of a quantifier over a conjunction of propositions, also
under those before them that may fail, the lets of the parts of a body, and the quantifier over all parameters of nested quantifiers,
`n` deep. -/
def conjs : Nat → Expr → List Expr
  | 0, q => [q]
  | n + 1, .And qs => qs.flatMap (conjs n)
  | n + 1, .PropAnd qs => qs.flatMap (conjs n)
  | n + 1, .Not (.Implies a b) => conjs n a ++ conjs n (.Not b)
  | n + 1, .Assume p a | n + 1, .PropAssume p a => conjs n p ++ conjs n a
  | n + 1, .Forall ps (.PropAnd bs) =>
    bs.flatMap (fun b => conjs n (.Forall ps b)) ++ (withBefore [] bs).flatMap fun q =>
      let pre := q.1.filter (mayFailE 100)
      if pre.isEmpty then [] else conjs n (.Forall ps (.PropImplies (.PropAnd pre) q.2))
  | n + 1, .Forall ps (.PropImplies p (.PropAnd bs)) =>
    bs.flatMap fun b => conjs n (.Forall ps (.PropImplies p b))
  | n + 1, .Forall ps (.Forall qs b) =>
    if (param_ids (ps ++ qs)).Nodup then conjs n (.Forall (ps ++ qs) b) else [.Forall ps (.Forall qs b)]
  | n + 1, .Let x a b => (conjs n b).map (.Let x a)
  | _ + 1, q => [q]

/-- Whether `conjs` gives other quantifiers for the quantifier `q`, or for the body of a let, or takes
the only conjunct of such a body out of its conjunction. -/
def nestedQ : Expr → Bool
  | .Let _ _ (.And _) | .Let _ _ (.PropAnd _) => true
  | .Let _ _ b => nestedQ b
  | .Forall _ (.PropAnd _) | .Forall _ (.PropImplies _ (.PropAnd _)) => true
  | .Forall ps (.Forall qs _) => (param_ids (ps ++ qs)).Nodup
  | _ => false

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

/-- The lets around an expression, the outermost first, and the expression. -/
def letsOf : Expr → List (Id × Expr) × Expr
  | .Let x a b => let (ds, e) := letsOf b; ((x, a) :: ds, e)
  | e => ([], e)

/-- The lambda `e`, with the lets around it, that the call `e'` on variables stands for. -/
def liftedLam (e e' : Expr) : Option (Id × List (Id × Expr) × List Param × Expr × List Id) :=
  match letsOf e, e' with
  | (ds, .Lambda ps b), .FunctionInvocation c _ es' =>
    (es'.mapM fun e : Expr => match e with | .Variable y => some y | _ => none).map fun ys => (c, ds, ps, b, ys)
  | _, _ => none

/-- The lambdas of an expression, `n` deep, with their parameters and bodies, the outermost
first. -/
def lamsIn : Nat → Expr → List (List Param × Expr)
  | 0, _ => []
  | n + 1, e =>
    let all (es : List Expr) : List (List Param × Expr) := es.flatMap (lamsIn n)
    match e with
    | .Lambda ps b => (ps, b) :: lamsIn n b
    | .Forall _ b => lamsIn n b
    | .Let _ a b | .PropAssume a b | .PropImplies a b | .PropEquals a b => all [a, b]
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => lamsIn n a
    | .PropIf c a b => all [c, a, b]
    | .PropAnd es | .PropOr es | .FunctionInvocation _ _ es | .ADT _ _ es
    | .UninterpretedCall _ _ es => all es
    | .Application f es => all (f :: es)
    | e => match operands e with
      | some (_, es) => all es
      | none => []

/-- Whether a lambda in `e` captures `x`. -/
def lamCaptures (x : Id) (e : Expr) : Bool :=
  (lamsIn 1000 e).any fun (ps, b) => occurs_free x (.Lambda ps b)

/-- The expression `e'` of the query without its premise where that is variables, and the body `b` of
the quantifier that it is matched with has no premise: the query has such a premise for whether the
types of the parameters have values. -/
def skipVars (b e' : Expr) : Expr :=
  let isVar : Expr → Bool := fun e => e matches .Variable _
  match b, e' with
  | .Implies _ _, _ | .PropImplies _ _, _ => e'
  | _, .Implies (.And ps) c => if ps.all isVar then c else e'
  | _, .Implies p c => if isVar p then c else e'
  | _, _ => e'

/-- The body of the quantifier `e`, or of the one that `e` assumes, or `e` itself. -/
def unQuant : Expr → Expr
  | .PropAssume (.Forall _ b) (.BooleanLiteral true) | .Forall _ b => b
  | e => e

/-- How many implications `e` nests on the right, where a disjunction is one. -/
def impDepth : Nat → Expr → Nat
  | n + 1, .Implies _ b | n + 1, .PropImplies _ b => impDepth n b + 1
  | _, .Or _ | _, .PropOr _ => 1
  | _, _ => 0

/-- The call of a function that applies the code of an uninterpreted function which the lets `e'`
name last, that function, the function of its code and the terms of the arguments, which the lets
before name: what a call whose result is refined is lowered to. -/
def letCall (e' : Expr) : Option (Id × Id × List Expr) :=
  match (Inox.Lowered.unlets e').2.1.reverse with
  | .FunctionInvocation g _ (.FunctionInvocation c _ [] :: _) :: es => some (g, c, es.reverse)
  | _ => none

/-- The operands `es` of a conjunction or a disjunction with the first ones grouped as the query groups them, whose operands are
`es'` (`lowersCheck`). -/
def groupAs (es es' : List Expr) : List Expr :=
  let first (c : List Expr → Expr) (ys : List Expr) : List Expr :=
    if 2 ≤ ys.length && es.length + 1 == es'.length + ys.length then c (es.take ys.length) :: es.drop ys.length else es
  match es' with
  | .Or ys :: _ => first .Or ys
  | .And ys :: _ => first .And ys
  | _ => es

/-- The names of `e` with those of `e'` at the same positions. They are only candidates, which
the check checks. A call of a function that `I` inlines, which isn't lowered to a call, is
inlined: its parameters are then its arguments. -/
def pairsI (I : Id → Option (List Id × Expr)) : Nat → Expr → Expr → Names
  | 0, _, _ => {}
  | n + 1, e, e' =>
    let all (es es' : List Expr) : Names :=
      ((groupAs es es').zip es').foldl (fun acc (a, a') => acc.app (pairsI I n a a')) {}
    -- an expression that the query has under an assumption, as that of a typing
    let under (e e' : Expr) : Names := match e' with
      | .Assume _ b' | .PropAssume _ b' => pairsI I n e b'
      | _ => {}
    match e, e' with
    | .Variable x, .Variable y => { vars := [(x, y)] }
    | .Lambda ps b, .Variable y => { lams := [(y, ps, b)] }
    | .Lambda ps b, .FunctionInvocation c ts es' =>
      { lfs := (liftedLam (.Lambda ps b) (.FunctionInvocation c ts es')).toList }
    | .Let x a b, e' =>
      if let some l := liftedLam (.Let x a b) e' then { lfs := [l] } else
      -- a let whose variable a lambda captures is moved to the lambda (`Inox.Simplified.substL`)
      let b := if lamCaptures x b then (Inox.Simplified.substL x a 1000 b).getD b else b
      match findVar x 1000 b e', e' with
      | some a', _ => (pairsI I n b e').app (pairsI I n a a')
      | none, .And [.Equals a1 _, b'] => (pairsI I n a a1).app (pairsI I n b b')
      | none, _ => pairsI I n b e'
    | .FunctionInvocation f tps es, .FunctionInvocation g _ es' =>
      ({ funs := [(f, g)], finsts := [(f, tps, g)] } : Names).app (all es es')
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
    -- (one without parameters has no function that applies it)
    | .UninterpretedCall f tps [], .FunctionInvocation c _ []
    | .UninterpretedCall f tps [], .Assume _ (.FunctionInvocation c _ []) =>
      { unints := [(f, c)], uinsts := [(f, tps, c, "")] }
    | .UninterpretedCall f tps es, .FunctionInvocation g _ (.FunctionInvocation c _ [] :: es') =>
      ({ apps := [(f, g)], unints := [(f, c)], uinsts := [(f, tps, c, g)] } : Names).app (all es es')
    | .UninterpretedCall f tps es,
        .Assume _ (.FunctionInvocation g _ (.FunctionInvocation c _ [] :: es')) =>
      ({ apps := [(f, g)], unints := [(f, c)], uinsts := [(f, tps, c, g)] } : Names).app (all es es')
    | .UninterpretedCall f tps es, .Let x a b => match letCall (.Let x a b) with
      | some (g, c, es') =>
        ({ apps := [(f, g)], unints := [(f, c)], uinsts := [(f, tps, c, g)] } : Names).app (all es es')
      | none => {}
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
    | .Application f es, .Application f' es' => (pairsI I n f f').app (all es es')
    | .Application f es, .FunctionInvocation _ _ (f' :: es') =>
      (pairsI I n f f').app (all es es')
    | .ADT c tps es, .ADT c' _ es' | .ADT c tps es, .Assume _ (.ADT c' _ es') =>
      ({ ctors := [(c, c')], cinsts := [(c, tps, c')] } : Names).app (all es es')
    -- the class of a value of a quotient that the input constructs
    | .ADT c tps es, .FunctionInvocation _ _ [.ADT c' _ es'] =>
      ({ ctors := [(c, c')], cinsts := [(c, tps, c')] } : Names).app (all es es')
    -- a tuple whose datatype the script doesn't read back as tuples
    | .Tuple es, .ADT _ _ es' | .Tuple es, .Assume _ (.ADT _ _ es') => all es es'
    | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => pairsI I n a a'
    | .BVUnsignedToSigned a, e' => pairsI I n a e'
    | .BVSignedToUnsigned a, e' => pairsI I n a e'
    | .IsConstructor a c, .IsConstructor a' c' =>
      ({ ctors := [(c, c')] } : Names).app (pairsI I n a a')
    | .ADTSelector a f, .ADTSelector a' f' =>
      ({ fields := [(f, f')] } : Names).app (pairsI I n a a')
    -- the component of a tuple whose datatype the script doesn't read back as tuples
    | .TupleSelect a _, .ADTSelector a' _ => pairsI I n a a'
    | .Plus a b, .Plus a' (.Plus b' (.IntegerLiteral 0)) => all [a, b] [a', b']
    | .Times a b, .Times a' (.Times b' (.IntegerLiteral 1)) => all [a, b] [a', b']
    -- a quantifier under the premise that its parameters are of their types, where the query has one
    | .Forall _ b, .Forall _ (.Implies τ b') =>
      let N := pairsI I n b (if impDepth 1000 b ≤ impDepth 1000 b' then b' else .Implies τ b')
      if N.isEmpty && N.lams.isEmpty then pairsI I n b (.Implies τ b') else N
    | .Forall _ b, .Forall _ b' => pairsI I n b b'
    | e, .Assume p (.BooleanLiteral true) | e, .PropAssume p (.BooleanLiteral true) => pairsI I n e p
    -- under the premise that its parameters are of their types, or that these types have values, where
    -- the query has one
    | .Forall _ b, .Implies τ b' =>
      let N := pairsI I n b (if impDepth 1000 b ≤ impDepth 1000 b' then b' else skipVars b (.Implies τ b'))
      if N.isEmpty && N.lams.isEmpty then pairsI I n b b' else N
    -- a conjunction that the generator splits, with variables of its own for each conjunct
    | .Forall _ (.And es), .And es' =>
      -- each under those before it that may fail, or by itself under total functions
      ((es.zip (guardFails [] es)).zip es').foldl (fun N ((a, g), a') =>
        let b' := skipVars a (unQuant a')
        let N' := pairsI I n g b'
        N.app (if N'.isEmpty && N'.lams.isEmpty then pairsI I n a b' else N')) {}
    | .Forall _ b, e' => pairsI I n b (skipVars b e')
    | .Not (.Implies a b), .And [a', b'] => all [a, .Not b] [a', b']
    | .Not (.Implies a b), .And qs' => alignBy (pairsI I n) (conjs 1000 (.Not (.Implies a b))) qs'
    | .Not (.PropImplies a b), .And [a', b'] => all [a, .PropNot b] [a', b']
    | .Not (.PropImplies a b), .And qs' =>
      alignBy (pairsI I n) (conjs 1000 a ++ [.PropNot b]) qs'
    | .Not (.Forall [.Param _ (.RefinementType _ _ _)] b), .Not (.Implies _ b') => pairsI I n b b'
    | .Not (.Forall ps b), .Not b' => pairsI I n (.Forall ps b) (skipVars b b')
    | .Not (.Not a), e' => pairsI I n a e'
    | .Implies a b, .Implies (.BooleanLiteral true) (.Or [na, b']) => all [.Not a, b] [na, b']
    | .Implies a b, .Or [na, b'] => all [.Not a, b] [na, b']
    | .Not a, .Implies (.BooleanLiteral true) a' => pairsI I n (.Not a) a'
    | .Not (.And es), .Or es' => all (es.map .Not) es'
    | .Not (.GreaterThan a b), .LessEquals a' b' => all [a, b] [a', b']
    | .Not (.GreaterEquals a b), .LessThan a' b' => all [a, b] [a', b']
    | .Not (.LessThan a b), .GreaterEquals a' b' => all [a, b] [a', b']
    | .Not (.LessEquals a b), .GreaterThan a' b' => all [a, b] [a', b']
    | .ExtEquals a b, .Equals a' b' | .ExtElementOfSet a b, .ElementOfSet a' b'
    | .ExtSubsetOf a b, .SubsetOf a' b' => all [a, b] [a', b']
    -- a set of elements, as a literal and as additions to the empty set
    | .SetAdd s a, .FiniteSet es' _ => all ((flat (.SetAdd s a)).getD []).reverse es'
    | .FiniteSet es _, .SetAdd s' a' => all es ((flat (.SetAdd s' a')).getD []).reverse
    | .PropNot a, .Not a' | .PropNot a, .PropNot a' => pairsI I n a a'
    | .PropNot a, .Implies (.BooleanLiteral true) a' => pairsI I n (.PropNot a) a'
    | .PropNot a, e' => pairsI I n (.Not a) e'
    | .PropAnd es, .And es' => all es es'
    | .PropOr es, .Or es' => all es es'
    | .PropImplies a b, .Implies (.BooleanLiteral true) (.Or [na, b']) =>
      all [.PropNot a, b] [na, b']
    | .PropImplies a b, .Or [na, b'] => all [.PropNot a, b] [na, b']
    | .PropImplies a b, .Implies a' b' => all [a, b] [a', b']
    | e, .Implies (.BooleanLiteral true) e' => pairsI I n e e'
    | e, e' =>
      match operands e, operands e' with
      | some (i, es), some (j, es') => if i == j then all es es' else match e' with
        -- the term of a Boolean expression, or that it may fail
        | .Or (a' :: _) => pairsI I n e a'
        | _ => under e e'
      | _, _ => match collKids e, collKids e' with
        | some (i, es), some (j, es') => if i == j then all es es' else {}
        | _, _ => under e e'

/-- `pairsI` without inlining. -/
def pairs : Nat → Expr → Expr → Names := pairsI fun _ => none

/-- The functions of the input with those that they are lowered to: those that the constraints
call, and those that their bodies call, `n` calls deep: the bodies of the instance that a call of
the function of Logos is matched with. The bodies are matched as `simp` gives them, from the parameters
of the function. -/
def funPairs (R : InputRead) (P : List FunDef) (simp : List Id → Expr → Expr := fun _ b => b) :
    Nat → Names → Names
  | 0, N => N
  | n + 1, N =>
    let more := N.funs.map fun (f, g) =>
      match lookup_fun R.funs f, lookup_fun P g with
      | .Ok (.FunDef _ tparams ps _ _ b), .Ok (.FunDef _ _ _ _ _ b') =>
        let θ := ((N.finsts.find? fun (f0, _, g0) => f0 == f && g0 == g).map (·.2.1)).getD []
        (pairs 1000 (simp ps b) b').at (tparams.zip θ)
      | _, _ => {}
    let N' := more.foldl Names.app N
    let φ' := N'.funs.eraseDups
    if φ'.length == N.funs.eraseDups.length then N' else funPairs R P simp n N'

/-- The fields of the constructor `c` of the constructors `cs`. -/
def fieldsOf (cs : List Constructor) (c : Id) : List Id :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ _ fs) => fieldNames fs
  | _ => []

/-- A map-merge function of the equations: `g` is defined by a body of `Inox.MergeFn.mergeBodyOk` that
calls the free function `h` and the nullary code function `c`, merging maps from `keyTy` to `valTy` (in
Logos types). Where the body assumes the typing of `c`, `cty` is the type of the input that it is the
typing at. -/
structure MergeEntry where
  g : Id
  h : Id
  c : Id
  keyTy : Ty
  valTy : Ty
  cty : Option Ty := none

/-- The parts that the typing of a set or a map of the input names, where it is unfolded: the set or
the map is the value of the path `p`, a variable of the input or a component or field of the value of
a path. -/
inductive PartDef where
  /-- the element `e` and the rest `rest` of a set of elements of the type `U` -/
  | set (p : Expr) (e rest : Id) (U : Ty)
  /-- the key `k`, its value `v`, the default `d` and the rest `rest` of a map of keys of the type
  `K` and values of the type `V` -/
  | map (p : Expr) (k v d rest : Id) (K V : Ty)

/-- The path of the set or the map. -/
def PartDef.path : PartDef → Expr
  | .set p _ _ _ | .map p _ _ _ _ _ _ => p

/-- The type of the set or the map. -/
def PartDef.ty : PartDef → Ty
  | .set _ _ _ U => .SetType U
  | .map _ _ _ _ _ K V => .MapType K V

/-- The variables that name the parts, with their types. -/
def PartDef.vars : PartDef → List (Id × Ty)
  | .set _ e rest U => [(e, U), (rest, .SetType U)]
  | .map _ k v d rest K V => [(k, K), (v, V), (d, V), (rest, .MapType K V)]

/-- The matching of the names of the input with those of the query of Logos. -/
structure Link where
  /-- the variables of the input, with those of the query -/
  ρ : List (Id × Id)
  /-- the functions of the input, each at the names of its instances (`fi`), with those of the
  program of Logos -/
  φ : List (Id × Id)
  /-- the constructors of the input, each at the instances of its sort (`Link.insts`), with those of
  the program of Logos -/
  κ : List ((Id × Id) × Id)
  /-- the instances of the sorts of the input (`Link.insts`), each with the fields of its values and
  those of the program of Logos -/
  σ : List ((Id × Id) × Id)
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
  /-- the instances of the uninterpreted functions with type parameters, and of the functions with
  type parameters, that the lowering lowers, by their names (`fi`), with their type arguments -/
  θs : List (Id × List Ty) := []
  /-- the uninterpreted functions, and their instances (`θs`), whose results are refined, which the
  lowering assumes of their calls, with the parameters, the result and the refinement -/
  ur : List (Id × List Id × Id × Expr) := []
  /-- the uninterpreted functions without parameters, and their instances (`θs`), whose calls the
  lowering lowers to calls of a function of no parameters of Logos (`Inox.Lowered.LSig.uconst`): each
  with a name that is no function of the query, which `ψ` gives it as the function that applies its
  interpretation, and with that function of Logos, which the graph answers with the result of that
  application, where it has one (`ukGraph`) -/
  uk : List (Id × Id × Id) := []
  /-- the functions of `φ` whose bodies are lowered without assuming refinements of results of
  calls -/
  rf : List Id := []
  /-- the functions of `φ` whose bodies the check of the calls of the invariants lowers
  (`Inox.Lowered.LSig.invB`), next to quotients -/
  ri : List Id := []
  /-- the variables of curried function values of the input, with the functions of Logos that
  the applications of the results of their applications call -/
  ψr : List (Id × Id) := []
  /-- the functions of the equations that merge maps (`Inox.MergeFn.mergeBodyOk`), with the free
  functions whose results their bodies constrain and the free functions of no parameters of
  the codes that they pass them -/
  mg : List MergeEntry := []
  /-- the free functions that the constant maps of the input are lowered to calls of, which Logos
  reads where it doesn't read constant arrays, with the types of the keys and of the values of
  their maps, whose graph is the constant map of their argument (`Inox.Lowered.constG`) -/
  cs : List (Id × Ty × Ty) := []
  /-- the functions of the input whose bodies call an uninterpreted function of integers and
  Booleans on their parameters, with the free functions of the query that they are lowered to
  calls of, whose graph is the evaluation of that uninterpreted function (`gfGraph`), and other
  functions of the input without type parameters, with free functions of the query that no equation
  defines, whose graph is the lowering of the value of the call at the values that the arguments
  stand for (`giGraph`), so that their bodies, which the query may not be able to say, aren't
  lowered -/
  gf : List (Id × Id) := []
  /-- the lemmas of the input, functions whose bodies are propositions, with the functions of the
  query that they are lowered to, whose bodies assume what the lemmas state and give `true`: the
  assumptions of their calls are lowered to the assumptions of the calls of the query
  (`LSig.lemmas`), and they aren't functions of `φ` -/
  lem : List (Id × Id) := []
  /-- the predicates of the input, at the names of their instances, paired with predicates of the
  query only for their truth: the propositions of the input that call them are lowered to those of
  the query that call these (`Link.predPairs`), and they aren't functions of `φ`, so that no call
  of them is lowered as a value -/
  tp : List (Id × Id) := []
  /-- the functions of `ψ` whose applications the query reads as applications of typed function
  variables (the reading with the hints for function values), with the numbers of their
  arguments: the variables of `ψ` are lowered to closures that apply their values through them
  (`Inox.Lowered.mkClo`) -/
  fnT : List (Id × Nat) := []
  /-- pairs of expressions of the input of function values, each with variables of the input whose
  values are arguments where the applications of the two differ if the two do (`WitFIn`), and the
  type of the two -/
  dw : List (Expr × Expr × List Id × Ty) := []
  /-- variables of the input that hold function values, each with the expression of the input that a let binds
  it to: the two have one value (`WitFIn`), which no constraint says, as the program may not compare functions -/
  lets : List (Id × Expr) := []
  /-- the number of the variables of the input before those that name arguments where function values
  differ (`dw`) and parts of sets and maps (`parts`) -/
  outer : Nat := 0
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
  /-- the lets around the lambdas of `lf`, the outermost first, whose variables the lambdas capture:
  the graph evaluates them in the environment of the values of the variables of `la` -/
  ld : List (Id × List (Id × Expr)) := []
  /-- the types of the variables that the lambdas of `lc` and `lf` capture (`la`) that are neither
  integers nor function variables of `ψ`, for each lambda: the lambda of the body of a function with
  type parameters has one name for each instance, at which its variables have other types -/
  lt : List ((Id × Id) × Ty) := []
  /-- the variables of tuples that the lambdas of `lf` capture that Logos passes as values of a datatype
  of one constructor, as it encodes tuples, with that constructor: parameters of the functions of the
  kinds of `LK.tupd` -/
  ltd : List (Id × Id) := []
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
  /-- the datatypes of the input with an invariant, without type parameters, whose quantifiers the query
  guards by calls of typing functions that `typFnOk` doesn't accept but whose fields match by their kinds
  (`Inox.Joined.typFnEntryK`), with these functions and their datatypes of Logos -/
  typFnsK : List (Ty × Id × Id) := []
  /-- the types of the input, such as those of sets of quotients, whose quantifiers the query guards by a
  typing symbol over a sort that isn't a datatype, with the kind of their values, the symbol and the sort -/
  typSyms : List (Ty × LK × Id × Ty) := []
  /-- the sorts of the input with an invariant whose quantifiers the query guards by the invariant,
  with their invariants and the datatypes of Logos of their values (`Inox.Joined.invSortOk`) -/
  invSorts : List (Ty × Id × Id) := []
  /-- the datatypes of Logos whose values may not be lowered from values of the sorts that `μ`
  matches with them: those of sorts with an invariant, or with fields of such sorts -/
  exPairs : List Id := []
  /-- the sorts of the input whose invariants refine the fields of their sort in the program of
  Logos, by the functions that `invLowFn` checks the invariants are lowered to -/
  iv : List Id := []
  /-- the variables of the query of integers that name the codes of the closures of lambdas, with
the parameters and the body of the lambda and the dispatcher of codes that the lowering compares
them with, a function of `ψ` that is no function of `fnT`: the graph answers the call of the
variable with the code of the closure in the environment of the values of the variables of `la`
-/
  lc : List (Id × List Param × Expr × Id) := []
  /-- the Boolean variables of the query that stand for the truth of quantifiers of the input that
  its constraints don't say the truth of (`Inox.Joined.Link.truth`) -/
  tv : List (Id × Expr) := []
  /-- the functions of the query that the certificate lifts lambdas to, with the parameters and
the body of the lambda and the dispatcher of codes that the lowering compares them with: the
graph answers the call of the function, at the values of the variables of `la` that the lambda
captures, with the code of the closure in the environment of these values, as for `lc` -/
  lf : List (Id × List Param × Expr × Id) := []
  /-- The parameters of negated quantifiers whose witnesses are no variables of the query, with
  names for these witnesses: lambdas may capture them, and their closures then capture the
  witnesses. -/
  ωg : List (Id × Id) := []
  /-- the parameters of the functions of the input that are function values, by position, with
  the kinds they are lowered at: the closures that apply their codes through a graph of `gt`, and
  the tuples that Logos passes as values of a datatype of one constructor; at the position after
  the parameters, the kind of the result (`Link.fpResult`) -/
  fpk : List (Id × List (Nat × LK)) := []
  /-- the typing symbols of the query, functions of one parameter to the Booleans without
  definitions, with the kind and the type of the input whose typing they state: the graph answers
  them with the typing of the lowered values of the type, up to the SMT values of the datatypes of
  the query (`Inox.Joined.typingGS`) -/
  tys : List (Id × LK × Ty) := []
  /-- the types of sets, maps and tuples that hold function values of the typing symbols, with the types
  of the query of the parameters of the symbols (`Link.symTy`) -/
  sy : List (Ty × Ty) := []
  /-- the variables of the query that the unfolded typing of a set of integers of the input
  names: the variable of the input, and those of the query for an element of it and for the rest
  of it, which the model gives the first element of the set and the others -/
  sd : List (Id × Id × Id) := []
  /-- the variables of the query that the unfolded typing of a set that witnesses a parameter of a
  quantifier names, of elements of any type: the variable of the query of the set, a witness or the
  element of another such set, with the type of the input of the set, and those of the query for an
  element of it and for the rest of it, which the model gives the first element of the value of the
  witness and the others (`Link.swIn`) -/
  sw : List (Id × Ty × Id × Id) := []
  /-- the typing symbols of the query whose type is that of a path of the input that mentions
  variables: those of the input, and the parameters of the dependent tuples that the path selects
  from, with the paths of their values (`Inox.Joined.depTy`). The graph answers them as those of
  `tys`, with the typing of the type where its variables have their values
  (`Inox.Joined.depEnv`). -/
  tysD : List (Id × LK × Ty × List (Id × Expr)) := []
  /-- the values of the variables of the input that the graph reads the types of `tysD` at: those
  of the solution of the input that the model is of. No check reads them. -/
  inBs : List Binding := []
  /-- the variables of the query of a datatype of tuples that variables of the input of types of
  tuples are matched with, with the constructor of the datatype and its fields: the variable of
  the input is lowered to the construction of its components (`tdWrap`), and the selections of
  its components to the selections of the fields -/
  td : List (Id × Id × List Id) := []
  /-- The graphs that apply function values that the query never applies, of parameters or results
  that the link doesn't lower: no application is lowered to a call of them. -/
  na : List Id := []
  /-- the names of the instances of functions of the input that aren't those of the functions, with
  the functions: `φ`, `υ`, `ψ`, `rf` and `θs` are of names of instances -/
  fi : List (Id × Id) := []
  /-- further lambdas whose closures the constants of `lm`, `lc` and `lf` name: each is that of its
  constant up to the names of the variables that they bind (`Inox.Alpha.lamAlpha`), so that they
  have one function value over the same values of the variables that they capture -/
  lr : List (Id × List Param × Expr) := []
  /-- the types, without refinements, of the function values that quantifiers of the query quantify
  over by integers: those that are the code of no function value of such a type stand for its default
  one (`DefCodes`) -/
  qf : List Ty := []
  /-- those types of `qf` that have integers which are the code of no function value: where there are
  infinitely many, all integers can be codes (`ByResults.full`), and the query may compare them -/
  jf : List Ty := []
  /-- where functions are total, quantifiers of the query quantify over function values by integers:
  the classes of these go by their results (`PerLink.quant`), so that the values of the classes are
  those that the semantics types -/
  qt : Bool := false
  /-- the functions that apply the function values that the applications of the functions of `ψ`,
  `ψr` and `wa` give, where these are function values: the results are the codes that these functions
  (`Link.resCode`) apply -/
  wr : List (Id × Id) := []
  /-- the free functions of the query that say where the applications of codes of function values
  fail, with the functions that apply these codes: the graph answers them by whether that of the
  latter has no answer (`Inox.Joined.nfGraph`) -/
  nf : List (Id × Id) := []
  /-- the datatypes of the input, at type arguments, whose values have the kinds of the types of their
  fields (`kA`), where some have fields that only these kinds are those of, such as sets and maps: `μ`
  has these with `richTy` -/
  kd : List (Id × List Ty) := []
  /-- the functions that the quotients of the input are lowered to, where it has quotients -/
  quots : Option Inox.Lowered.Quots := none
  /-- the datatypes of the input, at type arguments, whose values have the kinds of the types of their
  fields with the codes of the function values inside, at any depth: those of `kd`, and those with
  functions in their fields -/
  kf : List (Id × List Ty) := []
  /-- the parts of sets and maps of the input that the unfolded typings of the query name, whose
  variables are variables of the input that the values of the parts are given to (`PartAt`) -/
  parts : List PartDef := []
  /-- the types of the quantifiers in the bodies of functions, with the type of the parameters of those of
  the query, the kind of their values and the typing symbol that guards these, if any (`Link.qtyOk`) -/
  qe : List (Ty × Ty × LK × Option Id) := []
  /-- under partial functions, the lowering takes the values of local definitions, and the arguments of
  calls of functions that it writes the bodies of, that may fail or run out of fuel, where it leaves
  them out: it then lowers no quantifiers (`Inox.Lowered.LSig.loose`) -/
  looseLets : Bool := false

/-- The graph answers the function `g` by an uninterpreted function or the calls of a function of the
input (`Link.gf`), by an uninterpreted function without parameters (`Link.uk`), or as the failures
of applications (`Link.nf`). -/
def Link.own (L : Link) (g : Id) : Bool :=
  L.gf.any (·.2 == g) || L.nf.any (·.1 == g) || L.uk.any (·.2.2 == g)

theorem Link.own_false {L : Link} {g : Id} (h : L.own g = false) :
    (∀ p ∈ L.gf, p.2 ≠ g) ∧ (∀ p ∈ L.nf, p.1 ≠ g) ∧ ∀ p ∈ L.uk, p.2.2 ≠ g := by
  simpa [Link.own, and_assoc] using h

/-- `l` with the instance of a type of a datatype that is matched with the datatype `s'` of Logos,
unless it has it: its name, its sort and its type arguments. The first instance of a sort is named
as the sort. -/
def addInst (l : List (Id × Id × List Ty)) : Ty × Id → List (Id × Id × List Ty)
  | (.ADTType s Ts, s') =>
    if l.any fun (_, s0, Us) => s0 == s && tysEqB (erase_all Us) (erase_all Ts) then l
    else l ++ [(if l.any (·.2.1 == s) then s ++ "@" ++ s' else s, s, Ts)]
  | _ => l

/-- The name of the instance of the sort `s` among `l` at the type arguments `θ`, without
refinements: that of the sort where `l` has none. -/
def instName (l : List (Id × Id × List Ty)) (s : Id) (θ : List Ty) : Id :=
  match l.find? fun (_, s0, Us) => s0 == s && tysEqB (erase_all Us) θ with
  | some (i, _) => i
  | none => s

/-- The function of the input that `h` names an instance of. -/
def Link.fn (L : Link) (h : Id) : Id := (L.fi.lookup h).getD h

/-- The name of the instance of the function `f` of the input at the type arguments `θ`. -/
def Link.fkey (L : Link) (f : Id) (θ : List Ty) : Option Id :=
  (L.θs.map Prod.fst).find? fun h => L.fn h == f && (L.θs.lookup h).any (tysEqB · θ)

theorem fkey_spec {L : Link} {f h : Id} {θ : List Ty} (hk : L.fkey f θ = some h) :
    L.fn h = f ∧ L.θs.lookup h = some θ := by
  have := List.find?_some hk
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at this
  obtain ⟨h1, θ', h2, h3⟩ := this
  exact ⟨h1, by rw [h2, tysEqB_eq h3]⟩

/-- The names of the functions whose calls are lowered to the same function whatever their type
arguments are: those that name no instance. -/
def Link.plainFn (L : Link) (f : Id) : Bool := (L.θs.lookup f).isNone && (L.fi.lookup f).isNone

theorem plainFn_spec {L : Link} {f : Id} (h : L.plainFn f = true) :
    L.fn f = f ∧ L.θs.lookup f = none := by
  simp only [Link.plainFn, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨by simp [Link.fn, h.2], h.1⟩

/-- The instances of the sorts of the input at type arguments that `μ` matches with datatypes of
Logos, one for all the type arguments that are the same without their refinements: a name, the sort
and the type arguments. -/
def Link.insts (L : Link) : List (Id × Id × List Ty) :=
  (L.μ.map fun p => (unRich p.1, p.2)).foldl addInst []

/-- `addInst`, with the type arguments of each instance without refinements next to it. -/
def addInstE (l : List ((Id × Id × List Ty) × List Ty)) :
    Ty × Id → List ((Id × Id × List Ty) × List Ty)
  | (.ADTType s Ts, s') =>
    let Es := erase_all Ts
    if l.any fun ((_, s0, _), Us) => s0 == s && tysEqB Us Es then l
    else l ++ [((if l.any (·.1.2.1 == s) then s ++ "@" ++ s' else s, s, Ts), Es)]
  | _ => l

theorem foldl_addInstE (ps : List (Ty × Id)) : ∀ l : List (Id × Id × List Ty),
    (ps.foldl addInstE (l.map fun p => (p, erase_all p.2.2))).map (·.1) = ps.foldl addInst l := by
  induction ps with
  | nil => intro l; simp [Function.comp_def]
  | cons p ps ih =>
    intro l
    have h : addInstE (l.map fun p => (p, erase_all p.2.2)) p =
        (addInst l p).map fun p => (p, erase_all p.2.2) := by
      obtain ⟨T, s'⟩ := p
      cases T <;> simp only [addInstE, addInst, List.any_map, Function.comp_def]
      split <;> simp
    rw [List.foldl_cons, List.foldl_cons, h, ih]

/-- `Link.insts`, which removes the refinements of the type arguments of each instance once. -/
def Link.instsOnce (L : Link) : List (Id × Id × List Ty) :=
  ((L.μ.map fun p => (unRich p.1, p.2)).foldl addInstE []).map (·.1)

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.insts_eq_once : @Link.insts = @Link.instsOnce := by
  funext L
  exact (foldl_addInstE _ []).symm

/-- The name of the instance of the sort `s` of the input at the type arguments `θ`, without
refinements: that of the sort where `μ` matches none. -/
def Link.nm (L : Link) (s : Id) (θ : List Ty) : Id := instName L.insts s θ

/-- The sort of the instance of the name `i`. -/
def Link.srt (L : Link) (i : Id) : Id :=
  match L.insts.lookup i with
  | some (s, _) => s
  | none => i

/-- The sort `s` has no other instance than the one named as the sort. -/
def Link.oneInst (L : Link) (s : Id) : Bool := L.insts.all fun (i, s0, _) => s0 != s || i == s

theorem nm_oneInst {L : Link} {s : Id} (h : L.oneInst s = true) (θ : List Ty) : L.nm s θ = s := by
  unfold Link.nm instName
  split
  · next i s0 Us hf =>
    have h1 := List.find?_some hf
    have h2 := List.all_eq_true.mp h _ (List.mem_of_find?_eq_some hf)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    simpa [h1.1] using h2
  · rfl

/-- The constructor of Logos that the constructor `c` of the input at the type arguments `θ`,
without refinements, is matched with. -/
def Link.ctorAt (L : Link) (R : InputRead) (c : Id) (θ : List Ty) : Option Id :=
  match lookup_ctor R.ctors c with
  | .Ok (.Constructor _ s _) => L.κ.lookup (c, L.nm s θ)
  | _ => none

theorem ctorAt_eq {L : Link} {R : InputRead} {c c0 s : Id} {fs : List Param} {θ : List Ty}
    (h : lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs)) :
    L.ctorAt R c θ = L.κ.lookup (c, L.nm s θ) := by simp only [Link.ctorAt, h]

/-- The names of the instances of the sorts of the input, and of the sorts. -/
def Link.instIds (L : Link) (R : InputRead) : List Id :=
  ((R.sorts.map fun (d : ADTSort) => match d with | .Sort s _ _ _ => s) ++ L.insts.map Prod.fst).eraseDups

/-- A quantifier of the query quantifies over the function values of the erased type `T`. -/
def Link.qfTy (L : Link) (T : Ty) : Bool := L.qf.any (tyEq 100 · T)

/-- A quantifier of the query quantifies over the function values of the erased type `T`, where some
integers are the code of none (`Link.jf`). -/
def Link.jfTy (L : Link) (T : Ty) : Bool := L.jf.any (tyEq 100 · T)

/-- The kind `k` of a tuple as Logos passes it where it encodes it as a value of a datatype of one
constructor `c`. -/
def tdK : Option Id → LK → LK
  | some c, .tuple ks => .tupd c ks
  | _, k => k

@[simp] theorem tdK_none (k : LK) : tdK none k = k := by cases k <;> rfl

/-- The kinds of the parameters of the function `f` of the input, `ks`, where `fpk` gives those of
its parameters of function values. -/
def Link.fpKinds (L : Link) (f : Id) (ks : List LK) : List LK :=
  match L.fpk.lookup f with
  | some ps => ks.zipIdx.map fun (k, i) => (ps.lookup i).getD k
  | none => ks

/-- The kind of the result of the function `f` of the input with the parameters of kinds `ks`, `k`,
where `fpk` gives it at the position after the parameters. -/
def Link.fpResult (L : Link) (f : Id) (ks : List LK) (k : LK) : LK :=
  match L.fpk.lookup f with
  | some ps => (ps.lookup ks.length).getD k
  | none => k

/-- The types without refinements of the function values that the graphs of `gt` apply, with
these graphs. -/
def Link.fg (L : Link) : List (Ty × Id) := L.gt.map fun (h, T) => (erase T, h)

/-- The type parameter that a type is. -/
def tpOf : Ty → Option Id
  | .TypeParameter a => some a
  | _ => none

/-- The types of the type parameters `tps`, the integers or the Booleans, of the parameters of
`pos` that are type parameters, which are those of `Ts'` at the same positions. -/
def instOf (tps : List Id) (pos : List (Option Id)) (Ts' : List Ty) : Option (List Ty) :=
  tps.mapM fun a => ((pos.zip Ts').find? (·.1 == some a)).bind fun (_, T) =>
    if Inox.Lowered.atomTy T then some T else none

/-- The types that the type parameters of the type `T` have where it is the type `T'`. -/
def tyParsAt : Nat → Ty → Ty → List (Id × Ty)
  | 0, _, _ => []
  | n + 1, T, T' =>
    let all (Ts Ts' : List Ty) := (Ts.zip Ts').flatMap fun (T, T') => tyParsAt n T T'
    match T, T' with
    | .TypeParameter a, T' => [(a, T')]
    | .ADTType s Ts, .ADTType s' Ts' => if s == s' then all Ts Ts' else []
    | .TupleType Ts, .TupleType Ts' => all Ts Ts'
    | .SetType E, .SetType E' | .BagType E, .BagType E' => tyParsAt n E E'
    | .MapType K V, .MapType K' V' => all [K, V] [K', V']
    | .FunctionType Ts U, .FunctionType Ts' U' => all (U :: Ts) (U' :: Ts')
    | _, _ => []

/-- The types that the type parameters of the type `T` have where the query has it as `T'`, whose
datatypes are the instances of `M`. -/
def tyParsBy (M : List (Ty × Id)) : Nat → Ty → Ty → List (Id × Ty)
  | 0, _, _ => []
  | n + 1, T, T' => match T, T' with
    | T, .ADTType s' [] => match M.find? (·.2 == s') with
      | some (T0, _) => tyParsAt n T (erase T0)
      | none => []
    | .TypeParameter a, T' => if Inox.Lowered.atomTy T' then [(a, T')] else []
    | .SetType E, .SetType E' => tyParsBy M n E E'
    | .MapType K V, .MapType K' V' => tyParsBy M n K K' ++ tyParsBy M n V V'
    | _, _ => []

/-- The type of the values of a type of functions without parameters. -/
def constTy : Ty → Option Ty
  | .FunctionType [] U | .PiType [] U => some U
  | _ => none

/-- Whether an expression of the query is a Boolean variable or its negation, which the solver
may assume of its own, or `true`. -/
def litShape : Expr → Bool
  | .Variable _ | .Not (.Variable _) | .BooleanLiteral true => true
  | _ => false

/-- Whether an expression of the query says of a variable only that it is itself. -/
def selfEq : Expr → Bool
  | .Equals (.Variable x) (.Variable y) => x == y
  | _ => false

/-- Whether an expression of the query says what a variable that names a quantifier of a constraint means:
the quantifier where it is true, or the falsity of an instance where it is false. -/
def truthShape : Expr → Bool
  | .Implies (.Variable _) (.PropAssume (.Forall _ _) (.BooleanLiteral true)) => true
  | .Implies (.Not (.Variable _)) (.Not _) => true
  | _ => false

/-- The expressions among those of the query `Qt` that the `n` constraints are lowered to, position by
position: all of them, those that don't say what names of quantifiers mean, one of which may only be
the name of the constraint, those of them that say something else than literals and that variables are themselves, or those that
aren't literals. -/
def ofConstraints (n : Nat) (Qt : List Expr) : List Expr :=
  if Qt.length == n then Qt
  else
    let Qs := Qt.filter (!truthShape ·)
    let Qn := Qs.filter fun q => !(litShape q || selfEq q)
    if Qs.length == n then Qs else if Qn.length == n then Qn else Qt.filter (!litShape ·)

/-- The disjunction `e` has `true` first. -/
def trueFirst : Expr → Bool
  | .Or (.BooleanLiteral true :: _) | .PropOr (.BooleanLiteral true :: _) => true
  | _ => false

/-- The name of the variable for the parameter `x` of a quantifier, where its body fails. -/
def failName (x : Id) : Id := x ++ "'"

/-- The quantifier of a constraint that says what fails where it doesn't hold, and what does: one that the input is
extended by, with variables at which its body fails then (`InputRead.addFail`). Its last disjunct, `false`, tells it from those of the
input. -/
def failOf : Expr → Option (Expr × Expr)
  | .PropOr [.Forall ps b, .PropNot b', .BooleanLiteral false] => some (.Forall ps b, .PropNot b')
  | _ => none

/-- The constraint with what `fs` says of the failure of its quantifiers in the place of their negations, `n` deep, as
disjuncts for the premises of implications. -/
def negFails (fs : List (Expr × Expr)) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let neg (e : Expr) : Option Expr := (fs.find? (exprEq 1000 ·.1 e)).map Prod.snd
    match e with
    | .PropNot a => (neg a).getD e
    | .PropAnd es => .PropAnd (es.map (negFails fs n))
    | .PropOr es => .PropOr (es.map (negFails fs n))
    | .PropImplies a b => match neg a with
      | some p => .PropOr [p, negFails fs n b]
      | none => .PropImplies a (negFails fs n b)
    | e => e

/-- The variables of the query that stand for the truth of quantifiers, where the expression `e` of the input has the
quantifier and `e'` the variable, `n` deep. -/
def truthNames : Nat → Expr → Expr → List (Id × Expr)
  | 0, _, _ => []
  | n + 1, e, e' =>
    let all (es es' : List Expr) : List (Id × Expr) := ((groupAs es es').zip es').flatMap fun (a, a') => truthNames n a a'
    match e, e' with
    | .Forall ps b, .Variable y => [(y, .Forall ps b)]
    | e, .Assume _ b' | e, .PropAssume _ b' => truthNames n e b'
    | .PropAnd es, .And es' | .And es, .And es' | .PropOr es, .Or es' | .Or es, .Or es' => all es es'
    | .PropNot a, .Not a' | .Not a, .Not a' => truthNames n a a'
    | .PropImplies a b, .Implies (.BooleanLiteral true) (.Or [na, b'])
    | .Implies a b, .Implies (.BooleanLiteral true) (.Or [na, b'])
    | .PropImplies a b, .Or [na, b'] | .Implies a b, .Or [na, b'] => all [.PropNot a, b] [na, b']
    | .PropImplies a b, .Implies a' b' | .Implies a b, .Implies a' b' => all [a, b] [a', b']
    | e, .Implies (.BooleanLiteral true) e' => truthNames n e e'
    | .PropEquals a b, .Equals a' b' => all [a, b] [a', b']
    | .PropIf c a b, .IfExpr c' a' b' => all [c, a, b] [c', a', b']
    | _, _ => []

/-- The quantifiers of the proposition, and the calls of functions, `n` deep, through its
connectives. -/
def propQs : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall _ _ | .FunctionInvocation _ _ _ => [e]
    | .PropAnd es | .PropOr es => es.flatMap (propQs n)
    | .PropNot a | .Not a | .PropAssume _ a => propQs n a
    | .PropImplies a b | .PropEquals a b => propQs n a ++ propQs n b
    | .PropIf c a b => propQs n c ++ propQs n a ++ propQs n b
    | _ => []

/-- The parameters of the quantifiers of `e`, with their types, `n` deep. -/
def qParams : Nat → Expr → List (Id × Ty)
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall ps b => (ps.map fun | .Param x T => (x, T)) ++ qParams n b
    | .PropAssume p b | .Assume p b | .PropImplies p b | .Let _ p b => qParams n p ++ qParams n b
    | .PropNot a => qParams n a
    | .PropEquals a b => qParams n a ++ qParams n b
    | .PropIf c a b => qParams n c ++ qParams n a ++ qParams n b
    | .PropAnd es | .PropOr es => es.flatMap (qParams n)
    | e => match operands e with
      | some (_, es) => es.flatMap (qParams n)
      | none => []

/-- Whether the lambdas that what the input says of the failure of a quantifier, `e`, has where `q'` of the query has constants, are
those that the steps `r` have for these constants: each variable of their bodies is in the place of one variable. -/
def sameLams (r : TermSteps) (e q' : Expr) : Bool :=
  let xs := (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst
  let eqs := r.lambdas.map fun e => { e with locals := xs }
  (pairs 1000 e q').lams.all fun (y, ps, b) => match eqs.find? fun e => (sigOf e).params.head?.any (·.1 == y) with
    | some e =>
      let M := (pairs 1000 b (bodyOf e)).vars.eraseDups
      (fvsE (.Lambda ps b)).all (fun x => (M.lookup x).isSome) && M.all fun p => M.lookup p.1 == some p.2
    | none => true

/-- The variables of the query that stand for the truth of quantifiers and that no constraint is matched with (`truths`): those of the
quantifiers below another one that fails, as in `∃ n. ∀ m. φ`, where the query has an instance in their place. Each is matched with the
first of the quantifiers `cands` that none before it is, where the names `N` and those that `pr` finds agree, with the parameters of
the query's quantifier, and of those in its body, as those of this one. The quantifiers whose failure, which `fails` gives, has the
lambdas of the counterexample of the query (`sameLams`) are first, as siblings such as `(∃ p. φ) ∧ (∃ q. ψ)` differ by these alone. -/
def belowTruths (r : TermSteps) (fails : Expr → Expr) (pr : Expr → Expr → Names) (N : Names) (truths : List (Id × Expr))
    (cands Qt : List Expr) : List (Id × Expr × List (Id × Id)) :=
  Qt.foldl (init := []) fun acc q => match q with
    | .Implies (.Variable y) (.PropAssume (.Forall ps b) (.BooleanLiteral true)) =>
      if (truths.lookup y).isSome || acc.any (·.1 == y) then acc else
      let fit := cands.filter fun
        | .Forall qs b' => qs.length == ps.length && acc.all (fun t => !exprEq 1000 t.2.1 (.Forall qs b')) &&
          truths.all (fun t => !exprEq 1000 t.2 (.Forall qs b')) &&
          let N' := pr (.Forall qs b') (.Forall ps b)
          (!N'.isEmpty || !N'.lfs.isEmpty) && N'.vars.all fun (x, z) => (N.vars.lookup x).all (· == z)
        | _ => false
      let neg := Qt.findSome? fun
        | .Implies (.Not (.Variable z)) q' => if z == y then some q' else none
        | _ => none
      match (if fit.length ≤ 1 then none else neg.bind fun q' => fit.find? fun e => sameLams r (fails e) q') <|> fit.head? with
      | some e@(.Forall qs _) =>
        let (xs, zs) := (qParams 1000 (.Forall ps b), qParams 1000 e)
        acc ++ [(y, e, if xs.length == zs.length then (xs.map (·.1)).zip (zs.map (·.1)) else (param_ids ps).zip (param_ids qs))]
      | _ => acc
    | _ => acc

/-- The names of the input that `pairs` matches with those of the query, position by position,
those of the quantifiers with those of what the query says of the variables for their truth
(`truthNames`, `belowTruths`), those of the constraints of `trueFirst` with one another but for `madeLifts`, and those that the
bodies of the functions that they match call, as `simp` gives these. -/
def Link.found (R : InputRead) (r : TermSteps)
    (simp : List Id → Expr → Expr := fun _ b => b) : Names :=
  let P := r.equations.map funOf
  let (Qm, Qt) := (queryOf r.tuples (appIds r) r.query).partition trueFirst
  let (Rm, Rf) := R.final.partition trueFirst
  let (Rx, Rf) := Rf.partition (failOf · |>.isSome)
  -- what the input says of the failure of the quantifier `q`
  let fs := Rx.filterMap failOf
  let fails (q : Expr) : Expr := (fs.find? (exprEq 1000 ·.1 q)).elim (.PropNot q) Prod.snd
  -- the expressions of the query that are those of the constraints, position by position
  let Qc := ofConstraints Rf.length Qt
  -- under assumptions that are not `true`, the names of `typings`, which they may assume
  let rec under (q : Expr) : Expr → Names
    | .Assume _ (.BooleanLiteral true) => {}
    | .Assume p b' =>
      ((typings R).foldl (fun acc e => acc.app (pairs 1000 e p)) (pairs 1000 q b')).app
        (under q b')
    | _ => {}
  -- the functions of the input, which a constraint may call where the query has their bodies
  let I : Id → Option (List Id × Expr) := fun f => match lookup_fun R.funs f with
    | .Ok (.FunDef f0 _ ps _ _ b) => if f0 = f then some (ps, b) else none
    | _ => none
  let N0 := ((if fs.isEmpty then [] else (Rf.zip Qc).map fun (q, q') => pairsI I 1000 (negFails fs 1000 q) q') ++
    ((Rf.zip Qc).map fun (q, q') => (pairsI I 1000 q q').app (under q q')) ++
    (Rm.zip Qm).map fun (q, q') => { (pairsI I 1000 q q').app (under q q') with lfs := [] }).foldl
    Names.app {}
  -- what the query says of the variables for the truth of quantifiers
  let truths := (Rf.zip Qc).flatMap fun (q, q') => truthNames 1000 q q'
  let below := belowTruths r fails (pairsI I 1000) N0 truths (fs.map Prod.fst ++ Rf.flatMap (propQs 1000)) Qt
  let truths := truths ++ below.map fun t => (t.1, t.2.1)
  let N0 := if truths.isEmpty then N0 else (Qt.map fun
    | .Implies (.Variable y) q' =>
      let N := ((truths.lookup y).map (pairsI I 1000 · q')).getD {}
      -- the functions of the lambdas of the quantifiers of `below` capture the parameters of these
      match below.lookup y with
      | some (_, xs) => { N with lfs := N.lfs.map fun (c, ds, ps, b, ys) => (c, ds, ps, b, ys.map fun y => (xs.lookup y).getD y) }
      | none => N
    | .Implies (.Not (.Variable y)) q' => ((truths.lookup y).map fun q => pairsI I 1000 (fails q) q').getD {}
    | _ => {}).foldl Names.app N0
  funPairs R P simp (R.funs.length + 1) N0

/-- The functions that lift the lambdas of the constraints of `trueFirst`, with these lambdas, as `Names.lfs` has those of
the other constraints: such a function may lift a lambda in the body of another one too. -/
def madeLifts (R : InputRead) (r : TermSteps) : List (Id × List (Id × Expr) × List Param × Expr × List Id) :=
  ((R.final.filter trueFirst).zip ((queryOf r.tuples (appIds r) r.query).filter trueFirst)).flatMap fun (q, q') =>
    (pairs 1000 q q').lfs

/-- The types of datatypes of the components of a type of tuples of the input, with the
datatypes of Logos of the components of the type of tuples `T'`, position by position. -/
def tupPairs : Nat → Ty → Ty → List (Ty × Id)
  | 0, _, _ => []
  | _ + 1, .ADTType s tps, .ADTType s' [] => [(.ADTType s tps, s')]
  | n + 1, .TupleType Ts, .TupleType Ts' => (Ts.zip Ts').flatMap fun (T, T') => tupPairs n T T'
  | _, _, _ => []

/-- A type argument of a sort of the input that is matched with a sort of Logos: a type without
dependent types, where the type parameters may be those of the input, which resolve to themselves
at the top of the input, where no type binding binds them (`unboundTy`). -/
def argTy (T : Ty) : Bool := unboundTy T

/-- `argTy` of each type. -/
def argTys (Ts : List Ty) : Bool := Ts.all argTy

theorem argTys_unbound : ∀ {Ts : List Ty}, argTys Ts = true → unboundTys Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [argTys, List.all_cons, argTy, Bool.and_eq_true] at h
    simp only [unboundTys, h.1, argTys_unbound (Ts := Ts) h.2, Bool.and_self]

/-- The type of datatype `T` of the parameter `x` of a quantifier of the input, of type arguments
of `argTys`, with the datatype of Logos of the parameter `x` of a quantifier of the query among
`qs`, unless `seen` has the instance. -/
def qSortPair (seen : Ty → Bool) (qs : List (Id × Ty)) (x : Id) : Ty → Option (Ty × Id)
  | .ADTType s tps@(_ :: _) =>
    if !argTys tps || seen (.ADTType s tps) then none
    else match qs.lookup x with
      | some (.ADTType s' []) => some (.ADTType s tps, s')
      | _ => none
  | _ => none

/-- The types `T` and `U` are of the same instance of a sort. -/
def sameInst (T U : Ty) : Bool := match T, U with
  | .ADTType s Ts, .ADTType t Us => s == t && tysEqB (erase_all Ts) (erase_all Us)
  | _, _ => false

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
    | .PropNot a | .Forall _ a | .Lambda _ a => ctorInsts n a
    | .PropIf c a b => ctorInsts n c ++ ctorInsts n a ++ ctorInsts n b
    | e => match operands e with
      | some (_, es) => es.flatMap (ctorInsts n)
      | none => []

/-- The types of datatypes of the parameters and the results of the type `T` of function values,
at any depth, with the datatypes of Logos of the type `T'` that the query gives them. -/
def fnPairs : Nat → Ty → Ty → List (Ty × Id)
  | 0, _, _ => []
  | n + 1, T, T' => match T, T' with
    | .FunctionType Ts U, .FunctionType Ts' U' =>
      ((U :: Ts).zip (U' :: Ts')).flatMap fun (T, T') => fnPairs n T T'
    | .SetType A, .SetType A' => fnPairs n A A'
    | .MapType A B, .MapType A' B' => fnPairs n A A' ++ fnPairs n B B'
    | T, T' => tupPairs 100 T T'

/-- The wrappers of the type parameters in the type `T` of the input, of values lowered to values of
`T'`: a type parameter lowered to a datatype of `D` of one constructor of one integer, with that
constructor and that datatype, also in refinements, the elements of sets and the keys and values
of maps, and the components of tuples. -/
def wrapPairs (D : List Data) : Nat → Ty → Ty → List (Id × Id × Id)
  | 0, _, _ => []
  | _ + 1, .TypeParameter a, .ADTType s [] => ((findData D s).bind fun d => match d.ctors with
      | [(c, [(_, .IntegerType)])] => some (a, c, s)
      | _ => none).toList
  | n + 1, .RefinementType _ T _, T' => wrapPairs D n T T'
  | n + 1, .TupleType Ts, .TupleType Ts' => (Ts.zip Ts').flatMap fun (T, T') => wrapPairs D n T T'
  | n + 1, .SigmaType ps U, .TupleType Ts' =>
    ((param_types ps ++ [U]).zip Ts').flatMap fun (T, T') => wrapPairs D n T T'
  | n + 1, .SetType A, .SetType A' => wrapPairs D n A A'
  | n + 1, .MapType A B, .MapType A' B' => wrapPairs D n A A' ++ wrapPairs D n B B'
  | _, _, _ => []

/-- The types of datatypes in the type `T`, also those of the arguments and the results of functions,
`n` deep. -/
def typeDatas : Nat → Ty → List Ty
  | 0, _ => []
  | n + 1, T => match T with
    | .ADTType _ tps => T :: tps.flatMap (typeDatas n)
    | .TupleType Ts => Ts.flatMap (typeDatas n)
    | .SetType A | .BagType A | .RefinementType _ A _ => typeDatas n A
    | .MapType A B => typeDatas n A ++ typeDatas n B
    | .FunctionType Ts U => (U :: Ts).flatMap (typeDatas n)
    | .PiType ps U | .SigmaType ps U => (U :: param_types ps).flatMap (typeDatas n)
    | _ => []

/-- The parameters of the quantifiers of the input that are datatypes at refined type arguments, refinements
of datatypes at type arguments, or sets, maps or tuples that hold datatypes at type arguments, whose names of constructors alone don't give their
kinds. -/
def richQTys (R : InputRead) : List (Id × Ty) :=
  (R.final.flatMap (qParams 1000)).filter fun (_, T) => match baseTy T with
    | .ADTType _ tps => !tysEqB tps (erase_all tps) || (T matches .RefinementType _ _ _) && !tps.isEmpty
    | T => (typeDatas 100 T).any (· matches .ADTType _ (_ :: _)) && !isFnTy T

/-- A datatype at type arguments with refinements. -/
def refinedArgs : Ty → Bool
  | .ADTType _ tps => !tysEqB tps (erase_all tps)
  | _ => false

/-- Whether the types of the variables and of the functions of the input, or those of `richQTys`, have
datatypes at type arguments whose values may have to be read with the kinds of their fields. -/
def hasRich (R : InputRead) : Bool :=
  !(richQTys R).isEmpty ||
  (R.vars.map Prod.snd ++ R.funs.flatMap fun | .FunDef _ _ _ Ts U _ => U :: Ts).any fun T =>
    (typeDatas 100 T).any refinedArgs

/-- The types of datatypes inside of sets and maps in the arguments and the results of the functions of the
type `T`, `n` deep, where `f` says whether `T` is one of these and `c` whether it is inside of one of these
collections. -/
def fnCollDatas : Nat → (f c : Bool) → Ty → List Ty
  | 0, _, _, _ => []
  | n + 1, f, c, T => match T with
    | .ADTType _ tps => (if c then [T] else []) ++ tps.flatMap (fnCollDatas n f false)
    | .TupleType Ts => Ts.flatMap (fnCollDatas n f c)
    | .SetType A | .BagType A => fnCollDatas n f f A
    | .MapType A B => fnCollDatas n f f A ++ fnCollDatas n f f B
    | .FunctionType Ts U => (U :: Ts).flatMap (fnCollDatas n true false)
    | .RefinementType _ A _ => fnCollDatas n f c A
    | _ => []

/-- The types `Ts` of datatypes with those in the types of the fields of their constructors, added `n`
times. -/
def typeDatasClosure (cs : List Constructor) (ss : List ADTSort) : Nat → List Ty → List Ty
  | 0, Ts => Ts
  | n + 1, Ts =>
    let more := Ts.flatMap fun
      | .ADTType s tps => match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
          | .Constructor _ s1 fs => if s1 != s then [] else
            (param_types (Inox.Simplified.substParams (tparams.zip tps) fs)).flatMap (typeDatas 100)
        | _ => []
      | _ => []
    let new := more.foldl (fun acc T => if (Ts ++ acc).any (sameInst · T) then acc else acc ++ [T]) []
    if new.isEmpty then Ts else typeDatasClosure cs ss n (Ts ++ new)

/-- The values of the type `T` of the input can be lowered to values of the type `T'`, `n` deep: datatypes
have constructors with such fields at the same positions, and function values are integers. -/
def dataFits (cs : List Constructor) (ss : List ADTSort) (D : List Data) : Nat → Ty → Ty → Bool
  | 0, _, _ => true
  | n + 1, T, T' => match T, T' with
    | .RefinementType _ T _, T' => dataFits cs ss D n T T'
    | .ADTType s tps, .ADTType s' [] => match lookup_sort ss s, findData D s' with
      | .Ok (.Sort _ tparams _ _), some d =>
        let fss := cs.filterMap fun
          | .Constructor _ s1 fs =>
            if s1 == s then some (param_types (Inox.Simplified.substParams (tparams.zip tps) fs)) else none
        fss.length == d.ctors.length && (fss.zip d.ctors).all fun (Ts, _, fs') =>
          Ts.length == fs'.length && (Ts.zip fs').all fun (T, _, T') => dataFits cs ss D n T T'
      | _, _ => false
    | .TupleType Ts, .TupleType Ts' =>
      Ts.length == Ts'.length && (Ts.zip Ts').all fun (T, T') => dataFits cs ss D n T T'
    | .SetType A, .SetType A' => dataFits cs ss D n A A'
    | .MapType A B, .MapType A' B' => dataFits cs ss D n A A' && dataFits cs ss D n B B'
    | T, T' => tyEq 100 (lowTy [] [] T) T'

/-- The types `Ts` of datatypes that `M` has no instance of, with datatypes of `D` that their values can
be lowered to and that `M` and the types before them don't have: the codes of function values that the
query never applies tell the values of the types of their arguments and results by any of them. -/
def dataGuesses (cs : List Constructor) (ss : List ADTSort) (D : List Data) (M : List (Ty × Id))
    (Ts : List Ty) : List (Ty × Id) :=
  Ts.foldl (fun acc T => if (M ++ acc).any (sameInst ·.1 T) || !closedTy T then acc else
    match D.find? fun d => !d.tuple && !(M ++ acc).any (·.2 == d.name) &&
        dataFits cs ss D 4 T (.ADTType d.name []) with
    | some d => acc ++ [(T, d.name)]
    | none => acc) []

mutual
/-- The type parameters in the type `T`. -/
def tyParsIn : Ty → List Id
  | .FunctionType Ts U => tyParsInL Ts ++ tyParsIn U
  | .TupleType Ts | .ADTType _ Ts => tyParsInL Ts
  | .SetType A | .BagType A | .RefinementType _ A _ => tyParsIn A
  | .MapType A B => tyParsIn A ++ tyParsIn B
  | .TypeParameter a => [a]
  | _ => []
/-- `tyParsIn` of each type. -/
def tyParsInL : List Ty → List Id
  | [] => []
  | T :: Ts => tyParsIn T ++ tyParsInL Ts
end

/-- The wrappers (`wrapPairs`) of the parameters and the results of the functions of the input that the
names `N` match with functions of the query, whose signatures are `sigs`. -/
def funWraps (R : InputRead) (D : List Data) (sigs : List Sig) (N : Names) : List (Id × Id × Id) :=
  N.funs.eraseDups.flatMap fun (f, g) =>
    match lookup_fun R.funs f, sigs.find? (·.name == g) with
    | .Ok (.FunDef _ tparams _ Ts T _), some s =>
      let θ := ((N.finsts.find? fun (f0, _, g0) => f0 == f && g0 == g).map (·.2.1)).getD []
      if tparams.length == θ.length then
        let Ts := (Inox.Simplified.substParams (tparams.zip θ) ((Ts ++ [T]).map (Param.Param ""))).map paramTy
        (Ts.zip (s.params.map Prod.snd ++ [s.ret])).flatMap fun (T, T') => wrapPairs D 100 T T'
      else []
    | _, _ => []

/-- The wrappers (`wrapPairs`) of the parameters and the results of the uninterpreted functions of
the input without type parameters, with the functions of the query of the signatures `free` that
apply them. -/
def unintWraps (R : InputRead) (D : List Data) (free : List Sig) (N : Names) : List (Id × Id × Id) :=
  N.apps.eraseDups.flatMap fun (x, g) =>
    match R.unintTys.find? (·.1 == x), free.find? (·.name == g) with
    | some (_, [], T), some s =>
      let Ts := match T with
        | .FunctionType Ts U => U :: Ts
        | .PiType ps U => U :: param_types ps
        | _ => []
      (Ts.zip (s.ret :: (s.params.map Prod.snd).drop 1)).flatMap fun (T, T') => wrapPairs D 100 T T'
    | _, _ => []

/-- The link of the names `N` of the input with those of the query: the names themselves, and
what follows from them, the constructors of the sorts of the variables and of their fields, the
fields of the constructors, the datatypes of the types of the variables and the wrappers of the
type parameters. With `bare`, a generic function that no call gives an instance of has none. -/
def Link.ofNames (R : InputRead) (r : TermSteps) (N : Names) (bare : Bool := false) : Link :=
  let D := dataOf r
  let free := freeSigs r
  let sigs := sigsOf r.equations ++ free
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) sigs r.query
  let cs := D.flatMap ctorsOfData
  -- the constructor of a field
  let ctorOfField (cs : List Constructor) (f : Id) : Option (Id × Id) := cs.findSome? fun
    | .Constructor c s fs => if (fieldNames fs).contains f then some (c, s) else none
  let ctorSort (cs : List Constructor) (c : Id) : Option Id := match lookup_ctor cs c with
    | .Ok (.Constructor _ s _) => some s
    | _ => none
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
  -- and those of the sorts without type parameters of the other constructions, which the query only has in what a
  -- lambda captures
  let κ1 :=
    let Ts := ((R.query ++ R.final).flatMap (ctorInsts 1000)).filterMap fun (c, tps) =>
      if !tps.isEmpty || (κ1.lookup c).isSome then none else (ctorSort R.ctors c).map (Ty.ADTType · [])
    if Ts.isEmpty then κ1 else
    let M := κ1.filterMap fun (c, c') => match ctorSort R.ctors c, ctorSort cs c' with
      | some s, some s' => some (.ADTType s [], s')
      | _, _ => none
    ctorClosure R.ctors D (R.ctors.length + 1) (κ1 ++ (dataGuesses R.ctors R.sorts D M Ts).flatMap fun
      | (.ADTType s _, s') => sortPairs R.ctors D s s'
      | _ => []).eraseDups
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
  -- parameters of the same names of the quantifiers of the query, of the instances that nothing
  -- above gives (their refinements, which the
  -- constructions erase, decide where the quantifiers are lowered)
  let qs := (queryOf r.tuples (appIds r) r.query).flatMap (qParams 1000)
  let ps := R.final.flatMap (qParams 1000)
  let μ0 := μ0 ++ (ps.filterMap fun (x, T) =>
    qSortPair (fun T => μ0.any fun p => sameInst p.1 T) qs x T)
  -- and, where `N.rich` says so, those of these parameters that are datatypes at refined type arguments,
  -- and those that sets, maps and tuples among these parameters hold, and those of the variables and
  -- functions above,
  -- whose values are lowered
  -- along the types of their fields (`kds`), as the typing symbols that guard the quantifiers of the
  -- query are those of these types
  let μq : List (Ty × Id) := if N.rich then ((richQTys R).flatMap fun (x, T) =>
    match (qs.lookup x).or ((N.vars.lookup x).bind (Γt.lookup ·)) with
    | some T' => (dataPairs 100 T T').filter fun (U, _) => match U with
      | .ADTType _ tps@(_ :: _) => argTys tps
      | _ => false
    | none => []) ++ (μ0 ++ (Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
        | some x => ((R.vars.lookup x).map (dataPairs 100 · T')).getD []
        | none => []) ++ N.funs.eraseDups.flatMap fun (f, g) =>
          match lookup_fun R.funs f, sigs.find? (·.name == g) with
          | .Ok (.FunDef _ [] _ Ts U _), some s =>
            ((U :: Ts).zip (s.ret :: s.params.map Prod.snd)).flatMap fun (T, T') => dataPairs 100 T T'
          | _, _ => []).filter (refinedArgs ·.1) else []
  -- and those of the parameters and the results of the function types of these variables and functions,
  -- which the function values that the query applies take and return, where one of the same instance has
  -- a datatype of the query
  let μq := if N.rich then μq ++ ((R.vars.map Prod.snd ++ N.funs.eraseDups.flatMap fun (f, _) =>
      match lookup_fun R.funs f with
      | .Ok (.FunDef _ [] _ Ts U _) => U :: Ts
      | _ => []).flatMap (typeDatas 100)).filterMap fun T =>
        if refinedArgs T && !(μq.any fun p => tyEq 100 p.1 T) then
          ((μq ++ μ0).find? fun p => sameInst p.1 T).map fun p => (T, p.2)
        else none
    else μq
  -- and those that the types of these parameters, and of those that the variables of the query
  -- witness, have inside
  let inQuants := ps.flatMap fun (x, T) =>
    match (qs.lookup x).or ((N.vars.lookup x).bind (Γt.lookup ·)) with
    | some T' => if unboundTy T then dataPairs 100 T T' else []
    | none => []
  -- and the instances of the constructions that the query matches with those of its own
  let μ0 := N.cinsts.foldl (fun μ (c, tps, c') =>
    if tps.isEmpty || !argTys tps then μ else
    match ctorSort R.ctors c, ctorSort cs c' with
    | some s, some s' =>
      if μ.any (fun p => sameInst p.1 (.ADTType s tps)) then μ else μ ++ [(.ADTType s tps, s')]
    | _, _ => μ) μ0
  -- and the instances of the sorts with type parameters of the constructions of the
  -- constraints and of the bodies of the functions without type parameters, such as the lists that
  -- a function returns, of the sorts that nothing above gives an instance of
  let bodyInsts := R.funs.flatMap fun
    | .FunDef _ tparams _ _ _ b => if tparams.isEmpty then ctorInsts 1000 b else []
  let μ0 := μ0 ++ ((R.query ++ R.final).flatMap (ctorInsts 1000) ++ bodyInsts).filterMap fun (c, tps) =>
    if tps.isEmpty then none else
    match lookup_ctor R.ctors c, κ1.lookup c with
    | .Ok (.Constructor _ s _), some c' =>
      if μ0.any (fun (p : Ty × Id) => match p.1 with | .ADTType s0 _ => s0 == s | _ => false)
      then none else
      (cs.findSome? fun | .Constructor c0 s' _ => if c0 == c' then some s' else none).map
        fun s' => (.ADTType s tps, s')
    | _, _ => none
  -- and the types of datatypes of the parameters and the results of the function values that the
  -- input applies, with those of what applies them in the query, of the instances that nothing
  -- above gives: arguments where two function values differ are of these types, and may be
  -- of no type of a variable of the input
  let μ0 := μ0 ++ ((N.apps.eraseDups.flatMap fun (x, g) => match R.vars.lookup x with
      | some (.FunctionType Ts U) =>
        (match free.find? (·.name == g) with
          | some s => fnPairs 100 (.FunctionType Ts U)
              (.FunctionType ((s.params.map Prod.snd).drop 1) s.ret)
          | none => []) ++
        match (ρ.lookup x).bind (Γt.lookup ·) with
          | some T' => fnPairs 100 (.FunctionType Ts U) T'
          | none => []
      | _ => []).filter fun (T, _) => !μ0.any fun p => sameInst p.1 T)
  -- and those of the parameters and the results of the functions that the input calls, with those of
  -- the functions of the query that these calls are matched with, of the instances that nothing above
  -- gives: a function may build the only values of an instance
  let μ0 := μ0 ++ ((N.funs.eraseDups.flatMap fun (f, g) =>
    match lookup_fun R.funs f, sigs.find? (·.name == g) with
    | .Ok (.FunDef _ tparams _ Ts T _), some s =>
      let θ := ((N.finsts.find? fun (f0, _, g0) => f0 == f && g0 == g).map (·.2.1)).getD []
      if tparams.length == θ.length && (θ.isEmpty || argTys θ) then
        let Ts := (Inox.Simplified.substParams (tparams.zip θ) ((Ts ++ [T]).map (Param.Param ""))).map paramTy
        (Ts.zip (s.params.map Prod.snd ++ [s.ret])).flatMap fun (T, T') => match T, T' with
          | .SetType A, .SetType A' => dataOfEl A A'
          | .MapType A B, .MapType A' B' => dataOfEl A A' ++ dataOfEl B B'
          | T, T' => (tupPairs 100 T T').filter fun p => match p.1 with
            | .ADTType _ tps => !tps.isEmpty
            | _ => false
      else []
    | _, _ => []).filter fun (T, _) => !μ0.any fun p => sameInst p.1 T)
  let μ0 := (μq ++ μq.map fun p => (erase p.1, p.2)).foldl (fun μ (T, s') =>
    if μ.any fun p => p.2 == s' && tyEq 100 p.1 T then μ else μ ++ [(T, s')]) μ0
  let μ1 := tyClosure (fun U U' => match U, U' with
    | .ADTType s tps, .ADTType s' [] => [(.ADTType s tps, s')]
    | _, _ => []) R.ctors R.sorts D (R.ctors.length + 1) μ0
  -- the types of datatypes that also sets, maps and tuples of the types of variables and of fields are
  -- of: those whose values are lowered by the names of their constructors (`plain`), and those whose
  -- values have the kinds of the types of their fields (`kds`); of one instance, there may be several
  -- types, of other refinements in their type arguments
  let μ2 := tyClosure (dataPairs 100) R.ctors R.sorts D (R.ctors.length + 1)
    (μ1 ++ ((Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
        | some x => ((R.vars.lookup x).map (dataPairs 100 · T')).getD []
        | none => []) ++ (N.apps.eraseDups.flatMap fun (x, g) =>
          match R.vars.lookup x, free.find? (·.name == g) with
          | some (.FunctionType Ts U), some s =>
            ((U :: Ts).zip (s.ret :: (s.params.map Prod.snd).drop 1)).flatMap fun (T, T') =>
              dataPairs 100 T T'
          | _, _ => []) ++ inQuants).filter fun (T, s') => !μ1.any fun p =>
            sameInst p.1 T && (p.2 != s' || tyEq 100 p.1 T))
  -- (and those that only the types of function values that the query never applies have inside)
  let μ2 := μ2 ++ dataGuesses R.ctors R.sorts D μ2 (typeDatasClosure R.ctors R.sorts (R.ctors.length + 1)
    ((R.vars.map Prod.snd ++ ps.map Prod.snd ++ μ2.map Prod.fst).flatMap (typeDatas 100)))
  -- the wrappers of the type parameters: of the variables of the query, and of the parameters
  -- and the results of the functions that applications of function values call
  -- (and of the elements of sets, the keys and values of maps and the components of tuples)
  let τv := Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => ((R.vars.lookup x).map (wrapPairs D 100 · T')).getD []
    | none => []
  let τf := N.apps.eraseDups.flatMap fun (x, g) => match R.vars.lookup x with
    | some (.FunctionType Ts U) => match free.find? (·.name == g) with
      | some s => ((U :: Ts).zip (s.ret :: (s.params.map Prod.snd).drop 1)).flatMap
          fun (T, T') => wrapPairs D 100 T T'
      | none => []
    | _ => []
  -- and of the parameters of the quantifiers of the constraints, with those of the same names of
  -- the quantifiers of the query, or with the variables of the query that witness them
  let τq := ps.flatMap fun (x, T) => match (qs.lookup x).or ((N.vars.lookup x).bind (Γt.lookup ·)) with
    | some T' => wrapPairs D 100 T T'
    | none => []
  -- and of the fields of the datatypes, such as `get` of `(Box T)`, once the type parameters of
  -- their sorts are the type arguments
  let τd := μ2.flatMap fun (T, s') => match T with
    | .ADTType s tps => match lookup_sort R.sorts s with
      | .Ok (.Sort _ tparams _ _) => R.ctors.flatMap fun
        | .Constructor c s1 fs => if s1 != s then [] else
          match (sortPairs R.ctors D s s').lookup c with
          | some c' => match findCtor D c' with
            | some (_, _, fs') => ((Inox.Simplified.substParams (tparams.zip tps) fs).zip fs').flatMap
                fun (p, (_, U')) => wrapPairs D 100 (paramTy p) U'
            | none => []
          | none => []
      | _ => []
    | _ => []
  -- and of the parameters and the results of the functions and the uninterpreted functions that the
  -- input calls: no variable may be of an uninterpreted sort
  let τg := funWraps R D sigs N ++ unintWraps R D free N
  let τw := (τv ++ τf ++ τq ++ τd ++ τg).eraseDups
  -- the other type parameters inside of the types of the variables, whose values the query never has
  -- by themselves, such as those of the function values that a tuple holds: a wrapper of the query that is of
  -- none of the above, or one of its own
  let τfree := ((R.vars.flatMap fun (_, T) => tyParsIn T).eraseDups).filter fun a =>
    τw.all (·.1 != a)
  let wfree := D.filterMap fun d => match d.ctors with
    | [(c, [(_, .IntegerType)])] =>
      if τw.all (·.2.1 != c) && μ2.all (·.2 != d.name) then some (c, d.name) else none
    | _ => none
  let τ := τw.map (fun (a, c, _) => (a, c)) ++ τfree.zipIdx.map fun (a, i) =>
    (a, ((wfree[i]?).map (·.1)).getD ("wrap$" ++ a))
  let τs := τw.map (fun (a, _, s) => (a, s)) ++ τfree.zipIdx.filterMap fun (a, i) =>
    (wfree[i]?).map fun w => (a, w.2)
  let fieldsOfInst (T : Ty) (s' : Id) : Option (List (List Param × List (Id × Ty))) := match T with
    | .ADTType s tps => match lookup_sort R.sorts s with
      | .Ok (.Sort _ tparams _ _) => (R.ctors.filterMap fun
          | .Constructor c s0 fs => if s0 == s then some (c, fs) else none).mapM fun (c, fs) =>
        (((sortPairs R.ctors D s s').lookup c).bind (findCtor D)).bind fun (_, _, fs') =>
          if fs.length == fs'.length then
            some (Inox.Simplified.substParams (tparams.zip tps) fs, fs')
          else none
      | _ => none
    | _ => none
  let plain := filterFix (fun S (T, s') => (fieldsOfInst T s').any (·.all fun (fs, fs') =>
    fieldsMatch S fs fs')) (μ2.length + 1) μ2
  let kdsOf (cg : Ty → Option Id) := filterFix (fun S (T, s') =>
    (μ2.find? (fun p => sameInst p.1 T)).any (·.2 == s') &&
    (fieldsOfInst T s').any (·.all fun (fs, fs') =>
      let Ts := fs.map paramTy
      (kAs τ (fun s tps => S.any fun p => tyEq 100 p.1 (.ADTType s tps)) (fun s _ => s) cg
        Ts).isSome && tysEqB (fs'.map Prod.snd) (lowTys τs S Ts) && fieldsEkOk D τ τs S Ts))
    (μ2.length + 1) μ2
  -- `kds` have no function values in their fields, and those of `kfs` may
  let kds := kdsOf fun _ => none
  let kfs := kdsOf fun _ => some ""
  let among (l : List (Ty × Id)) (e : Ty × Id) : Bool := l.any fun p => p.2 == e.2 && tyEq 100 p.1 e.1
  -- the datatypes that the variables of sets and maps, the parameters and the results of functions of
  -- these types, and the parameters of quantifiers, have inside: those with function values, and those
  -- of the variables and the functions at type arguments, are read at the kinds of the types of their
  -- fields
  let inColl (T T' : Ty) : List (Ty × Id) := if alongTy [] T then dataPairs 100 T T' else []
  let inColls := (Γt.flatMap fun (y, T') => match (ρ.find? (·.2 == y)).map (·.1) with
    | some x => ((R.vars.lookup x).map (inColl · T')).getD []
    | none => []) ++ (N.apps.eraseDups.flatMap fun (x, g) =>
      match R.vars.lookup x, free.find? (·.name == g) with
      | some (.FunctionType Ts U), some s =>
        ((U :: Ts).zip (s.ret :: (s.params.map Prod.snd).drop 1)).flatMap fun (T, T') => inColl T T'
      | _, _ => []) ++
    -- (and of the functions that the query never applies)
    let Ts := (R.vars.map Prod.snd ++ ps.map Prod.snd ++ μ2.map Prod.fst).flatMap
      (fnCollDatas 100 false false)
    μ2.filter fun (T, _) => Ts.any (tyEq 100 T)
  -- the function values that the query applies read the datatypes of their arguments by their names only
  -- where the fields are integers, Booleans and such datatypes (`plainSort`): where the fields of one hold
  -- other scalars, all datatypes with such fields are lowered along the types of their fields
  -- (and so where the fields of one are datatypes at type arguments with refinements)
  let rec base : Ty → Ty
    | .RefinementType _ T _ => base T
    | T => T
  let plainOf (fns : Bool) := filterFix (fun S (T, s') => (fieldsOfInst T s').any (·.all fun (fs, fs') =>
    fieldsMatch S fs fs' && fs.all fun p => match base (paramTy p) with
      | .IntegerType | .BooleanType => true
      | .ADTType _ tps => tysEqB (erase_all tps) tps
      | .FunctionType _ _ | .PiType _ _ => fns
      | _ => false)) (plain.length + 1) plain
  let plainA := plainOf false
  let appArgs := N.apps.eraseDups.flatMap fun (x, g) =>
    match R.vars.lookup x, free.find? (·.name == g) with
    | some (.FunctionType Ts _), some s =>
      (Ts.zip ((s.params.map Prod.snd).drop 1)).flatMap fun (T, T') => dataPairs 100 T T'
    | _, _ => []
  -- as are the datatypes with function values next to other fields that a lambda may capture (`Link.cloSorts`
  -- has the ones without other fields), whose typing the kinds of their fields give
  let held := if R.query.any (fun q => !(lamsIn 1000 q).isEmpty) then μ2.filter (!among kds ·) else []
  let odd (S : List (Ty × Id)) e := among kfs e && among plain e && !among S e
  let plain := if appArgs.any (odd plainA) || (!held.isEmpty && held.any (odd (plainOf true))) then plainA
    else plain
  let anyRich := !μq.isEmpty || (kfs.any fun e => !among plain e) ||
    (inColls.any fun e => among kfs e && (!among kds e || e.1 matches .ADTType _ (_ :: _))) ||
    inQuants.any fun e => among kfs e && !among kds e
  let μp := if anyRich then μ1 ++ kfs.filter (!among μ1 ·) else μ1
  -- the types of one instance that differ in the refinements of their type arguments are related by
  -- the names of their constructors
  let ofColls (e : Ty × Id) : Bool := among inColls e && μp.all fun p =>
    !sameInst p.1 e.1 || tyEq 100 p.1 e.1
  -- the datatypes of `μq`, with those that the types of their fields hold
  let μqs := tyClosure (dataPairs 100) R.ctors R.sorts D (R.ctors.length + 1) μq
  let μ := if anyRich then μp.map fun e =>
      if among kfs e && (!among plain e || ofColls e || μqs.any fun p => sameInst p.1 e.1) then
        (richTy e.1, e.2)
      else e
    else μ1
  let atArgs (l : List (Ty × Id)) : List (Id × List Ty) :=
    if anyRich then l.filterMap fun (T, _) => match T with
      | .ADTType s tps => some (s, tps)
      | _ => none
    else []
  let kd := atArgs kds
  let kf := atArgs kfs
  let is := μp.foldl addInst []
  -- the constructors of each instance, and those of the sorts that `μ` has no instance of, which
  -- the names match
  let noInst (s : Id) : Bool := is.all fun (_, s0, _) => s0 != s
  let κ : List ((Id × Id) × Id) := ((μp.flatMap fun (p : Ty × Id) => match p with
    | (.ADTType s Ts, s') =>
      (sortPairs R.ctors D s s').map fun (q : Id × Id) =>
        ((q.1, instName is s (erase_all Ts)), q.2)
    | _ => []) ++ κ1.filterMap fun (c, c') => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s _) => if noInst s then some ((c, s), c') else none
      | _ => none).eraseDups
  -- the fields of the constructors of each instance, position by position
  let σ : List ((Id × Id) × Id) := ((κ.flatMap fun (p : (Id × Id) × Id) =>
      ((fieldsOf R.ctors p.1.1).zip (fieldsOf cs p.2)).map fun (q : Id × Id) =>
        ((p.1.2, q.1), q.2)) ++
    N.fields.filterMap fun (f, f') => match ctorOfField R.ctors f with
      | some (_, s) => if noInst s then some ((s, f), f') else none
      | none => none).eraseDups
  -- the instances of the equivalences of quotients, which no expression of the input calls, and of the
  -- functions that they call: those of the parameters of the type of the representation in the query
  let eqvs := μp.filterMap fun (p : Ty × Id) => match p with
    | (.ADTType s θ@(_ :: _), s') =>
      (R.ctors.findSome? fun
        | .Constructor c s0 _ => if s0 == s then sort_equality R.program c else none).bind fun f =>
      ((findData D s').bind fun d => match d.ctors with
        | [(_, [(_, T')])] => some T'
        | _ => none).bind fun T' =>
      (N.funs.find? fun (f0, g) => f0 == f && (sigsOf r.equations).any fun s =>
        s.name == g && tysEqB (s.params.map Prod.snd) [T', T']).map fun (_, g) =>
          (f, erase_all θ, g)
    | _ => none
  let E := if eqvs.isEmpty then {} else funPairs R (r.equations.map funOf) (fun _ b => b) (R.funs.length + 1)
    { funs := eqvs.map fun (f, _, g) => (f, g), finsts := eqvs }
  let N := { N with
    funs := N.funs ++ E.funs.filter fun p => !N.funs.contains p
    finsts := N.finsts ++ E.finsts }
  -- (an application of a function value that is an uninterpreted function without parameters is no
  -- call of that function)
  let applied := N.apps.map (·.2)
  let isConst (f : Id) : Bool := R.unintTys.any fun (f', _, T) => f' == f && (constTy T).isSome
  let N := { N with apps := N.apps.filter (!isConst ·.1) }
  -- the instances of the uninterpreted functions with type parameters, and of the functions
  -- with type parameters whose bodies call them with type arguments, of the types of the
  -- parameters of the functions of Logos that they are matched with
  let θu := N.unints.eraseDups.filterMap fun (f, c) =>
    match R.unintTys.find? (·.1 == f), N.apps.lookup f with
    | some (_, tps@(_ :: _), T), some g => match free.find? (·.name == g) with
      | some s =>
        (instOf tps ((paramTys T).map tpOf) ((s.params.map Prod.snd).drop 1)).map ((f, c), ·)
      | none => none
    -- one without parameters, by the type of its constant
    | some (_, tps@(_ :: _), T), none => match constTy T, free.find? (·.name == c) with
      | some U, some s =>
        let at' := tyParsBy μp 100 (erase U) s.ret
        (tps.mapM fun a => at'.lookup a).map ((f, c), ·)
      | _, _ => none
    | _, _ => none
  let θf := N.funs.eraseDups.filterMap fun (f, g) =>
    match lookup_fun R.funs f, R.ptps.lookup f with
    | .Ok (.FunDef _ tps@(_ :: _) _ _ _ _b), some (pos, pk) =>
      match sigs.find? (·.name == g) with
        | some s => (instOf tps (pos ++ [pk]) (s.params.map Prod.snd ++ [s.ret])).map ((f, g), ·)
        | none => none
    | _, _ => none
  -- and, for a function of the input that is matched with several of Logos, such as the invariant of a
  -- datatype that has values of datatypes of the same sort inside, or with one at no instance that the
  -- calls give, such as a function that only the equality or the invariant of a sort calls, the type
  -- arguments of the datatypes that its parameters and its result are matched with
  let θs' := N.funs.eraseDups.filterMap fun (f, g) =>
    if !(N.funs.any fun p => p.1 == f && p.2 != g) && (bare || θf.any (·.1 == (f, g))) then none else
    match lookup_fun R.funs f, sigs.find? (·.name == g) with
    | .Ok (.FunDef _ tps@(_ :: _) _ pts ret _), some s =>
      let bound := ((pts ++ [ret]).zip (s.params.map Prod.snd ++ [s.ret])).flatMap fun
        | (.ADTType s0 Us, .ADTType s' []) => μp.flatMap fun
          | (.ADTType s1 θ, s'') => if s1 == s0 && s'' == s' && Us.length == θ.length then
              (Us.zip (erase_all θ)).filterMap fun
                | (.TypeParameter a, V) => some (a, V)
                | _ => none
            else []
          | _ => []
        | _ => []
      (tps.mapM fun a => bound.lookup a).map ((f, g), ·)
    | _, _ => none
  let θf := θf ++ θs'
  -- the instances of these functions: those that the calls are matched at, whose type arguments are
  -- of `argTys`, with their refinements, and those that only the types of the parameters of the
  -- function of Logos give. The first instance of a function has its name.
  let named {α : Type} (l : List (Id × List Ty × α)) (tag : α → Id) : List (Id × Id × List Ty × α) :=
    l.foldl (fun acc (f, θ, a) =>
      if acc.any fun (_, f0, θ0, _) => f0 == f && tysEqB θ0 θ then acc
      else acc ++ [(if acc.any (·.2.1 == f) then f ++ "@" ++ tag a else f, f, θ, a)]) []
  -- (a function may also be called at the abstract types of the input, which are the type parameters
  -- that no function has, and at types of these)
  let absOf (a : Id) : Bool := !R.funs.any fun | .FunDef _ tps _ _ _ _ => tps.contains a
  let ofInput : Ty → Bool := fun
    | .TypeParameter a => absOf a
    | T => Inox.Lowered.boundTy (Inox.Lowered.absTys ((τ.map (·.1)).filter absOf)) T
  let fis : List (Id × Id × List Ty × Id) := named (N.funs.eraseDups.filterMap fun (f, g) =>
    let at? := (N.finsts.find? fun (f0, tps, g0) =>
      f0 == f && g0 == g && !tps.isEmpty && tps.all ofInput).map (·.2.1)
    match at?, θf.find? fun (p : (Id × Id) × List Ty) => p.1 == (f, g) with
    | some θ, _ | none, some (_, θ) => some (f, θ, g)
    | none, none => none) id
  let uis : List (Id × Id × List Ty × Id × Id) := named (N.unints.eraseDups.filterMap fun (f, c) =>
    match N.uinsts.find? fun (f0, tps, c0, _) =>
      f0 == f && c0 == c && !tps.isEmpty && tps.all ofInput with
    | some (_, tps, _, g) => some (f, erase_all tps, c, g)
    | none => match θu.lookup (f, c), N.apps.lookup f with
      | some θ, some g => some (f, θ, c, g)
      | some θ, none => some (f, θ, c, "")
      | _, _ => none) (·.1)
  let φ := N.funs.eraseDups.flatMap fun (f, g) =>
    if fis.any (·.2.1 == f) then
      fis.filterMap fun (h, f0, _, g0) => if f0 == f && g0 == g then some (h, g) else none
    else [(f, g)]
  -- the fields of function values of each instance, by the names of `Link.fieldKey`, with a function
  -- that applies function values of their types at its type arguments: one that the applications of
  -- the field are matched with, where one of these is
  let sortAs (T T' : Ty) : Bool := match T, T' with
    | .ADTType _ _, .ADTType s' [] => μp.any fun p => p.2 == s' && sameInst p.1 T
    | .FunctionType _ _, .IntegerType => true
    | T, T' => tyEq 100 (erase T) T' || tyEq 100 (lowTy τs μ2 T) T'
  let applies (Ts : List Ty) (U : Ty) (g : Id) : Bool := free.any fun s =>
    s.name == g && match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts.length == Ts'.length &&
        (Ts.zip Ts').all (fun p => sortAs p.1 p.2) && sortAs U s.ret
      | _ => false
  let dispatchers := (applied ++
    (free.filter (·.app)).map (·.name)).eraseDups
  let sorts0 : List (Id × Id × List Ty) := R.sorts.filterMap fun (d : ADTSort) => match d with
    | .Sort s tps _ _ => if tps.isEmpty && noInst s then some (s, s, []) else none
  let ψfs : List (Id × Id × Id) := (is ++ sorts0).flatMap fun (i, s, θ) =>
    match lookup_sort R.sorts s with
    | .Ok (.Sort _ tps _ _) =>
      let Θ := tps.zip (erase_all θ)
      R.ctors.flatMap fun (d : Constructor) => match d with
        | .Constructor _ s0 fs => if s0 != s then [] else fs.filterMap fun (d : Param) => match d with
          | .Param f T => match arrowAt Θ T with
            | .FunctionType Ts U =>
              ((((N.apps.filter (·.1 == f)).map (·.2)) ++ dispatchers).find? (applies Ts U)).map
                (f, (if i == s then f else f ++ "@" ++ i), ·)
            | _ => none
    | _ => []
  let υ := (N.unints.eraseDups.filter fun (f, _) => !uis.any (·.2.1 == f)) ++
    uis.map fun (h, _, _, c, _) => (h, c)
  -- the uninterpreted functions without parameters
  let uk := (υ.filter fun (h, _) => R.unintTys.any fun (f, _, T) =>
      f == ((uis.lookup h).map (·.1)).getD h && (constTy T).isSome).map fun (h, c) =>
    (h, "const@" ++ c, c)
  let υ := υ.filter fun (h, _) => !uk.any (·.1 == h)
  let ψ := (N.apps.eraseDups.filter fun (f, _) =>
      !uis.any (·.2.1 == f) && !ψfs.any (·.1 == f)) ++
    (uis.filter fun (h, _) => !uk.any (·.1 == h)).map (fun (h, _, _, _, g) => (h, g)) ++ ψfs.map Prod.snd ++
    uk.map fun (h, g, _) => (h, g)
  let θs := uis.map (fun (h, _, θ, _) => (h, θ)) ++ fis.map fun (h, _, θ, _) => (h, θ)
  let fi := (uis.map (fun p => (p.1, p.2.1)) ++ fis.map fun p => (p.1, p.2.1)).filter fun p =>
    p.1 != p.2
  -- the variables of the query of a datatype of one constructor that variables of the input of
  -- types of tuples are matched with, with that constructor and its fields
  let td := ρ.filterMap fun (x, y) => match R.vars.lookup x, Γt.lookup y with
    | some (.TupleType _), some (.ADTType s []) => (findData D s).bind fun d => match d.ctors with
      | [(c, _)] => some (y, c, fieldsOf cs c)
      | _ => none
    | _, _ => none
  { ρ, φ, κ, σ, μ, ψ, ω := N.vars.eraseDups
    τ, τs, kd, kf, υ, uk, θs, fi, ψr := N.rapps.eraseDups, td }

/-- The link of the input with the query that `pairs` finds. -/
def Link.of (R : InputRead) (r : TermSteps) : Link := Link.ofNames R r (Link.found R r)

/-- The names that Logos reads the symbols `ss` of the session with, after the declarations of
the certificate `checked`, as the equations are read: a constructor or a selector by its position in its datatype
(`ctorName`, `fieldName`), and a constant as what Logos reads it as, in an `assume` of its
equality with itself. A symbol that Logos doesn't read is left out, as are those that nothing
declares, such as the parameters of the functions of the sources: Logos would read no name with
one of them. -/
def logosNames (checked : Checked) (ss : List String) : List (String × Id) :=
  let ofData : List (String × Id) := (allDeclarations checked).flatMap fun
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
  let declared : Std.HashSet String := Std.HashSet.ofList <|
    (allDeclarations checked).flatMap fun c => (declaredNames c).getD []
  let consts := ss.filter fun x => declared.contains x && !ofData.any (·.1 == x)
  ofData ++ (namedTerms checked consts).filterMap fun (x, t) => match back [] {} (__eo_to_smt t) with
    | .Equals (.Variable y) _ => some (x, y)
    | .Equals (.FunctionInvocation y _ []) _ => some (x, y)
    | _ => none

/-- The names `N` with the names of the query that `ρ` gives for theirs, without those that it
gives none for. -/
def Names.rename (N : Names) (ρ : List (String × Id)) : Names :=
  let r (ps : List (Id × String)) : List (Id × Id) :=
    ps.filterMap fun (a, b) => (ρ.lookup b).map (a, ·)
  ⟨r N.vars, r N.funs, r N.ctors, r N.fields, r N.apps, r N.unints, r N.rapps, N.lams, N.lfs,
    [], [], [], N.rich⟩

/-- The variables `v` that `s` reads under an assumption `(assume (not x) v)`, below that of its typing if it has one, each
with `x`: the solver names an uninterpreted function without parameters by `v`, and says by `x` that it has no value. -/
partial def failLits : Sexp → List (String × String)
  | .expr [.atom "assume", .expr [.atom "not", .atom x], .atom v]
  | .expr [.atom "assume", .expr [.atom "not", .atom x], .expr [.atom "assume", _, .atom v]] => [(v, x)]
  | .expr es => es.flatMap failLits
  | .atom _ => []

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
  let us := (varUnints input definitions).map (·.1)
  let t := unintTable certificate us symbols
  let pairsOf (name : String) : List (String × String) := rows.flatMap fun
    | .expr (.atom n :: ps) =>
      if n == name then ps.filterMap fun | .expr [.atom a, .atom b] => some (a, b) | _ => none
      else []
    | _ => []
  let names := pairsOf "names"
  let ofKind (k : String) := names.filter fun (a, _) => t.kind a == k
  -- an uninterpreted function that no definition calls is read as a variable
  let asVar (a : String) : Bool := us.contains a || t.kind a == "variable"
  -- the variables that say that an uninterpreted function without parameters has no value (`guardConstants`)
  let consts := failingConsts certificate
  let fails : List (String × String) := if consts.isEmpty then [] else
    let lits := (sectionOf certificate "templates").flatMap failLits
    consts.filterMap fun c => (((pairsOf "interpretations").lookup c).bind (List.lookup · lits)).map (failsName c, ·)
  let W : Names := {
    vars := ofKind "variable" ++ (pairsOf "interpretations").filter (asVar ·.1) ++ fails
    -- the invariant of the sort `s` is read as the function `s$inv`
    funs := (ofKind "function").map (fun (a, b) => (t.id a, b)) ++
      (pairsOf "invariants").map fun (a, b) => (t.id a ++ "$inv", b)
    ctors := (ofKind "constructor").map fun (a, b) => (t.id a, b)
    fields := (ofKind "selector").map fun (a, b) => (t.field a, b)
    apps := (pairsOf "dispatchers").map fun (a, b) =>
      (if asVar a then a else if t.kind a == "selector" then t.field a else t.id a, b)
    unints := ((pairsOf "interpretations").filter (!asVar ·.1)).map fun (a, b) => (t.id a, b) }
  -- the constructors and the fields of the datatypes that the lowering leaves as the sources
  -- write them, which the checker declares (`Lowering.Tables.absentDecls`): those of the sources
  -- that the script declares and the session doesn't name
  let src := sectionOf certificate "source-symbols"
  let st := Table.of src
  let solver := (sectionOf certificate "solver-symbols").filterMap fun
    | .expr (.atom a :: _) => some a
    | _ => none
  let declared := checked.script.flatMap fun
    | .expr [.atom "declare-datatypes", _, bodies] => atomsS bodies
    | _ => []
  let absent := (src.filterMap fun
    | .expr (.atom a :: _) => some a
    | _ => none).filter fun a => declared.contains a && !solver.contains a
  let W := { W with
    ctors := W.ctors ++ (absent.filter (st.kind · == "constructor")).map fun a => (st.id a, a)
    fields := W.fields ++ (absent.filter (st.kind · == "selector")).map fun a => (st.field a, a) }
  let session := (W.vars ++ W.funs ++ W.ctors ++ W.fields ++ W.apps ++ W.unints).map (·.2)
  some (W.rename (logosNames checked session.eraseDups))

/-- The type of a sort of the session's table of symbols: the integers, the Booleans, the
datatypes without type parameters that `ds` names (the sorts of the table, by the names of the
input), or the function values of these. -/
partial def symbolTy (ds : List (String × Id)) : Sexp → Option Ty
  | .atom "Int" => some .IntegerType
  | .atom "Bool" => some .BooleanType
  | .atom d => (ds.lookup d).map (.ADTType · [])
  | .expr (.atom "->" :: ts) => match ts.reverse with
    | res :: args => match args.reverse.mapM (symbolTy ds), symbolTy ds res with
      | some As, some B => some (.FunctionType As B)
      | _, _ => none
    | [] => none
  | _ => none

/-- The datatypes of the table of the solver's symbols, each sort with the name of the input that
the table gives it, without its quotes. -/
def symbolSorts (certificate : Sexp) : List (String × Id) :=
  (sectionOf certificate "solver-symbols").filterMap fun
    | .expr [.atom _, .atom "sort", .atom n, .atom d] =>
      if d == "Int" || d == "Bool" then none
      else some (d, n.replace "\"" "")
    | _ => none

/-- The names that Logos reads the functions with that apply function values, by the certificate's
table of the symbols of the solver. -/
def appNames (certificate : Sexp) (checked : Checked) : List (String × Id) :=
  logosNames checked ((Lowering.applicationRows certificate).filterMap fun
    | .expr [.atom f, .atom "application", _, _] => some f
    | _ => none).eraseDups

/-- The functions that the certificate states apply function values (its `application`
solver-symbols), with the types of these function values, as Logos reads their names
(`logosNames`). A function whose type the table doesn't give as one of the input (`InputRead.sortTy`)
or of `symbolTy` is left out. -/
def readApps (certificate : Sexp) (checked : Checked) (R : InputRead) : List (Id × Ty) :=
  let ds := symbolSorts certificate
  let apps := (Lowering.applicationRows certificate).filterMap fun
    | .expr [.atom f, .atom "application", _, ty] => match (R.sortTy ty).orElse fun _ => symbolTy ds ty with
      | some T@(.FunctionType _ _) => some (f, T)
      | _ => none
    | _ => none
  let names := appNames certificate checked
  apps.filterMap fun (f, T) => (names.lookup f).map (·, T)

/-- The instances of the functions with type parameters that the certificate's table of the symbols of
the solver states, each with its type arguments (`InputRead.sortTy`) and with the name that Logos
reads its function with (`logosNames`). The sorts of the functions of Logos don't give those at
types of function values, whose codes are integers. -/
def readInsts (certificate : Sexp) (checked : Checked) (R : InputRead) : List (Id × List Ty × Id) :=
  let rows := (sectionOf certificate "solver-symbols").filterMap fun
    -- a description of each type argument, and then these
    | .expr (.atom g :: .atom "function" :: .atom f :: ds) => match ds.getLast? with
      | some (.expr Ts@(_ :: _)) => (Ts.mapM R.sortTy).map (g, f.replace "\"" "", ·)
      | _ => none
    | _ => none
  if rows.isEmpty then [] else
  let names := logosNames checked (rows.map (·.1)).eraseDups
  rows.filterMap fun (g, f, θ) => (names.lookup g).bind fun g' => match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ _ _ _) => if tps.length == θ.length then some (f, θ, g') else none
    | _ => none

/-- The witnesses that the certificate gives of the parameters of the quantifiers of the input,
with the variables of the query that witness them. A source abstracts a quantifier to the
literal of its instances, whose meaning its `where` gives: the quantifier, with the parameters
of the input. The source of a counterexample instance's template defines the literal, `(= l e)`,
with the parameters of its template after the first in place of those of the quantifier, in
order, and the `Instance` rule of kind `counterexample` binds them to variables of the query, which
Logos reads as `logosNames` gives. The link is a guess, which the checks refute if it is wrong
(`no_input_solution_rules`), so that nothing here is trusted. -/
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
    | .expr (.atom "Instance" :: .expr (.atom "args" :: .expr (.atom "counterexample" :: _) :: _) ::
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
    (F : Names := Link.found R r) (bare : Bool := false) : Link :=
  Link.ofNames R r { W with
    vars := W.vars ++ F.vars
    apps := W.apps ++ F.apps.filter fun (x, _) => W.apps.all (·.1 != x)
    rapps := W.rapps ++ F.rapps.filter fun (x, _) => W.rapps.all (·.1 != x)
    unints := W.unints ++ F.unints.filter fun (x, c) => W.unints.all (·.1 != x) ||
      -- the other instances of one without parameters
      F.uinsts.any fun (f, tps, c', g) => f == x && c' == c && g == "" && !tps.isEmpty
    finsts := F.finsts
    uinsts := F.uinsts
    cinsts := F.cinsts
    rich := F.rich } bare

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

/-- The sorts of the input, of their type arguments, that `μ` matches with datatypes of Logos, other
than those of `exPairs`. -/
def Link.sortPairs (L : Link) : List (Id × List Ty × Id) :=
  L.μ.filterMap fun
    | (.ADTType s Ts, s') => if argTys Ts && !L.exPairs.contains s' then some (s, Ts, s') else none
    | _ => none

/-- The type arguments of the instance `i` of a sort of the input, where they are of no type
parameters but those of the input that `τ` has a wrapper for, or
else these without their contracts, where those are, or none. -/
def Link.sortTargs (L : Link) (i : Id) : List Ty :=
  let ok := boundTys (Inox.Lowered.absTys (L.τ.map (·.1)))
  match L.insts.lookup i with
  | some (_, Ts) => if ok Ts then Ts else if ok (erase_all Ts) then erase_all Ts else []
  | none => []

/-- The type arguments, without their refinements, of the values of the instance `i` of a sort of
the input: none for a sort without type parameters. -/
def Link.instTargs (L : Link) (R : InputRead) (i : Id) : List Ty :=
  match lookup_sort R.sorts (L.srt i) with
  | .Ok (.Sort _ tps _ _) => if tps.isEmpty then [] else erase_all (L.sortTargs i)
  | _ => []

/-- The instance `i` of a sort of the input has fields whose kinds are those of their types (`kA`): the
link lowers its values along these types, and matches it with no datatype of Logos otherwise. -/
def Link.rich (L : Link) (i : Id) : Bool :=
  ((L.kd ++ L.kf).any fun (s, tps) => richIn L.μ s tps && L.nm s (erase_all tps) == i) &&
    L.μ.all fun p => match p.1 with
      | .ADTType s tps => L.nm s (erase_all tps) != i
      | _ => true

/-- The instances of the sorts of the input that the link matches with datatypes of Logos. -/
def Link.ins (L : Link) (R : InputRead) : Insts where
  name := L.nm
  sort := L.srt
  targs := L.instTargs R
  richId := L.rich
  eqTyped i := eqCovB (.Program R.funs R.ctors R.sorts [] R.funEq
    (if R.total then .TotalFunctions else .PartialFunctions))
    (.ADTType (L.srt i) (L.instTargs R i))

/-- The sort of the instance `i` among `l`. -/
def srtIn (l : List (Id × Id × List Ty)) (i : Id) : Id :=
  match l.lookup i with
  | some (s, _) => s
  | none => i

/-- `Link.sortTargs`, given the instances `l` of the link. -/
def Link.sortTargsIn (L : Link) (l : List (Id × Id × List Ty)) (i : Id) : List Ty :=
  let ok := boundTys (Inox.Lowered.absTys (L.τ.map (·.1)))
  match l.lookup i with
  | some (_, Ts) => if ok Ts then Ts else if ok (erase_all Ts) then erase_all Ts else []
  | none => []

/-- `Link.instTargs`, which reads the instances of the link once. -/
def Link.instTargsOnce (L : Link) (R : InputRead) (i : Id) : List Ty :=
  let l := L.insts
  match lookup_sort R.sorts (srtIn l i) with
  | .Ok (.Sort _ tps _ _) => if tps.isEmpty then [] else erase_all (L.sortTargsIn l i)
  | _ => []

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.instTargs_eq_once : @Link.instTargs = @Link.instTargsOnce := rfl

/-- `Link.ins`, which reads the instances of the link once and not at each question. -/
def Link.insOnce (L : Link) (R : InputRead) : Insts :=
  let l := L.insts
  let nm := instName l
  let targs : Id → List Ty := fun i => match lookup_sort R.sorts (srtIn l i) with
    | .Ok (.Sort _ tps _ _) => if tps.isEmpty then [] else erase_all (L.sortTargsIn l i)
    | _ => []
  { name := nm
    sort := srtIn l
    targs
    richId := fun i => ((L.kd ++ L.kf).any fun (s, tps) => richIn L.μ s tps && nm s (erase_all tps) == i) &&
      L.μ.all fun p => match p.1 with
        | .ADTType s tps => nm s (erase_all tps) != i
        | _ => true
    eqTyped := fun i => eqCovB (.Program R.funs R.ctors R.sorts [] R.funEq
      (if R.total then .TotalFunctions else .PartialFunctions)) (.ADTType (srtIn l i) (targs i)) }

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.ins_eq_once : @Link.ins = @Link.insOnce := rfl

/-- The type parameters of the sort of the instance `i` with its type arguments (`instTargs`). -/
def Link.instSub (L : Link) (R : InputRead) (i : Id) : List (Id × Ty) :=
  match lookup_sort R.sorts (L.srt i) with
  | .Ok (.Sort _ tps _ _) => tps.zip (L.instTargs R i)
  | _ => []

/-- The fields `fs` of a constructor of the sort of the instance `i`, at its type arguments,
without their refinements. -/
def Link.instFields (L : Link) (R : InputRead) (i : Id) (fs : List Param) : List Param :=
  match lookup_sort R.sorts (L.srt i) with
  | .Ok (.Sort _ tps _ _) => Inox.Simplified.substParams (tps.zip (erase_all (L.sortTargs i))) fs
  | _ => fs

/-- `Link.instFields`, which reads the instances of the link once. -/
def Link.instFieldsOnce (L : Link) (R : InputRead) (i : Id) (fs : List Param) : List Param :=
  let l := L.insts
  match lookup_sort R.sorts (srtIn l i) with
  | .Ok (.Sort _ tps _ _) => Inox.Simplified.substParams (tps.zip (erase_all (L.sortTargsIn l i))) fs
  | _ => fs

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.instFields_eq_once : @Link.instFields = @Link.instFieldsOnce := rfl

/-- The type of function values `T` of a field of the sort of the instance `i`, at its type
arguments. -/
def Link.instArrow (L : Link) (R : InputRead) (i : Id) (T : Ty) : Ty :=
  match lookup_sort R.sorts (L.srt i) with
  | .Ok (.Sort _ tps _ _) => arrowAt (tps.zip (erase_all (L.sortTargs i))) T
  | _ => T

/-- The name that `ψ` has the field `f` of the values of the instance `i` by: that of the field for
the instance named as its sort. -/
def Link.fieldKey (L : Link) (i f : Id) : Id := if L.srt i == i then f else f ++ "@" ++ i

/-- The type of the field of function values that `ψ` has by the name `x`, at the type arguments of
its instance (`fieldKey`), where `x` is not a variable or an uninterpreted function. -/
def Link.fieldFnTy (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  if (R.fvTy x).isSome then none else
  (L.instIds R).findSome? fun i => R.ctors.findSome? fun
    | .Constructor _ s fs => if s != L.srt i then none else
      (fs.find? fun p => L.fieldKey i (paramName p) == x).bind fun
        | .Param _ T => if isFnTy (L.instArrow R i T) then some (fnFieldTy (L.instArrow R i T))
          else none

/-- `Link.fieldFnTy`, which reads the instances of the link once. -/
def Link.fieldFnTyOnce (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  if (R.fvTy x).isSome then none else
  let l := L.insts
  (L.instIds R).findSome? fun i =>
    let s0 := srtIn l i
    R.ctors.findSome? fun
    | .Constructor _ s fs => if s != s0 then none else
      (fs.find? fun p => (if s0 == i then paramName p else paramName p ++ "@" ++ i) == x).bind fun
        | .Param _ T => if isFnTy (L.instArrow R i T) then some (fnFieldTy (L.instArrow R i T))
          else none

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.fieldFnTy_eq_once : @Link.fieldFnTy = @Link.fieldFnTyOnce := rfl

/-- The type of the instance `f` of an uninterpreted function with type parameters, without the
refinements and the dependency of its result. -/
def Link.unintAtTy (L : Link) (R : InputRead) (f : Id) : Option Ty :=
  match L.θs.lookup f, R.unintTys.find? (·.1 == L.fn f) with
  | some θ, some (_, tps, T) => some (plainTy (tyAt (tps.zip θ) T))
  | _, _ => none

/-- The type arguments of the instance `h` of an uninterpreted function: none where `h` names no
instance. -/
def Link.unintTargs (L : Link) (h : Id) : List Ty := (L.θs.lookup h).getD []

/-- The type of the uninterpreted function that `h` names, at the type arguments of the instance
(`tyAt`), with its refinements. -/
def Link.unintTyOf (L : Link) (R : InputRead) (h : Id) : Option Ty :=
  match R.unintTys.find? (·.1 == L.fn h) with
  | some (_, tps, T) =>
    if tps.length == (L.unintTargs h).length then some (tyAt (tps.zip (L.unintTargs h)) T) else none
  | none => none

theorem unintTyOf_spec {L : Link} {R : InputRead} {h : Id} {T : Ty}
    (ht : L.unintTyOf R h = some T) : ∃ tps T0, (L.fn h, tps, T0) ∈ R.unintTys ∧
      R.unintTys.find? (·.1 == L.fn h) = some (L.fn h, tps, T0) ∧
      tps.length = (L.unintTargs h).length ∧ T = tyAt (tps.zip (L.unintTargs h)) T0 := by
  unfold Link.unintTyOf at ht
  split at ht
  · next f tps T0 hf =>
    split at ht
    · next hl =>
      have he : f = L.fn h := by simpa using List.find?_some hf
      subst he
      cases ht
      exact ⟨tps, T0, List.mem_of_find?_eq_some hf, hf, by simpa using hl, rfl⟩
    · cases ht
  · cases ht

/-- The name that the calls of the uninterpreted function `f` at the type arguments `θ` are lowered
by: the function itself, without type arguments, or its instance. -/
def Link.ukey (L : Link) (f : Id) (θ : List Ty) : Option Id :=
  if θ.isEmpty && L.plainFn f then some f else L.fkey f θ

theorem ukey_spec {L : Link} {f h : Id} {θ : List Ty} (hk : L.ukey f θ = some h) :
    L.fn h = f ∧ L.unintTargs h = θ := by
  unfold Link.ukey at hk
  split at hk
  · next hp =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
    cases hk
    obtain ⟨h1, h2⟩ := plainFn_spec hp.2
    exact ⟨h1, by rw [Link.unintTargs, h2, hp.1]; rfl⟩
  · obtain ⟨h1, h2⟩ := fkey_spec hk
    exact ⟨h1, by rw [Link.unintTargs, h2]; rfl⟩

theorem ukey_plain {L : Link} {f : Id} (h : L.plainFn f = true) : L.ukey f [] = some f := by
  simp [Link.ukey, h]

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

/-- The quantifiers of a proposition, and the calls of functions, that may fail where it holds
(`some true`), fails (`some false`), or has either truth value (`none`): `propQs` without those that
hold there, whose parameters have no witnesses. -/
def failQs : Nat → Option Bool → Expr → List Expr
  | 0, _, _ => []
  | n + 1, p, e => match e with
    | .Forall _ _ | .FunctionInvocation _ _ _ => if p = some true then [] else [e]
    | .PropNot a | .Not a => failQs n (p.map (!·)) a
    | .PropAnd es => es.flatMap (failQs n (if p = some true then p else none))
    | .PropOr es => es.flatMap (failQs n (if p = some false then p else none))
    | .PropImplies a b => if p = some false then failQs n (some true) a ++ failQs n p b
      else failQs n none a ++ failQs n none b
    | .PropEquals a b => failQs n none a ++ failQs n none b
    | .PropIf c a b => failQs n none c ++ failQs n p a ++ failQs n p b
    | .PropAssume _ a | .Assume _ a => failQs n p a
    | _ => []

/-- Removes `x` from `σ`, failing if any remaining substituted expression has `x` free (which would
be captured under a binder for `x`). -/
def dropBind (x : Id) (σ : List (Id × Expr)) : Option (List (Id × Expr)) :=
  let σ' := σ.filter fun p => p.1 != x
  if σ'.any fun p => occurs_free x p.2 then none else some σ'

mutual
/-- Simultaneous capture-avoiding substitution of expressions for free variables in `e` and its
embedded types (returning `none` if a binder would capture a free variable of a substituted term). -/
def substExE (σ : List (Id × Expr)) : Expr → Option Expr
  | .Assume x0 x1 => do
    let a ← substExE σ x0
    let b ← substExE σ x1
    some (.Assume a b)
  | .Variable x0 => some ((σ.lookup x0).getD (.Variable x0))
  | .Let x0 x1 x2 => do
    let a ← substExE σ x1
    let σ' ← dropBind x0 σ
    let b ← substExE σ' x2
    some (.Let x0 a b)
  | .Application x0 x1 => do
    let f ← substExE σ x0
    let es ← substExEs σ x1
    some (.Application f es)
  | .Lambda x0 x1 => do
    let (ps, σ') ← substExPs σ x0
    let b ← substExE σ' x1
    some (.Lambda ps b)
  | .Forall x0 x1 => do
    let (ps, σ') ← substExPs σ x0
    let b ← substExE σ' x1
    some (.Forall ps b)
  | .UninterpretedCall x0 x1 x2 => do
    let ts ← substExTs σ x1
    let es ← substExEs σ x2
    some (.UninterpretedCall x0 ts es)
  | .Error => some .Error
  | .FunctionInvocation x0 x1 x2 => do
    let ts ← substExTs σ x1
    let es ← substExEs σ x2
    some (.FunctionInvocation x0 ts es)
  | .IfExpr x0 x1 x2 => do
    let c ← substExE σ x0
    let a ← substExE σ x1
    let b ← substExE σ x2
    some (.IfExpr c a b)
  | .CharLiteral x0 => some (.CharLiteral x0)
  | .BVLiteral x0 x1 x2 => some (.BVLiteral x0 x1 x2)
  | .IntegerLiteral x0 => some (.IntegerLiteral x0)
  | .FractionLiteral x0 x1 => some (.FractionLiteral x0 x1)
  | .FPLiteral x0 x1 x2 => some (.FPLiteral x0 x1 x2)
  | .BooleanLiteral x0 => some (.BooleanLiteral x0)
  | .StringLiteral x0 => some (.StringLiteral x0)
  | .UnitLiteral => some .UnitLiteral
  | .RoundNearestTiesToEven => some .RoundNearestTiesToEven
  | .RoundNearestTiesToAway => some .RoundNearestTiesToAway
  | .RoundTowardPositive => some .RoundTowardPositive
  | .RoundTowardNegative => some .RoundTowardNegative
  | .RoundTowardZero => some .RoundTowardZero
  | .ADT x0 x1 x2 => do
    let ts ← substExTs σ x1
    let es ← substExEs σ x2
    some (.ADT x0 ts es)
  | .IsConstructor x0 x1 => (substExE σ x0).map (.IsConstructor · x1)
  | .ADTSelector x0 x1 => (substExE σ x0).map (.ADTSelector · x1)
  | .Equals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Equals a b)
  | .And x0 => (substExEs σ x0).map .And
  | .Or x0 => (substExEs σ x0).map .Or
  | .Implies x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Implies a b)
  | .Not x0 => (substExE σ x0).map .Not
  | .StringConcat x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.StringConcat a b)
  | .SubString x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.SubString a b c)
  | .StringLength x0 => (substExE σ x0).map .StringLength
  | .Plus x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Plus a b)
  | .Minus x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Minus a b)
  | .UMinus x0 => (substExE σ x0).map .UMinus
  | .Times x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Times a b)
  | .Division x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Division a b)
  | .Remainder x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Remainder a b)
  | .Modulo x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Modulo a b)
  | .LessThan x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.LessThan a b)
  | .GreaterThan x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.GreaterThan a b)
  | .LessEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.LessEquals a b)
  | .GreaterEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.GreaterEquals a b)
  | .BVNot x0 => (substExE σ x0).map .BVNot
  | .BVAnd x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BVAnd a b)
  | .BVOr x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BVOr a b)
  | .BVXor x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BVXor a b)
  | .BVShiftLeft x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BVShiftLeft a b)
  | .BVAShiftRight x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BVAShiftRight a b)
  | .BVLShiftRight x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BVLShiftRight a b)
  | .BVNarrowingCast x0 x1 => (substExE σ x0).map (.BVNarrowingCast · x1)
  | .BVWideningCast x0 x1 => (substExE σ x0).map (.BVWideningCast · x1)
  | .BVUnsignedToSigned x0 => (substExE σ x0).map .BVUnsignedToSigned
  | .BVSignedToUnsigned x0 => (substExE σ x0).map .BVSignedToUnsigned
  | .BVToInt x0 => (substExE σ x0).map .BVToInt
  | .IntToBV x0 x1 x2 => (substExE σ x2).map (.IntToBV x0 x1)
  | .FPEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPEquals a b)
  | .FPAdd x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.FPAdd a b c)
  | .FPSub x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.FPSub a b c)
  | .FPUMinus x0 => (substExE σ x0).map .FPUMinus
  | .FPFMA x0 x1 x2 x3 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; let d ← substExE σ x3
    some (.FPFMA a b c d)
  | .FPMul x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.FPMul a b c)
  | .FPDiv x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.FPDiv a b c)
  | .FPAbs x0 => (substExE σ x0).map .FPAbs
  | .FPMax x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPMax a b)
  | .FPMin x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPMin a b)
  | .FPRound x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPRound a b)
  | .Sqrt x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.Sqrt a b)
  | .FPCast x0 x1 x2 x3 => do
    let a ← substExE σ x2; let b ← substExE σ x3; some (.FPCast x0 x1 a b)
  | .FPFromBinary x0 x1 x2 => (substExE σ x2).map (.FPFromBinary x0 x1)
  | .FPToBV x0 x1 x2 x3 => do
    let a ← substExE σ x2; let b ← substExE σ x3; some (.FPToBV x0 x1 a b)
  | .FPToReal x0 => (substExE σ x0).map .FPToReal
  | .FPLessThan x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPLessThan a b)
  | .FPGreaterThan x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPGreaterThan a b)
  | .FPLessEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPLessEquals a b)
  | .FPGreaterEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.FPGreaterEquals a b)
  | .FPIsZero x0 => (substExE σ x0).map .FPIsZero
  | .FPIsInfinite x0 => (substExE σ x0).map .FPIsInfinite
  | .FPIsNaN x0 => (substExE σ x0).map .FPIsNaN
  | .FPIsNegative x0 => (substExE σ x0).map .FPIsNegative
  | .FPIsPositive x0 => (substExE σ x0).map .FPIsPositive
  | .FPIsNormal x0 => (substExE σ x0).map .FPIsNormal
  | .FPIsSubnormal x0 => (substExE σ x0).map .FPIsSubnormal
  | .Tuple x0 => (substExEs σ x0).map .Tuple
  | .TupleSelect x0 x1 => (substExE σ x0).map (.TupleSelect · x1)
  | .FiniteSet x0 x1 => do let es ← substExEs σ x0; let t ← substExT σ x1; some (.FiniteSet es t)
  | .SetAdd x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.SetAdd a b)
  | .ElementOfSet x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.ElementOfSet a b)
  | .SubsetOf x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.SubsetOf a b)
  | .SetIntersection x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.SetIntersection a b)
  | .SetUnion x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.SetUnion a b)
  | .SetDifference x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.SetDifference a b)
  | .FiniteBag x0 x1 => do let es ← substExPairs σ x0; let t ← substExT σ x1; some (.FiniteBag es t)
  | .BagAdd x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BagAdd a b)
  | .MultiplicityInBag x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.MultiplicityInBag a b)
  | .BagIntersection x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BagIntersection a b)
  | .BagUnion x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BagUnion a b)
  | .BagDifference x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.BagDifference a b)
  | .FiniteMap x0 x1 x2 x3 => do
    let es ← substExPairs σ x0; let d ← substExE σ x1; let t ← substExT σ x2; let u ← substExT σ x3
    some (.FiniteMap es d t u)
  | .MapApply x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.MapApply a b)
  | .MapUpdated x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.MapUpdated a b c)
  | .MapMerge x0 x1 x2 => do
    let a ← substExE σ x0; let b ← substExE σ x1; let c ← substExE σ x2; some (.MapMerge a b c)
  | .PropAnd x0 => (substExEs σ x0).map .PropAnd
  | .PropOr x0 => (substExEs σ x0).map .PropOr
  | .PropImplies x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.PropImplies a b)
  | .PropNot x0 => (substExE σ x0).map .PropNot
  | .PropEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.PropEquals a b)
  | .PropIf x0 x1 x2 => do
    let c ← substExE σ x0; let a ← substExE σ x1; let b ← substExE σ x2; some (.PropIf c a b)
  | .PropAssume x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.PropAssume a b)
  | .ExtEquals x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.ExtEquals a b)
  | .ExtElementOfSet x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.ExtElementOfSet a b)
  | .ExtSubsetOf x0 x1 => do let a ← substExE σ x0; let b ← substExE σ x1; some (.ExtSubsetOf a b)
/-- `substExE` of each expression. -/
def substExEs (σ : List (Id × Expr)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do let e' ← substExE σ e; let es' ← substExEs σ es; some (e' :: es')
/-- `substExE` of each key/value expression pair. -/
def substExPairs (σ : List (Id × Expr)) : List ExprPair → Option (List ExprPair)
  | [] => some []
  | .ExprPair a b :: es => do
    let a' ← substExE σ a; let b' ← substExE σ b; let es' ← substExPairs σ es
    some (.ExprPair a' b' :: es')
/-- `substExE` in a dependent parameter list, returning the narrowed substitution. -/
def substExPs (σ : List (Id × Expr)) : List Param → Option (List Param × List (Id × Expr))
  | [] => some ([], σ)
  | .Param x t :: ps => do
    let t' ← substExT σ t
    let σ' ← dropBind x σ
    let (ps', σ'') ← substExPs σ' ps
    some (.Param x t' :: ps', σ'')
/-- `substExE` in the refinements and dependent types inside `T`. -/
def substExT (σ : List (Id × Expr)) : Ty → Option Ty
  | .TypeParameter x => some (.TypeParameter x)
  | .TupleType ts => (substExTs σ ts).map .TupleType
  | .SetType t => (substExT σ t).map .SetType
  | .BagType t => (substExT σ t).map .BagType
  | .MapType a b => do let a' ← substExT σ a; let b' ← substExT σ b; some (.MapType a' b')
  | .FunctionType ts t => do let ts' ← substExTs σ ts; let t' ← substExT σ t; some (.FunctionType ts' t')
  | .ADTType s ts => (substExTs σ ts).map (.ADTType s)
  | .RefinementType x b p => do
    let b' ← substExT σ b; let σ' ← dropBind x σ; let p' ← substExE σ' p; some (.RefinementType x b' p')
  | .PiType ps t => do let (ps', σ') ← substExPs σ ps; let t' ← substExT σ' t; some (.PiType ps' t')
  | .SigmaType ps t => do let (ps', σ') ← substExPs σ ps; let t' ← substExT σ' t; some (.SigmaType ps' t')
  | .IntegerType => some .IntegerType
  | .BooleanType => some .BooleanType
  | .UnitType => some .UnitType
  | .CharType => some .CharType
  | .RealType => some .RealType
  | .StringType => some .StringType
  | .BVType s w => some (.BVType s w)
  | .FPType e s => some (.FPType e s)
  | .RoundingModeType => some .RoundingModeType
  | .PropType => some .PropType
/-- `substExT` of each type. -/
def substExTs (σ : List (Id × Expr)) : List Ty → Option (List Ty)
  | [] => some []
  | t :: ts => do let t' ← substExT σ t; let ts' ← substExTs σ ts; some (t' :: ts')
end

/-- `substExE` with a fast path when `σ` is empty. -/
def substExOpt (σ : List (Id × Expr)) (e : Expr) : Option Expr :=
  if σ.isEmpty then some e else substExE σ e

/-- The quantifiers `e` and `f` have a parameter in common, or are calls of one function, so that
the variables of the query that witness the parameters of one witness those of the other. -/
def sharesWits : Expr → Expr → Bool
  | .Forall ps _, .Forall qs _ => (param_ids ps).any (param_ids qs).contains
  | .FunctionInvocation f _ _, .FunctionInvocation g _ _ => f == g
  | _, _ => false

/-- The quantifier parameter ids that `witKeys` extracts from `e`. -/
def negParamIds : Expr → List Id
  | .Forall ps body => param_ids ps ++ negParamIds body
  | .Not (.Not e) => negParamIds e
  | .PropImplies _ r => negParamIds r
  | .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => negParamIds p
  | .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => negParamIds p
  | _ => []

/-- The quantifier parameter ids that `witKeysC fns` extracts from `e`. -/
def exParamIds (fns : List FunDef) : Expr → List Id
  | .FunctionInvocation f _ _ => match lookup_fun fns f with
    | .Ok (.FunDef _ _ _ _ _ body) => negParamIds body
    | _ => []
  | e => negParamIds e

/-- Whether `e` and `f` share any quantifier witness parameter (including inside called bodies). -/
@[irreducible] def sharesCallWits (fns : List FunDef) (e f : Expr) : Bool :=
  sharesWits e f || (exParamIds fns e).any (exParamIds fns f).contains

/-- The quantifiers of `X`, and those of `es` whose witnesses are of no quantifier before them. -/
def addQuants (X es : List Expr) : List Expr :=
  X ++ es.foldl (fun acc e => if (X ++ acc).any (sharesWits e) then acc else acc ++ [e]) []

/-- The quantifiers of `X`, and those of `es` whose witness parameters do not overlap any already
in `X` or earlier in `es` (including inside called function bodies). -/
def addCallQuants (fns : List FunDef) (X es : List Expr) : List Expr :=
  X ++ es.foldl (fun acc e => if (X ++ acc).any (sharesCallWits fns e) then acc else acc ++ [e]) []

/-- Existential (negated universal) quantifiers appearing in the bodies of functions called from `e`,
instantiated at their call arguments and type arguments (for all types, capture-avoiding). `d` bounds
call unfolding depth (with `seen` blocking cycles) and `n` bounds expression traversal per body. -/
def callExs (fns : List FunDef) (d n : Nat) (seen : List Id) (σ : List (Id × Expr))
    (p : Option Bool) (e : Expr) : List Expr :=
  match n with
  | 0 => []
  | n' + 1 => match e with
    | .Forall ps b =>
      if p = some true then []
      else match substExOpt σ (.Forall ps b) with
        | some e' => [e']
        | none => []
    | .FunctionInvocation f tps es =>
      let fromArgs := es.flatMap (callExs fns d n' seen σ none)
      let fromBody := match d with
        | 0 => []
        | d' + 1 =>
          if seen.contains f then []
          else match lookup_fun fns f with
            | .Ok (.FunDef _ tparams ps _ _ body) =>
              if tparams.length == tps.length && ps.length == es.length then
                match es.mapM (substExOpt σ) with
                | some args =>
                  let bodyT := if tparams.isEmpty then body
                    else Inox.TypeSubst.esubst (fun x => (tparams.zip tps).lookup x) body
                  callExs fns d' 1000 (f :: seen) (ps.zip args) p bodyT
                | none => []
              else []
            | _ => []
      fromArgs ++ fromBody
    | .PropNot a | .Not a => callExs fns d n' seen σ (p.map (!·)) a
    | .And es | .PropAnd es =>
      let p' := if p = some true then some true else none
      es.flatMap (callExs fns d n' seen σ p')
    | .Or es | .PropOr es =>
      let p' := if p = some false then some false else none
      es.flatMap (callExs fns d n' seen σ p')
    | .Implies a b | .PropImplies a b =>
      if p = some false then callExs fns d n' seen σ (some true) a ++ callExs fns d n' seen σ (some false) b
      else callExs fns d n' seen σ none a ++ callExs fns d n' seen σ none b
    | .PropEquals a b | .Equals a b | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b
    | .StringConcat a b | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b
    | .Modulo a b | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
    | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b | .FPEquals a b | .FPMax a b | .FPMin a b | .FPRound a b
    | .Sqrt a b | .FPCast _ _ a b | .FPToBV _ _ a b | .FPLessThan a b | .FPGreaterThan a b
    | .FPLessEquals a b | .FPGreaterEquals a b | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
    | .SetIntersection a b | .SetUnion a b | .SetDifference a b | .BagAdd a b | .MultiplicityInBag a b
    | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
      callExs fns d n' seen σ none a ++ callExs fns d n' seen σ none b
    | .IfExpr c a b | .PropIf c a b =>
      callExs fns d n' seen σ none c ++ callExs fns d n' seen σ p a ++ callExs fns d n' seen σ p b
    | .Assume g a | .PropAssume g a =>
      callExs fns d n' seen σ (some true) g ++ callExs fns d n' seen σ p a
    | .Let x a b =>
      let fromA := callExs fns d n' seen σ none a
      let rest := σ.filter (fun q => q.1 != x)
      let σ' := if σ.length < 32 then
          match substExOpt σ a with
          | some a' => (x, a') :: rest
          | none => rest
        else rest
      fromA ++ callExs fns d n' seen σ' p b
    | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
    | .MapUpdated a b c | .MapMerge a b c =>
      callExs fns d n' seen σ none a ++ callExs fns d n' seen σ none b ++ callExs fns d n' seen σ none c
    | .FPFMA a b c e0 =>
      callExs fns d n' seen σ none a ++ callExs fns d n' seen σ none b ++
        callExs fns d n' seen σ none c ++ callExs fns d n' seen σ none e0
    | .Application f es =>
      callExs fns d n' seen σ none f ++ es.flatMap (callExs fns d n' seen σ none)
    | .UninterpretedCall _ _ es | .ADT _ _ es | .Tuple es | .FiniteSet es _ =>
      es.flatMap (callExs fns d n' seen σ none)
    | .FiniteBag es _ =>
      es.flatMap fun | .ExprPair a b => callExs fns d n' seen σ none a ++ callExs fns d n' seen σ none b
    | .FiniteMap es df _ _ =>
      es.flatMap (fun | .ExprPair a b => callExs fns d n' seen σ none a ++ callExs fns d n' seen σ none b) ++
        callExs fns d n' seen σ none df
    | .IsConstructor a _ | .ADTSelector a _ | .StringLength a | .UMinus a | .BVNot a
    | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVUnsignedToSigned a | .BVSignedToUnsigned a
    | .BVToInt a | .IntToBV _ _ a | .FPUMinus a | .FPAbs a | .FPFromBinary _ _ a | .FPToReal a
    | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a | .FPIsPositive a
    | .FPIsNormal a | .FPIsSubnormal a | .TupleSelect a _ =>
      callExs fns d n' seen σ none a
    | .Lambda _ _ | .Variable _ | .Error | .CharLiteral _ | .BVLiteral _ _ _ | .IntegerLiteral _
    | .FractionLiteral _ _ | .FPLiteral _ _ _ | .BooleanLiteral _ | .StringLiteral _ | .UnitLiteral
    | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
    | .RoundTowardNegative | .RoundTowardZero => []
termination_by (d, n)

/-- `Link.exs` factored over the fields it reads (`funs` and `final`) and marked irreducible so
definitional equality under `{ R with interps := is }` finishes without unfolding `callExs`. -/
@[irreducible] def Link.exsOf (funs : List FunDef) (final : List Expr) : List Expr :=
  addCallQuants funs
    (addQuants (final.flatMap (topEx 1000))
      ((final.filter Inox.PropRead.isPropE).flatMap (failQs 1000 (some true))))
    (final.flatMap (callExs funs 16 1000 [] [] (some true)))

/-- The quantifiers of the constraints of the input that may fail: those whose negations
`holdsCheck` may find, the others of its propositions that may fail (`failQs`), which the query
may have a variable for the truth of, and the existentials in the bodies of predicates called by
the constraints instantiated at their call arguments (`callExs`). -/
def Link.exs (R : InputRead) : List Expr :=
  Link.exsOf R.funs R.final

/-- The quantifiers that `topEx` finds in a constraint are among those of the constraints. -/
theorem mem_exs {R : InputRead} {q e : Expr} (hq : q ∈ R.final) (he : e ∈ topEx 1000 q) :
    e ∈ Link.exs R := by
  unfold Link.exs Link.exsOf addCallQuants addQuants
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, he⟩))

/-- The type, without its refinements, of the parameter `x` of a function type of a quantifier of
one parameter whose negation may hold: its witness is a function value that the input applies. -/
def InputRead.witFnTy (R : InputRead) (x : Id) : Option Ty :=
  (Link.exs R).findSome? fun e => match e with
    | .Forall [.Param x' T] _ => if x' == x && isFunArrow (plainTy T) then some (plainTy T) else none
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
without refinements (`fnTyGraph`): the functions of `ψ`, and then those of `wa`, that are no
graphs of typed function variables (`fnT`), at the type of their function values. A function value
passed as an argument of a type of these is the code of a closure that they apply (`.code`). -/
def Link.cg (L : Link) (R : InputRead) : List (Ty × Id) :=
  (L.ψ.map Prod.snd ++ L.wa.map Prod.fst).filterMap fun g => if (L.fnT.lookup g).isSome then none else
    match L.appTy R g with
    | some (.FunctionType Ts U) => some (erase (.FunctionType Ts U), g)
    | _ => none

/-- The values of the type `T` that the lowering gives the kind `k` are applied by a dispatcher of
the codes of the function values of `T`, where the link has one (`cg`): the typing symbol of `T`
holds of the codes of the function values of `T` at that type only (`Link.fnCodes`). -/
def Link.fnKindOk (L : Link) (R : InputRead) (T : Ty) (k : LK) : Bool :=
  (fnTyGraph (L.cg R) T).isNone || match k with
    | .code g | .fn g _ => (L.appTy R g).any fun T' => tyEq 100 (erase T') (erase T)
    | _ => false

/-- The dispatcher of the codes of the function values of a variable `x` that the lambda `c` captures:
the one that `ψ` gives a function variable of the input, or, for a variable of a function type that
`Link.lt` gives, such as a parameter of the function whose body has the lambda, the graph of the
function values of its type. -/
def Link.capG (L : Link) (R : InputRead) (c x : Id) : Option Id :=
  match L.ψ.lookup x with
  | some g => some g
  | none => match L.lt.lookup (c, x) with
    | some (.FunctionType As B) => fnTyGraph (L.cg R) (.FunctionType As B)
    | _ => none

theorem Link.capG_some {L : Link} {R : InputRead} {c x g : Id} (h : L.ψ.lookup x = some g) :
    L.capG R c x = some g := by simp only [Link.capG, h]

/-- `ψ` reads no variable as a code that `capG` doesn't. -/
theorem Link.capG_none {L : Link} {R : InputRead} {c x : Id} (h : L.capG R c x = none) :
    L.ψ.lookup x = none := by
  cases hψ : L.ψ.lookup x with
  | none => rfl
  | some g => rw [Link.capG_some hψ] at h; cases h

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
  obtain ⟨g, -, hq⟩ := List.mem_filterMap.mp hm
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

/-- The function of `cg` that applies the function values of the type `T`, by its type without
refinements (`fnTyGraph`): where the functions of `cg` are total, one of a type that gives their
termination (`totalFnTy`), unless `cg` says that they needn't terminate. -/
def witGraph (cg : List (Ty × Id × Bool)) (T : Ty) : Option Id :=
  (cg.find? fun p => Inox.Lowered.tyEq 100 p.1 (erase T) && (!p.2.2 || totalFnTy (fun _ => false) T)).map (·.2.1)

/-- The functions of `wa`, and then those of `ψ` that are no graphs of typed function variables, at
the types without refinements of the function values that they apply (`witGraph`), with whether
functions are total and need values at all arguments of the erasure of the type
(`InputRead.loose`): a witness of a parameter of a quantifier of a type of these is the code of a closure that they apply (`.code`). -/
def Link.wg (L : Link) (R : InputRead) : List (Ty × Id × Bool) :=
  let gs := L.wa.map Prod.fst ++ (L.ψ.map Prod.snd).filter fun g => (L.fnT.lookup g).isNone
  gs.filterMap fun g => match L.appTy R g with
    | some (.FunctionType Ts U) => some (erase (.FunctionType Ts U), g, R.total && !R.loose (.FunctionType Ts U))
    | _ => none

/-- The functions of `wg`, by their types. -/
def Link.wgT (L : Link) (R : InputRead) : List (Ty × Id) :=
  (L.wg R).map fun p => (p.1, p.2.1)

/-- The function that `wg` gives the function values of a type applies function values of a type with the same erasure, whose typing gives their termination
where functions are total (`totalFnTy`), unless they needn't terminate (`InputRead.loose`). -/
theorem witGraph_wg {L : Link} {R : InputRead} {T : Ty} {h : Id}
    (hf : witGraph (L.wg R) T = some h) :
    ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ erase (.FunctionType Ts U) = erase T ∧
      (R.loose T = false → R.total = true → totalFnTy (fun _ => false) T = true) := by
  unfold witGraph at hf
  obtain ⟨⟨T0, h0, t⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hm := List.mem_of_find?_eq_some hp
  have hs := List.find?_some hp
  simp only [Bool.and_eq_true] at hs
  have he := Inox.Lowered.tyEq_eq _ _ _ hs.1
  obtain ⟨g, -, hq⟩ := List.mem_filterMap.mp hm
  simp only at hq ⊢
  split at hq
  · next Ts U hT =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl, rfl⟩ := hq
    exact ⟨Ts, U, hT, he, fun hl ht => by simpa [ht, loose_erase he, hl] using hs.2⟩
  · cases hq

/-- The function that the applications of the results of the applications that call `g`
call: that which `ψr` matches with the first function value that `ψ` matches with `g`, or, where
`ψ` or `ψr` has none, that which `wr` gives. -/
def Link.resCode (L : Link) (g : Id) : Option Id :=
  match L.ψ.find? (·.2 == g) with
  | some (x, _) => (L.ψr.lookup x).or (L.wr.lookup g)
  | none => if (L.gt.lookup g).isSome then none else L.wr.lookup g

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

/-- The kind of a field of the values of the instance `i`, at its type arguments: the code kind of the function that `ψ` matches with it, for a field of function values
that is not a variable or an uninterpreted function, or that of its type. -/
def Link.fieldKind0 (L : Link) (R : InputRead) (i : Id) : Param → LK
  | .Param f T =>
    if isFnTy T && (R.fvTy (L.fieldKey i f)).isNone then
      match L.ψ.lookup (L.fieldKey i f) with
      | some g => .code g
      | none => fieldKindOfTy L.nm T
    else fieldKindOfTy L.nm T

theorem fieldKindOfTy_ne_code {nm : Id → List Ty → Id} {g : Id} : ∀ {T : Ty},
    fieldKindOfTy nm T ≠ .code g
  | .RefinementType _ T _ => by simp only [fieldKindOfTy]; exact fieldKindOfTy_ne_code
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [fieldKindOfTy]

/-- The kind of a field of the values of the instance `i`, at its type arguments: that of its type
(`kA`) for the instances of `Link.rich`, whose values have a kind that the fields of no other instance
are of. -/
def Link.fieldKind (L : Link) (R : InputRead) (i : Id) : Param → LK
  | .Param f T =>
    if L.rich i then
      if isFnTy T then L.fieldKind0 R i (.Param f T) else
      (kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fnTyGraph (L.cg R)) T).getD
        (L.fieldKind0 R i (.Param f T))
    else match L.fieldKind0 R i (.Param f T) with
      | .data j => if L.rich j then .any else .data j
      | k => k

/-- No kind of the fields of the constructors that the link matches has tables (`LK.tabFree`). -/
def Link.kindsTabFree (L : Link) (R : InputRead) : Bool :=
  L.κ.all fun p => match lookup_ctor R.ctors p.1.1 with
    | .Ok (.Constructor _ _ fs) => LK.tabFrees ((L.instFields R p.1.2 fs).map (L.fieldKind R p.1.2))
    | _ => true

theorem fieldKind_arrow (L : Link) (R : InputRead) {i f : Id} {T : Ty} (h : isFnTy T = true) :
    L.fieldKind R i (.Param f T) = L.fieldKind0 R i (.Param f T) := by
  have h2 : ∀ {T : Ty}, isFnTy T = true → fieldKindOfTy L.nm T = .any := by
    intro T
    induction T using fieldKindOfTy.induct <;> simp_all [isFnTy, fieldKindOfTy]
  have h0 : ∀ j, L.fieldKind0 R i (.Param f T) ≠ .data j := by
    intro j
    simp only [Link.fieldKind0, h, h2 h, Bool.true_and]
    split
    · split <;> simp
    · simp
  unfold Link.fieldKind
  dsimp only
  rw [ite_eq_left h]
  split
  · rfl
  · split
    · next j hj => exact absurd hj (h0 j)
    · rfl

/-- A field of the kind of the codes of `g` is one that `ψ` matches with `g`. -/
theorem fieldKind_code {L : Link} {R : InputRead} {i f g : Id} {T : Ty} (h : isFnTy T = true)
    (hk : L.fieldKind R i (.Param f T) = .code g) :
    (R.fvTy (L.fieldKey i f)).isNone = true ∧ L.ψ.lookup (L.fieldKey i f) = some g := by
  rw [fieldKind_arrow L R h] at hk
  unfold Link.fieldKind0 at hk
  simp only at hk
  split at hk
  · next hnv =>
    split at hk
    · next g' hg => cases hk; exact ⟨(Bool.and_eq_true_iff.mp hnv).2, hg⟩
    · exact absurd hk fieldKindOfTy_ne_code
  · exact absurd hk fieldKindOfTy_ne_code

/-- The type is none of a datatype of `Link.rich`. -/
def Link.notRich (L : Link) (T : Ty) : Prop := ∀ j, fieldKindOfTy L.nm T = .data j → L.rich j = false

theorem fieldKind_nfn (L : Link) (R : InputRead) {i f : Id} {T : Ty} (hi : L.rich i = false)
    (hT : L.notRich T) (h : isFnTy T = false) :
    L.fieldKind R i (.Param f T) = fieldKindOf L.nm (.Param f T) := by
  have h0 : L.fieldKind0 R i (.Param f T) = fieldKindOfTy L.nm T := by simp [Link.fieldKind0, h]
  simp only [Link.fieldKind, hi, Bool.false_eq_true, ite_false, h0, fieldKindOf]
  split
  · next j hj => simp [hT j hj, hj]
  · rfl

/-- The instance `i`, and those of the types of its fields `ps`, are none of `Link.rich`. -/
def Link.plainKinds (L : Link) (i : Id) (ps : List Param) : Bool :=
  !L.rich i && ps.all fun p => match fieldKindOfTy L.nm (paramTy p) with
    | .data j => !L.rich j
    | _ => true

theorem plainKinds_spec {L : Link} {i : Id} {ps : List Param} (h : L.plainKinds i ps = true) :
    L.rich i = false ∧ ∀ p ∈ ps, L.notRich (paramTy p) := by
  simp only [Link.plainKinds, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨h.1, fun p hp j hj => ?_⟩
  have := h.2 p hp
  rw [hj] at this
  simpa using this

/-- The fields have no function types. -/
def noFnParams (ps : List Param) : Prop := ∀ f T, Param.Param f T ∈ ps → isFnTy T = false

theorem fieldKinds_nfn (L : Link) (R : InputRead) {i : Id} (hi : L.rich i = false) :
    ∀ {ps : List Param}, noFnParams ps → (∀ p ∈ ps, L.notRich (paramTy p)) →
    ps.map (L.fieldKind R i) = ps.map (fieldKindOf L.nm)
  | [], _, _ => rfl
  | .Param f T :: ps, h, hr => by
    simp only [List.map_cons]
    rw [fieldKind_nfn L R hi (T := T) (hr (.Param f T) (.head _)) (h f T (by simp)),
      fieldKinds_nfn L R hi (ps := ps) (fun g U hm => h g U (by simp [hm]))
        fun p hp => hr p (.tail _ hp)]

/-- A type of sets or maps at the instance `θ` of the type parameters, through the sets and maps
of its elements. -/
def smAt (θ : List (Id × Ty)) : Ty → Ty
  | .SetType A => .SetType (smAt θ A)
  | .MapType A B => .MapType (smAt θ A) (smAt θ B)
  | T => Inox.Simplified.substTy θ T

/-- The kinds `ks` of the parameters and `k` of the result of the instance `f` of a function, or of
a function without instances: those of the types of the instance where they are type parameters. -/
def Link.instKinds0 (L : Link) (R : InputRead) (f : Id) (ks : List LK) (k : LK) :
    List LK × LK :=
  match L.θs.lookup f, R.ptps.lookup (L.fn f), lookup_fun R.funs (L.fn f) with
  | some θ, some (pos, pk), .Ok (.FunDef _ tps _ _ _ _) =>
    let atK (k : LK) : Option Id → LK := fun
      | some a => (((tps.zip θ).lookup a).map (sigKindOfTy R.reading.1)).getD k
      | none => k
    ((ks.zip pos).map (fun (k, o) => atK k o), atK k pk)
  | _, _, _ => (ks, k)

/-- `instKinds0`, where the parameters and the result of function values whose type, at the
instance, is one that `fg` gives a graph `h` of are closures that apply them through `h` (`.fn`), as
`paramKind` gives them, or else one that `cg` or `ψr` gives a function to apply its values are of the
code kind of that function. Those of the values of datatypes are of the instance of their type, where
the reading gives them kinds of datatypes, or where the link has several instances of their sort. -/
def Link.instKinds (L : Link) (R : InputRead) (f : Id) (ks : List LK) (k : LK) :
    List LK × LK :=
  let (ks, k) := L.instKinds0 R f ks k
  -- a parameter or a result of sets or maps, at the instance, where the reading reads the kinds
  -- of sets and maps: those of their elements at the instance, as the reading reads them, and the
  -- wrappers of the sorts of the input
  let (ks, k) := match lookup_fun R.funs (L.fn f) with
    | .Ok (.FunDef _ tps _ pts ret _) =>
      let θ := tps.zip ((L.θs.lookup f).getD [])
      let ds : Insts := { has := fun s => R.sorts.any (fun | .Sort s' _ _ _ => s' == s), name := L.nm }
      let atSM : LK → Ty → LK := fun
        | .any, T =>
          if R.reading.1 && !(θ.isEmpty && L.τ.isEmpty) then
            (smKind L.τ ds (smAt θ T)).getD .any
          else .any
        | k, _ => k
      (if pts.length == ks.length then (ks.zip pts).map fun (k, T) => atSM k T else ks,
        atSM k ret)
    | _ => (ks, k)
  match lookup_fun R.funs (L.fn f) with
  | .Ok (.FunDef _ tps _ pts ret _) =>
    if ks.length != pts.length then (ks, k) else
    let σ := fun a => (tps.zip ((L.θs.lookup f).getD [])).lookup a
    -- the functions that apply the results of curried function values, which `cg` doesn't have
    let results := L.ψr.filterMap fun (_, g) => (L.appTy R g).map fun T => (erase T, g)
    let atFn : LK → Ty → LK := fun k T => match k, T with
      | .any, .FunctionType _ _ | .any, .TypeParameter _ => match esubst σ T with
        | .FunctionType As B => match fnTyGraph L.fg (.FunctionType As B) with
          | some h => .fn h As.length
          | none => match fnTyGraph (L.cg R ++ results) (.FunctionType As B) with
            | some h => .code h
            | none => k
        | _ => k
      | _, _ => k
    let atData : LK → Ty → LK := fun k T =>
      match k, baseTy (tyAt (tps.zip ((L.θs.lookup f).getD [])) (baseTy T)) with
      | .data _, .ADTType s Us => .data (L.nm s (erase_all Us))
      -- of a sort of one instance, any kind, but in a function with type parameters, whose
      -- reading gives its parameters of the sort at these any kind, the kind of the instance
      | .any, .ADTType s Us =>
        if L.oneInst s && tps.isEmpty then k else .data (L.nm s (erase_all Us))
      -- a value of a type parameter, such as an uninterpreted sort, that the link wraps (`τ`):
      -- of the kind of its wrapper
      | .any, .TypeParameter a => match L.τ.lookup a, L.τs.lookup a with
        | some c, some _ => .wrap (a, c)
        | _, _ => k
      | k, _ => k
    ((ks.zip pts).map (fun (k, T) => atData (atFn k T) T), atData (atFn k (baseTy ret)) ret)
  | _ => (ks, k)

/-- The fields of the constructors of the datatypes of `l` that are matched are of the kinds of
`chk`. -/
def Link.fieldsAll (L : Link) (R : InputRead) (chk : LK → Bool) (l : Id → Bool) : Bool :=
  L.κ.all fun ((c, i), _) => match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ _ fs) =>
      !l i || ((L.instFields R i fs).map (L.fieldKind R i)).all chk
    | _ => true

/-- The kinds of the fields of the constructors that `κ` matches with constructors of `l` are of
`chk`. -/
def Link.fieldsAllOf (L : Link) (R : InputRead) (chk : LK → Bool) (l : Id → Bool) : Bool :=
  L.κ.all fun ((c, i), c') => !l c' || match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ _ fs) => ((L.instFields R i fs).map (L.fieldKind R i)).all chk
    | _ => true

/-- The instance `i` is of a quotient whose equivalence the reader reads as a predicate (`R.props`):
the lowered program doesn't compare its values. -/
def Link.propSort (L : Link) (R : InputRead) (i : Id) : Bool :=
  R.sorts.any fun | .Sort s _ _ eq => s == L.srt i && match eq with
    | some f => R.props.contains f
    | none => false

/-- The sort of the instance `i` has no equality of its own. -/
def Link.ownEqNone (L : Link) (R : InputRead) (i : Id) : Bool :=
  match lookup_sort R.sorts (L.srt i) with
  | .Ok (.Sort _ _ _ eq) => eq.isNone
  | _ => true

/-- The largest set of datatypes of the input whose fields are of the kinds that `chk` says for
that set, found by removing the others as many times as there are sorts, and none unless the result
is such a set. Unless the link lowers quotients, the datatypes are of sorts without an equality of
their own (`Link.ownEqNone`), and so, where `chk` keeps the datatypes of the fields in the set, are
those that their values hold, at any depth. -/
def Link.keptList (L : Link) (R : InputRead) (chk : (Id → Bool) → LK → Bool) : List Id :=
  let step := fun (l : List Id) => l.filter fun s => L.fieldsAll R (chk (l.contains ·)) (· == s)
  let l := Nat.iterate step (L.instIds R).length ((L.instIds R).filter fun s =>
    !L.propSort R s && (L.quots.isSome || L.ownEqNone R s))
  if L.fieldsAll R (chk (l.contains ·)) (l.contains ·) then l else []

/-- The datatypes of the input whose values the lowering keeps the equality of: those whose fields
are integers, primitive values, Booleans or values of these datatypes. -/
def Link.eqList (L : Link) (R : InputRead) : List Id := L.keptList R elK

/-- The datatypes of the input whose values that are lowered to the same value are equal: those of
fields of the kinds of `eqKind`, and none where the link lowers quotients. -/
def Link.injList (L : Link) (R : InputRead) : List Id :=
  if L.quots.isSome then [] else L.keptList R eqKind

/-- The datatypes of the elements of sets, whose fields may also hold function values. -/
def Link.clList (L : Link) (R : InputRead) : List Id :=
  let E := (L.eqList R).contains
  L.keptList R fun F => clK E fun s => E s || F s

theorem keptList_spec {L : Link} {R : InputRead} {chk : (Id → Bool) → LK → Bool} {s : Id}
    (h : (L.keptList R chk).contains s = true) :
    (L.quots.isSome || L.ownEqNone R s) = true ∧
      L.fieldsAll R (chk ((L.keptList R chk).contains ·)) ((L.keptList R chk).contains ·) = true := by
  unfold Link.keptList at h ⊢
  dsimp only at h ⊢
  split at h
  · next hok =>
    rw [ite_eq_left hok]
    refine ⟨?_, hok⟩
    have hm := List.contains_iff_mem.1 h
    generalize (L.instIds R).length = n at hm
    induction n with
    | zero =>
      simp only [Nat.iterate, List.mem_filter, Bool.and_eq_true] at hm
      exact hm.2.2
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hm
      exact ih (List.mem_filter.1 hm).1
  · cases h

/-- The sorts of the input whose values, at the type arguments of the instance that is matched,
are integers and values of such sorts. -/
def Link.plainSorts (L : Link) (R : InputRead) : List Id :=
  plainOf R.ctors R.sorts (L.ins R) ((L.instIds R).length + 1) (L.instIds R)

/-- `plainSort` holds of the sorts of `plainSorts`. -/
theorem plainSorts_ok (L : Link) (R : InputRead) :
    (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true :=
  filterFix_all (by simp)

/-- An instance of a sort of the input whose values function values may take where fields of its values are
function values, given the instances `S` of such values: its fields, at its type
arguments, are of the types of `plainField` of `S`, or function values of the code
kinds of functions of Logos. It has no equality of its own, which may tell apart fields of one
class. -/
def Link.cloSort (L : Link) (R : InputRead) (S : List Id) (i : Id) : Bool :=
  match lookup_sort R.sorts (L.srt i) with
  | .Ok (.Sort s' tps _ none) =>
    let σ := tps.zip (L.instTargs R i)
    !L.rich i && s' == L.srt i && L.nm (L.srt i) (L.instTargs R i) == i &&
    tps.length == (L.instTargs R i).length &&
    Inox.Lowered.tysEqB (erase_all (L.instTargs R i)) (L.instTargs R i) &&
    R.ctors.all fun
      | .Constructor _ s0 fs => s0 != L.srt i || fs.all fun
        | .Param f T => plainField S (L.ins R) (Inox.Simplified.substTy σ T) &&
            Inox.Lowered.tyEq 100 (erase (Inox.Simplified.substTy σ T)) (erase (esubst (fun x => σ.lookup x) T)) ||
          isFnTy (arrowAt σ T) && (L.fieldKind R i (.Param f (Inox.Simplified.substTy σ T)) matches .code _) &&
            match L.fieldFnTy R (L.fieldKey i f) with
            | some U => Inox.Lowered.tyEq 100 U (fnFieldTy (L.instArrow R i T))
            | none => false
  | _ => false

/-- The sorts of the input that `cloSort` holds of, given them. -/
def Link.cloSorts (L : Link) (R : InputRead) : List Id :=
  filterFix (L.cloSort R) ((L.instIds R).length + 1) (L.instIds R)

/-- `cloSort` holds of the sorts of `cloSorts`. -/
theorem cloSorts_ok (L : Link) (R : InputRead) :
    (L.cloSorts R).all (L.cloSort R (L.cloSorts R)) = true :=
  filterFix_all (by simp)

/-- A type of values of datatypes with fields of function values that an argument of a function
value may be: a sort of `cloSorts` at the type arguments of its instance. -/
def Link.cloArg (L : Link) (R : InputRead) : Ty → Bool
  | .ADTType s Us => (L.cloSorts R).contains (L.nm s Us) && L.srt (L.nm s Us) == s &&
    Inox.Lowered.tysEqB Us (L.instTargs R (L.nm s Us))
  | _ => false

/-- The plain sorts of the input whose constructors `κ` all matches, and whose fields are of
such sorts. -/
def Link.dataSorts (L : Link) (R : InputRead) : List Id :=
  let ok := fun i => R.ctors.all fun
    | .Constructor c s0 _ => s0 != L.srt i || (L.κ.lookup (c, i)).isSome
  plainOf R.ctors R.sorts (L.ins R) ((L.instIds R).length + 1) ((L.plainSorts R).filter ok)

/-- The instance `i` of a sort of the input is one of `dataSorts`, which `plainSort` holds of, and
whose constructors `κ` all matches. -/
def Link.dataKind (L : Link) (R : InputRead) (i : Id) : Bool :=
  let S := L.dataSorts R
  S.contains i && S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
  S.all fun i => R.ctors.all fun
    | .Constructor c s0 _ => s0 != L.srt i || (L.κ.lookup (c, i)).isSome

/-- The constructors of the sort of the instance `i` among `l` are all matched by `κ`. -/
def Link.ctorsIn (L : Link) (R : InputRead) (l : List (Id × Id × List Ty)) (i : Id) : Bool :=
  let s := srtIn l i
  R.ctors.all fun
    | .Constructor c s0 _ => s0 != s || (L.κ.lookup (c, i)).isSome

/-- `Link.dataSorts`, given the instances `l` of the link and what it says of them (`Link.ins`). -/
def Link.dataSortsIn (L : Link) (R : InputRead) (l : List (Id × Id × List Ty)) (A : Insts) : List Id :=
  plainOf R.ctors R.sorts A ((L.instIds R).length + 1) ((L.plainSorts R).filter (L.ctorsIn R l))

/-- `Link.dataSorts`, which reads the instances of the link once. -/
def Link.dataSortsOnce (L : Link) (R : InputRead) : List Id := L.dataSortsIn R L.insts (L.ins R)

/-- `Link.dataKind`, which reads the instances of the link once. -/
def Link.dataKindOnce (L : Link) (R : InputRead) (i : Id) : Bool :=
  let l := L.insts
  let A := L.ins R
  let S := L.dataSortsIn R l A
  S.contains i && S.all (plainSort R.ctors R.sorts S A) && S.all (L.ctorsIn R l)

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.dataSorts_eq_once : @Link.dataSorts = @Link.dataSortsOnce := rfl

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.dataKind_eq_once : @Link.dataKind = @Link.dataKindOnce := rfl

/-- Whether a Logos type `T` of a map-merge function matches the element kind `e`: primitive types
match their primitive kinds, and a wrapper datatype `s` matches `.wrap (a, c)` when `τ`/`τs` pair
the type parameter `a` with the constructor `c` and the datatype `s`. -/
def mergeEkMatch (τ τs : List (Id × Id)) : Ty → LK → Bool
  | .IntegerType, .int => true
  | .BooleanType, .bool => true
  | .RealType, .real => true
  | .BVType s w, .bv s' w' => s == s' && w == w'
  | .ADTType s [], .wrap w => τ.contains w && τs.lookup w.1 == some s
  | _, _ => false

/-- The instance of the sort of the constructor `c` at the type arguments `θ`, where the
constructor of this instance is matched, with the kinds of its fields: those of the signature
(`Link.sig`). -/
def Link.ctorKinds (L : Link) (R : InputRead) (c : Id) (θ : List Ty) : Option (Id × List LK) :=
  match lookup_ctor R.ctors c with
  | .Ok (.Constructor _ s fs) =>
    let i := L.nm s θ
    if (L.κ.lookup (c, i)).isSome && L.srt i == s && tysEqB (L.instTargs R i) θ then
      some (i, (L.instFields R i fs).map (L.fieldKind R i))
    else none
  | _ => none

/-- The datatypes of `kd`, at their type arguments. -/
def Link.kdom (L : Link) (s : Id) (tps : List Ty) : Bool :=
  L.kd.any fun (s', tps') => s' == s && Inox.Lowered.tysEqB tps' tps

/-- The name of the instance of the sort `s` at the type arguments `tps`. -/
def Link.nmE (L : Link) (s : Id) (tps : List Ty) : Id := L.nm s (erase_all tps)

/-- The instances whose values may be the keys of maps of the kinds of the fields of the datatypes of
`kd`: those whose equality the lowering keeps (`eqList`), and those of `kd`. -/
def Link.kdP (L : Link) (R : InputRead) (i : Id) : Bool :=
  (L.eqList R).contains i || L.kd.any fun (s, tps) => L.nmE s tps == i

/-- The lowering keeps the equality of each datatype of `kd` (`eqList`). -/
def Link.kdEq (L : Link) (R : InputRead) : Bool :=
  L.kd.all fun (s, tps) => (L.eqList R).contains (L.nmE s tps)

/-- The values of the datatypes of `kd` have the kinds of the types of their fields: all their
constructors have the kinds of these types, whose maps have keys of first-order kinds (`keysFo`).
Where the equality of the datatypes is used, `kdEq` or the check of the datatype asks for it. -/
def Link.kdOk (L : Link) (R : InputRead) : Bool :=
  let E := L.eqList R
  let P := fun i => E.contains i || L.kd.any fun (s, tps) => L.nmE s tps == i
  L.kd.all fun (s, tps) => match lookup_sort R.sorts s with
    | .Ok (.Sort s' tparams _ _) => s' == s && tparams.length == tps.length &&
      L.srt (L.nmE s tps) == s &&
      Inox.Lowered.tysEqB (L.instTargs R (L.nmE s tps)) (erase_all tps) &&
      R.ctors.all fun
        | .Constructor c s0 fs => s0 != s || (fs.all fun
            | .Param _ T => Inox.Lowered.tyEq 100 (erase (Inox.Simplified.substTy (tparams.zip tps) T))
                (erase (esubst (fun x => (tparams.zip tps).lookup x) T))) &&
          match L.ctorKinds R c (erase_all tps),
              kAs L.τ L.kdom L.nmE (fun _ => none) (fieldsAt R.ctors R.sorts s tps c) with
          | some (i, ks), some ks' => i == L.nmE s tps && LK.eqBs ks ks' &&
            keysFos E.contains P ks'
          | _, _ => false
    | _ => false

/-- The datatypes of the input, at type arguments, whose values are lowered along the types of their
fields: their instances are of `rich`, and the lowering keeps their equality. -/
def Link.richAt (L : Link) (R : InputRead) (s : Id) (tps : List Ty) : Bool :=
  L.kdom s tps && richIn L.μ s tps && L.kdOk R && L.rich (L.nmE s tps) &&
    (L.eqList R).contains (L.nmE s tps)

/-- The datatypes whose values are elements of the sets and the maps of the variables of the input
that are read at their kinds: those of `dataKind` without type parameters whose equality the
lowering keeps (`eqList`), and that `μ` matches with a datatype of Logos. -/
def Link.elemData (L : Link) (R : InputRead) (s : Id) : Bool :=
  L.dataKind R s && (L.srt s == s && L.nm s [] == s && (L.instTargs R s).isEmpty) && (L.eqList R).contains s &&
    fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s []) [])

/-- The typing symbol of the query, of primitive values, whose type is that of the
interpretation of the uninterpreted function that `f` names (`Link.unintTyOf`), and without its
refinements unless under total functions its parameters have some: the lowering of the calls of `f`
assumes it of the code of the interpretation (`LSig.utyp`), as Inox does where the result of `f` is
refined. The symbol is at the kind of codes where a dispatcher, such as that of `f`, applies the
function values of the type. -/
def Link.utypOf (L : Link) (R : InputRead) (f : Id) : Option Id :=
  match L.unintTyOf R f with
  | some T =>
    if isFnTy T then
      L.tys.findSome? fun (t, _, _) => match L.tys.find? (·.1 == t) with
        | some (_, k, U) =>
          if (k matches .any | .code _) &&
              tyEq 100 U (if !R.total || totalFnTy R.detTy T then erase T else T) then some t else none
        | none => none
    else none
  | none => none


theorem primK_eq {τ : List (Id × Id)} {ds : Insts} {fg cg : List (Ty × Id)} {T : Ty}
    (h : keptTy T = true) : primK T = paramKind τ ds fg cg T := by
  cases T <;> simp_all [keptTy, primK, paramKind, argK, valK]
  case BVType s w => cases s <;> simp_all

/-- The parameter types and the result type of a type of function values. -/
def unintSigTys : Ty → Option (List Ty × Ty)
  | .FunctionType Ts U => some (Ts, U)
  | .PiType ps U => some (param_types ps, U)
  | _ => none

/-- The kind `k` of a typing symbol relates the values that the kind `k'` relates: `k'` is in `k`
(`Sub`), or they are the same up to the graphs that apply the function values (`LK.like`). -/
def symKind (k k' : LK) : Bool := Inox.Lowered.Sub k' k || k.like k'

/-- Inox types the values of the type `T`, a parameter of a function, that the lowering passes as
they are: `T` is a type of `argTyOk`, or a type of function values without refinements, of `H`. -/
def argAsIs (H : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  argTyOk cs ss T || (T matches .FunctionType _ _) && tyEq 100 (erase T) T && H T

/-- `i` is the name of the instance of the sort `s` at the type arguments `Us`. -/
def Link.instIs (L : Link) (R : InputRead) (i s : Id) (Us : List Ty) : Bool :=
  L.nm s (erase_all Us) == i && L.srt i == s && tysEqB (erase_all Us) (L.instTargs R i)

theorem instIs_spec {L : Link} {R : InputRead} {i s : Id} {Us : List Ty}
    (h : L.instIs R i s Us = true) :
    L.nm s (erase_all Us) = i ∧ L.srt i = s ∧ erase_all Us = L.instTargs R i := by
  simp only [Link.instIs, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, tysEqB_eq h.2⟩

/-- The instance of a sort of the values of the field `f` of the type `T` of the instance `i`, where this
is the type of an instance: `T` mentions no variable, and under total functions its type arguments,
those of the instance `i` in them, have no refinements, unless the function values of the fields of
datatypes needn't terminate (`InputRead.looseArgs`). -/
def Link.fnSub (L : Link) (R : InputRead) (i f : Id) (T : Ty) : Option Id :=
  match L.fieldKind R i (.Param f (Inox.Simplified.substTy (L.instSub R i) T)),
      erase (arrowAt (L.instSub R i) T) with
  | .data j, .ADTType s Us =>
    if L.instIs R j s Us && closedIn 100 [] T && (!R.total || R.looseArgs ||
        tyEq 100 (erase (Inox.TypeSubst.dsubst (fun x => (L.instSub R i).lookup x) T))
          (Inox.TypeSubst.dsubst (fun x => (L.instSub R i).lookup x) T)) then some j else none
  | _, _ => none

/-- The constructors of the instance `i` of a sort of the input are those that `κ` matches, and their
fields, at the type arguments of the instance that is matched, are of the types of `plainField` of the
sorts `S`, of function values of the code kinds of functions of Logos, of the instances `F`
(`Link.fnSub`), or of types whose values are read at no kind of their own, such as tuples and strings. -/
def Link.fnSortOk (L : Link) (R : InputRead) (S F : List Id) (i : Id) : Bool :=
  (match lookup_sort R.sorts (L.srt i) with
    | .Ok (.Sort s' tps _ _) => !L.rich i && s' == L.srt i && L.nm (L.srt i) (L.instTargs R i) == i &&
      tps.length == (L.instTargs R i).length && tysEqB (erase_all (L.instTargs R i)) (L.instTargs R i)
    | _ => false) &&
  R.ctors.all fun
    | .Constructor c s0 fs => s0 != L.srt i || (L.κ.lookup (c, i)).isSome &&
      fs.all fun
        | .Param f T => plainField S (L.ins R) (Inox.Simplified.substTy (L.instSub R i) T) ||
          isFnTy (arrowAt (L.instSub R i) T) && fnFieldOk R (L.instSub R i) T &&
            (L.fieldKind R i (.Param f (Inox.Simplified.substTy (L.instSub R i) T)) matches .code _) &&
            (match L.fieldFnTy R (L.fieldKey i f) with
            | some U => tyEq 100 U (fnFieldTy (L.instArrow R i T))
            | none => false) ||
          (L.fnSub R i f T).any F.contains ||
          (L.fieldKind R i (.Param f (Inox.Simplified.substTy (L.instSub R i) T)) matches .any)

/-- The sorts of `dataSorts` are such as `fnSortOk` reads them. -/
def Link.dataSortsOk (L : Link) (R : InputRead) (S : List Id) : Bool :=
  S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
  S.all fun i => R.ctors.all fun
    | .Constructor c s0 _ => s0 != L.srt i || (L.κ.lookup (c, i)).isSome

/-- The instances of the sorts of the input whose values may hold function values, in their fields or in
those of the instances that these are of, at any depth (`fnSortOk`): the largest such set. Where the input
has quotients, whose values are lowered to representatives (`Quots`), there are none unless some constructor
has a field of a function type; the first-order check then takes no variables of these instances
(`Link.noFnVarTy`). -/
def Link.fnSorts (L : Link) (R : InputRead) : List Id :=
  let S := L.dataSorts R
  if (L.quots.isNone || R.ctors.any fun | .Constructor _ _ fs => fs.any fun | .Param _ T => isArrow T) &&
    L.dataSortsOk R S then filterFix (L.fnSortOk R S) ((L.instIds R).length + 1) (L.instIds R) else []

/-- `fnSortOk` holds of the sorts of `fnSorts`. -/
theorem fnSorts_ok (L : Link) (R : InputRead) :
    (L.fnSorts R).all (L.fnSortOk R (L.dataSorts R) (L.fnSorts R)) = true := by
  unfold Link.fnSorts
  dsimp only
  split
  · exact filterFix_all (by simp)
  · rfl

/-- The instance `i` of a sort of the input is not one of `dataSorts` but has fields of function values, or
of such instances: it is one of `fnSorts`. -/
def Link.fnSort (L : Link) (R : InputRead) (i : Id) : Bool := (L.fnSorts R).contains i

/-- The type `T` of a variable is that of no instance of `fnSorts`, or of one whose values hold no function values
(`Link.dataKind`). -/
def Link.noFnVarTy (L : Link) (R : InputRead) : Ty → Bool
  | .ADTType s Us => !(L.fnSorts R).any fun i => L.instIs R i s Us && !L.dataKind R i
  | _ => true

mutual
/-- `f` holds of each component of datatypes of a type of tuples, at any nesting, and of the type where it is another. -/
def compsAll (f : Ty → Bool) : Ty → Bool
  | .TupleType Ts => compsAlls f Ts
  | T => f T
/-- `compsAll` of each type. -/
def compsAlls (f : Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => compsAll f T && compsAlls f Ts
end

/-- A variable of a type of `noFnVarTy` is of no instance of `fnSorts` but those of `dataKind`. -/
theorem noFnVarTy_fnSort {L : Link} {R : InputRead} {s : Id} {Us : List Ty} {i : Id}
    (h : L.noFnVarTy R (.ADTType s Us) = true) (hi : L.instIs R i s Us = true) (hk : L.dataKind R i = false) :
    L.fnSort R i = false := by
  simp only [Link.noFnVarTy, Bool.not_eq_true', List.any_eq_false] at h
  cases hf : L.fnSort R i with
  | false => rfl
  | true => exact absurd (by simp [hi, hk]) (h i (List.contains_iff_mem.mp hf))

/-- The instance of a type that isn't of `noFnVarTy`. -/
theorem fnSort_of_var {L : Link} {R : InputRead} {T : Ty} (h : L.noFnVarTy R T = false) :
    ∃ s Us, T = .ADTType s Us ∧ L.instIs R (L.nm s (erase_all Us)) s Us = true ∧
      L.fnSort R (L.nm s (erase_all Us)) = true := by
  unfold Link.noFnVarTy at h
  split at h
  · next s Us =>
    simp only [Bool.not_eq_false', List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨i, hi, h1, -⟩ := h
    obtain rfl := (instIs_spec h1).1
    exact ⟨s, Us, rfl, h1, List.contains_iff_mem.mpr hi⟩
  · cases h

theorem fnSort_dataSorts {L : Link} {R : InputRead} {i : Id} (h : L.fnSort R i = true) :
    L.dataSortsOk R (L.dataSorts R) = true := by
  unfold Link.fnSort Link.fnSorts at h
  dsimp only at h
  split at h
  · next hS => exact (Bool.and_eq_true_iff.mp hS).2
  · simp at h

/-- The instances of `fnSorts` that the values of the instance `i` hold values of: `i` alone, where its
fields are of no other ones, as for a list of function values, or all of them. -/
def Link.fnFam (L : Link) (R : InputRead) (i : Id) : List Id :=
  if L.fnSortOk R (L.dataSorts R) [i] i then [i] else L.fnSorts R

theorem fnFam_ok (L : Link) (R : InputRead) (i : Id) :
    (L.fnFam R i).all (L.fnSortOk R (L.dataSorts R) (L.fnFam R i)) = true := by
  unfold Link.fnFam
  split
  · next h => simp [h]
  · exact fnSorts_ok L R

theorem fnFam_self {L : Link} {R : InputRead} {i : Id} (h : L.fnSort R i = true) :
    i ∈ L.fnFam R i := by
  unfold Link.fnFam
  split
  · simp
  · simpa [Link.fnSort] using h

/-- The instance of `dataKind` of the sort `s` at the type arguments `Us`. -/
def Link.dataArg (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Option Id :=
  let i := L.nm s (erase_all Us)
  if L.dataKind R i && L.instIs R i s Us then some i else none

theorem dataArg_spec {L : Link} {R : InputRead} {i s : Id} {Us : List Ty}
    (h : L.dataArg R s Us = some i) : L.dataKind R i = true ∧ L.instIs R i s Us = true := by
  unfold Link.dataArg at h
  simp only at h
  split at h
  · next hc => cases h; simpa using hc
  · cases h

/-- The instance of the sort `s` at the type arguments `Us` of the values of a component of a variable of a type of
tuples: one of `dataArg`, or one with fields of function values (`fnSort`). -/
def Link.compArg (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Option Id :=
  let i := L.nm s (erase_all Us)
  if (L.dataKind R i || L.fnSort R i && (!R.total || R.looseArgs || tysEqB (erase_all Us) Us)) && L.instIs R i s Us
  then some i else none

theorem compArg_spec {L : Link} {R : InputRead} {i s : Id} {Us : List Ty} (h : L.compArg R s Us = some i) :
    i = L.nm s (erase_all Us) ∧ L.instIs R i s Us = true ∧ (L.dataKind R i = true ∨ L.dataKind R i = false ∧
      L.fnSort R i = true ∧ (!R.total || R.looseArgs || tysEqB (erase_all Us) Us) = true) := by
  unfold Link.compArg at h
  simp only at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true (L.dataKind _ _)] at hc
    refine ⟨rfl, hc.2, ?_⟩
    cases hd : L.dataKind R (L.nm s (erase_all Us)) with
    | true => exact .inl rfl
    | false => exact .inr ⟨rfl, hc.1.resolve_left (by simp [hd])⟩
  · cases h

/-- The instance of the sort `s` at the type arguments `Us` of values that are results of function
values, or components of results: one of `dataArg`, or one with fields of function values
(`fnSort`). -/
def Link.resData (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Option Id :=
  let i := L.nm s (erase_all Us)
  if (L.dataKind R i || L.fnSort R i && (erase_all Us).all (closedIn 100 [])) && L.instIs R i s Us then
    some i else none

theorem resData_spec {L : Link} {R : InputRead} {i s : Id} {Us : List Ty}
    (h : L.resData R s Us = some i) : L.instIs R i s Us = true ∧
      (L.dataKind R i = true ∨ L.fnSort R i = true ∧ (erase_all Us).all (closedIn 100 []) = true) := by
  unfold Link.resData at h
  simp only at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
    exact ⟨hc.2, hc.1⟩
  · cases h

mutual
/-- The functions of `cg` that apply the function values inside of a value of the type `U`: those of its
components, and those that `fs` gives of the fields of its datatypes. -/
def tyGs (cg : List (Ty × Id)) (fs : Id → List Ty → List Id) : Ty → List Id
  | .TupleType Ts => tysGs cg fs Ts
  | .RefinementType _ T _ => tyGs cg fs T
  | .FunctionType As B => (fnTyGraph cg (.FunctionType As B)).toList
  | .PiType ps B => (fnTyGraph cg (.PiType ps B)).toList
  | .ADTType s Us => fs s Us
  | _ => []
/-- `tyGs` of each type. -/
def tysGs (cg : List (Ty × Id)) (fs : Id → List Ty → List Id) : List Ty → List Id
  | [] => []
  | T :: Ts => tyGs cg fs T ++ tysGs cg fs Ts
end

/-- The functions of Logos that apply the function values of the fields of the instance `i`. -/
def Link.instGs (L : Link) (R : InputRead) (i : Id) : List Id :=
  R.ctors.flatMap fun
    | .Constructor _ s0 fs => if s0 != L.srt i then [] else (L.instFields R i fs).filterMap fun p =>
      match L.fieldKind R i p with
      | .code g => some g
      | _ => none

/-- The functions of Logos that apply the function values of the fields of the sort `s` at the type
arguments `Us`, of an instance of `fnSort`, and those of the values of its fields (`fnFam`). -/
def Link.fieldGs (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : List Id :=
  let i := L.nm s (erase_all Us)
  if !L.fnSort R i then [] else (L.fnFam R i).flatMap (L.instGs R)

mutual
/-- The functions of `cg` that apply the function values inside of a value of the type `U` that is
lowered along it (`kA`): those of its components, elements, keys and values, and `kf` for those of the
fields of datatypes. -/
def kindGs (cg : List (Ty × Id)) (kf : List Id) : Ty → List Id
  | .TupleType Ts => kindsGs cg kf Ts
  | .RefinementType _ T _ | .SetType T => kindGs cg kf T
  | .MapType K V => kindGs cg kf K ++ kindGs cg kf V
  | .SigmaType ps U => kindPsGs cg kf ps ++ kindGs cg kf U
  | .FunctionType As B => (fnTyGraph cg (erase (.FunctionType As B))).toList
  | .PiType ps B => (fnTyGraph cg (erase (.PiType ps B))).toList
  | .ADTType _ _ => kf
  | _ => []
/-- `kindGs` of each type. -/
def kindsGs (cg : List (Ty × Id)) (kf : List Id) : List Ty → List Id
  | [] => []
  | T :: Ts => kindGs cg kf T ++ kindsGs cg kf Ts
/-- `kindGs` of the types of parameters. -/
def kindPsGs (cg : List (Ty × Id)) (kf : List Id) : List Param → List Id
  | [] => []
  | .Param _ T :: ps => kindGs cg kf T ++ kindPsGs cg kf ps
end

/-- The functions of Logos that apply the function values of the fields of the datatypes of `kf`. -/
def Link.kfGs (L : Link) (R : InputRead) : List Id :=
  L.kf.flatMap fun (s, tps) => R.ctors.flatMap fun
    | .Constructor c _ _ => kindsGs (L.cg R) [] (fieldsAt R.ctors R.sorts s tps c)

theorem tysGs_mem {cg : List (Ty × Id)} {fs : Id → List Ty → List Id} {g : Id} {T : Ty} :
    ∀ {Ts : List Ty}, T ∈ Ts → g ∈ tyGs cg fs T → g ∈ tysGs cg fs Ts
  | _ :: _, .head _, h => by simp [tysGs, h]
  | _ :: _, .tail _ hT, h => by simp [tysGs, tysGs_mem hT h]

mutual
/-- The type has a set, a map or a datatype of `M` inside that is not first-order, other than in the
types of function values. -/
def collFn (M : List (Ty × Id)) (fo : Ty → Bool) : Ty → Bool
  | .SetType A => !fo (.SetType A)
  | .MapType A B => !fo (.MapType A B)
  | .ADTType s Us => richIn M s Us && !fo (.ADTType s Us)
  | .TupleType Ts => collFns M fo Ts
  | .RefinementType _ T _ => collFn M fo T
  | _ => false
/-- `collFn` of one of the types. -/
def collFns (M : List (Ty × Id)) (fo : Ty → Bool) : List Ty → Bool
  | [] => false
  | T :: Ts => collFn M fo T || collFns M fo Ts
end

theorem collFns_mem {M : List (Ty × Id)} {fo : Ty → Bool} {T : Ty} :
    ∀ {Ts : List Ty}, T ∈ Ts → collFn M fo T = true → collFns M fo Ts = true
  | _ :: _, .head _, h => by simp [collFns, h]
  | _ :: _, .tail _ hT, h => by simp [collFns, collFns_mem hT h]

/-- The erasure of `T` is a type of first-order values, which the semantics compares up to the
order of sets and maps, and whose maps have keys of infinite types (`foKeys`), which it compares
by normal forms. -/
def InputRead.fo (R : InputRead) (T : Ty) : Bool :=
  foTy R.sorts (foSorts R.ctors R.sorts) (erase T) && foKeys R.ctors R.sorts (erase T)

theorem InputRead.fo_fo {R : InputRead} {T : Ty} (h : R.fo T = true) :
    foTy R.sorts (foSorts R.ctors R.sorts) (erase T) = true := by
  simp only [InputRead.fo, Bool.and_eq_true] at h; exact h.1

theorem InputRead.fo_keys {R : InputRead} {T : Ty} (h : R.fo T = true) :
    foKeys R.ctors R.sorts (erase T) = true := by
  simp only [InputRead.fo, Bool.and_eq_true] at h; exact h.2

/-- The functions of Logos that apply the function values inside of a result of the type `U` of a
function value: those of its components and of the fields of its datatypes, and, where it is lowered
along its type (`Link.lowK`), those of its elements, keys and values too. -/
def Link.compGs (L : Link) (R : InputRead) (U : Ty) : List Id := tyGs (L.cg R) (L.fieldGs R) U ++
  if collFn L.μ R.fo U then kindGs (L.cg R) (L.kfGs R) U else []

/-- The results of the function values whose applications call `g'` are function values whose
applications call `g`, or hold such function values (`compGs`). -/
def Link.resSrc (L : Link) (R : InputRead) (g g' : Id) : Bool :=
  L.resCode g' == some g || match L.appTy R g' with
    | some (.FunctionType _ U) => (fnRes L.fg U).any (·.1 == g) ||
      !isFnTy U && (L.compGs R U).contains g
    | _ => false

/-- The functions whose results may be function values. -/
def Link.resGs (L : Link) : List Id := L.ψ.map (·.2) ++ L.gt.map (·.1) ++ L.wr.map (·.1) ++
  L.ψr.map (·.2) ++ L.wa.map (·.1)

theorem mem_resGs {L : Link} {g : Id} : g ∈ L.resGs ↔ g ∈ L.ψ.map (·.2) ∨ g ∈ L.gt.map (·.1) ∨
    g ∈ L.wr.map (·.1) ∨ g ∈ L.ψr.map (·.2) ∨ g ∈ L.wa.map (·.1) := by
  simp only [Link.resGs, List.mem_append, or_assoc]

/-- The functions that apply function values are of `resGs`. -/
theorem appTy_resGs {L : Link} {R : InputRead} {g : Id} {T : Ty} (h : L.appTy R g = some T) :
    g ∈ L.resGs := by
  simp only [Link.resGs, List.mem_append]
  rcases appTy_cases h with ⟨x, h, -⟩ | ⟨-, x, _, h, -⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩
  · exact .inl (.inl (.inl (.inl (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_find?_eq_some h)))))
  · exact .inl (.inr (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_find?_eq_some h)))
  · exact .inl (.inl (.inl (.inr (List.mem_map_of_mem (f := Prod.fst) (Inox.Lowered.mem_of_lookup h)))))
  · exact .inr (List.mem_map_of_mem (f := Prod.fst) (Inox.Lowered.mem_of_lookup h))

/-- The function values that a function value takes at a parameter of the type `T` are of a function
of `S`. -/
def Link.argIn (L : Link) (R : InputRead) (S : List Id) (T : Ty) : Bool :=
  match fnTyGraph L.fg T with
  | some g => S.contains g
  | none => match fnTyGraph (L.cg R) T with
    | some g => S.contains g
    | none => false

/-- The function values whose applications call `g` that are results of other function values are of
the type of these results, as Inox types them: the other function values are of a function of `S`,
the functions whose function values Inox types, and the arguments they take are of the types of
their parameters (`argAsIs`). -/
def Link.resIn (L : Link) (R : InputRead) (S : List Id) (g : Id) : Bool :=
  L.resGs.all fun g' => !L.resSrc R g g' || S.contains g' && match L.appTy R g' with
    | some (.FunctionType Ts _) =>
      Ts.all (argAsIs (L.argIn R S) R.ctors R.sorts) && Ts.all fun T => tyEq 100 (erase T) T
    | _ => false

/-- Inox types the function values whose applications call `g` at the erasure of the type of `g`, in
every environment, where it types those of the functions of `S`: functions are partial and the
erasure is of `typedPart`, or no lambda of the link gives them, so that they are values of the
variables of the input or results of other function values (`Link.resIn`). Where functions are
total, Inox types a closure only if its applications have values: those of the input whose
applications need no values outside of the refinements of the type of `g` are not typed at its erasure
(`InputRead.loose`). -/
def Link.clIn (L : Link) (R : InputRead) (S : List Id) (g : Id) : Bool :=
  !R.total && (L.appTy R g).any (fun T => typedPart R.ctors R.sorts (erase T)) ||
    (L.appTy R g).any (fun T => !R.loose T) && L.resIn R S g && (L.lm ++ (L.lc ++ L.lf)).all (·.2.2.2 != g)

/-- The largest part of `S` whose members `ok` accepts of the part, found in `n` rounds. -/
def fixIn (ok : List Id → Id → Bool) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S => let S' := S.filter (ok S)
    if S'.length == S.length then S else fixIn ok n S'

theorem fixIn_ok {ok : List Id → Id → Bool} {g : Id} : ∀ {n : Nat} {S : List Id},
    g ∈ fixIn ok n S → ok (fixIn ok n S) g = true
  | 0, _, h => by simp [fixIn] at h
  | n + 1, S, h => by
    unfold fixIn at h ⊢
    simp only at h ⊢
    split at h
    · next hl =>
      rw [ite_eq_left hl]
      exact List.length_filter_eq_length_iff.mp (by simpa using hl) g h
    · next hl =>
      rw [ite_eq_right hl]
      exact fixIn_ok h

/-- The functions of the link whose function values Inox types (`Link.clIn`). -/
def Link.typedGs (L : Link) (R : InputRead) : List Id :=
  fixIn (L.clIn R) (L.resGs.length + 1) L.resGs

/-- Inox types the function values whose applications call `g` at the erasure of the type of `g`, in
every environment (`Link.typedGs`). -/
def Link.clTyped (L : Link) (R : InputRead) (g : Id) : Bool := (L.typedGs R).contains g

theorem clTyped_spec {L : Link} {R : InputRead} {g : Id} (h : L.clTyped R g = true) :
    (R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedPart R.ctors R.sorts (erase T) = true) ∨
      L.resIn R (L.typedGs R) g = true ∧ ∀ p ∈ L.lm ++ (L.lc ++ L.lf), p.2.2.2 ≠ g := by
  have h : L.clIn R (L.typedGs R) g = true := fixIn_ok (List.contains_iff_mem.mp h)
  simp only [Link.clIn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true,
    List.all_eq_true, bne_iff_ne] at h
  exact h.imp_right fun h => ⟨h.1.2, h.2⟩

/-- The function values of the type of a function of `Link.clTyped` terminate at its erasure. -/
theorem clTyped_loose {L : Link} {R : InputRead} {g : Id} {T : Ty} (h : L.clTyped R g = true)
    (hT : L.appTy R g = some T) : R.loose T = false := by
  have h : L.clIn R (L.typedGs R) g = true := fixIn_ok (List.contains_iff_mem.mp h)
  simp only [Link.clIn, hT, Option.any_some, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  rcases h with h | h
  · simp [InputRead.loose, h.1]
  · exact h.1.1

/-- The arguments that a function value takes at a parameter of the type `T` of function values
are of a function of `Link.clTyped`. -/
def Link.argTyped (L : Link) (R : InputRead) (T : Ty) : Bool :=
  match fnTyGraph L.fg T with
  | some g => L.clTyped R g
  | none => match fnTyGraph (L.cg R) T with
    | some g => L.clTyped R g
    | none => false

/-- The sorts whose equality the lowering keeps (`LSig.eqSorts`). -/
def Link.eqS (L : Link) (R : InputRead) (s : Id) : Bool := (L.eqList R).contains s

/-- The sorts of `eqS`, and those of `LSig.clSorts`. -/
def Link.clS (L : Link) (R : InputRead) (s : Id) : Bool :=
  (L.eqList R).contains s || (L.clList R).contains s

mutual
/-- The function values inside of the values that Inox gives the type `T` are of types of `f`, and the
type arguments of the datatypes inside have no refinements, or are ones of `d`. -/
def innerOkB (f : Ty → Bool) (d : Id → List Ty → Bool) : Ty → Bool
  | .RefinementType _ T _ | .SetType T => innerOkB f d T
  | .TupleType Ts => innersOkB f d Ts
  | .SigmaType ps U => paramsOkB f d ps && innerOkB f d U
  | .MapType K V => innerOkB f d K && innerOkB f d V
  | .ADTType s Us => Inox.Lowered.tysEqB (erase_all Us) Us || d s Us
  | .FunctionType As U => f (.FunctionType As U)
  | .PiType ps U => f (.PiType ps U)
  | _ => true
/-- `innerOkB` of each type. -/
def innersOkB (f : Ty → Bool) (d : Id → List Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => innerOkB f d T && innersOkB f d Ts
/-- `innerOkB` of the types of parameters. -/
def paramsOkB (f : Ty → Bool) (d : Id → List Ty → Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => innerOkB f d T && paramsOkB f d ps
end

/-- The instances `S` of datatypes, at type arguments with refinements, have the datatype `s` at `Us`. -/
def instIn (S : List (Id × List Ty)) (s : Id) (Us : List Ty) : Bool :=
  S.any fun p => p.1 == s && Inox.Lowered.tysEqB p.2 Us

/-- The types of the fields of the datatype `s` at the type arguments `Us`, as Inox instantiates them. -/
def instFields (cs : List Constructor) (ss : List ADTSort) (s : Id) (Us : List Ty) : List Ty :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
    | .Constructor _ s0 fs => if s0 == s then fs.map fun
      | .Param _ T => Inox.TypeSubst.dsubst (fun x => (tparams.zip Us).lookup x) T else []
  | _ => []

/-- The instances `S` of datatypes at closed type arguments are closed under their fields, whose
function values are of types of `f`. Where the function values of these terminate at their erasures, Inox types the function values inside
of the values of these instances at their erasures, whatever refinements the type arguments have. -/
def instsOk (f : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (S : List (Id × List Ty)) : Bool :=
  S.all fun p => p.2.all (closedIn 100 []) && (instFields cs ss p.1 p.2).all (innerOkB f (instIn S))

mutual
/-- The datatypes at type arguments with refinements that are inside of the values of the type `T`,
other than in function values and in the fields of datatypes. -/
def refInsts : Ty → List (Id × List Ty)
  | .RefinementType _ T _ | .SetType T => refInsts T
  | .TupleType Ts => refInstsL Ts
  | .SigmaType ps U => refInstsP ps ++ refInsts U
  | .MapType K V => refInsts K ++ refInsts V
  | .ADTType s Us => if Inox.Lowered.tysEqB (erase_all Us) Us then [] else [(s, Us)]
  | _ => []
/-- `refInsts` of each type. -/
def refInstsL : List Ty → List (Id × List Ty)
  | [] => []
  | T :: Ts => refInsts T ++ refInstsL Ts
/-- `refInsts` of the types of parameters. -/
def refInstsP : List Param → List (Id × List Ty)
  | [] => []
  | .Param _ T :: ps => refInsts T ++ refInstsP ps
end

/-- The instances `S` of datatypes and those of `todo` with those of `refInsts` in their fields, up to
`n` of them. -/
def instsFrom (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Id × List Ty) → List (Id × List Ty) → List (Id × List Ty)
  | 0, S, _ | _, S, [] => S
  | n + 1, S, (s, Us) :: todo =>
    if instIn S s Us then instsFrom cs ss n S todo
    else instsFrom cs ss n ((s, Us) :: S) (refInstsL (instFields cs ss s Us) ++ todo)

/-- The function values inside of the values that Inox gives the type `T` are of types whose function
values terminate at their erasures under total functions (`InputRead.fnOk`), those inside of the
datatypes inside at type arguments with refinements included (`instsOk`). -/
def InputRead.innerOk (R : InputRead) (T : Ty) : Bool :=
  innerOkB R.fnOk (fun _ _ => false) T || match refInsts T with
    | [] => false
    | is => let S := instsFrom R.ctors R.sorts 100 [] is
      instsOk R.fnOk R.ctors R.sorts S && innerOkB R.fnOk (instIn S) T

/-- The types of the fields of the datatypes of `kf`, as Inox instantiates them, are of `innerOk`: Inox
types the function values inside of the values of these datatypes at their erasures. -/
def Link.kfIn (L : Link) (R : InputRead) : Bool :=
  L.kf.all fun (s, tps) => match lookup_sort R.sorts s with
    | .Ok (.Sort _ tparams _ _) => R.ctors.all fun
      | .Constructor _ s0 fs => s0 != s || fs.all fun
        | .Param _ T => R.innerOk (Inox.TypeSubst.dsubst
            (fun x => (tparams.zip (erase_all tps)).lookup x) T)
    | _ => false

/-- The graph that applies the function values of a type (`Link.cg`), where Inox types each of them at
the erasure of the type if it types those of the graph (`Link.clTyped`): functions are partial and it
types all of the type, or it types those inside of the values that it types (`Link.kfIn`). -/
def Link.cgFn (L : Link) (R : InputRead) (T : Ty) : Option Id :=
  (fnTyGraph (L.cg R) T).filter fun h =>
    !L.clTyped R h || (!R.total && typedPart R.ctors R.sorts (erase T)) || L.kfIn R

/-- The datatypes of `kf`, at their type arguments. -/
def Link.kfdom (L : Link) (s : Id) (tps : List Ty) : Bool :=
  L.kf.any fun (s', tps') => s' == s && Inox.Lowered.tysEqB tps' tps

/-- The datatypes that the kinds along the types of `kf` may have inside: those of `clSorts`, whose values are of
one class where they are lowered to equal values, and those of `kf`. -/
def Link.kfP (L : Link) (R : InputRead) (i : Id) : Bool :=
  L.clS R i || L.kf.any fun (s, tps) => L.nmE s tps == i

/-- The values of the datatype `s` at the type arguments `tps` have the kinds of the types of their
fields, with the codes of the function values of the types that `Link.cg` gives a graph, where those
of the datatypes of `kf` do: it is one of `rich` where `μ` matches it, all its constructors have the kinds of
these types, the keys of the maps of its fields have no function values, and the function values inside
are type-checked closures (`InputRead.clTy`). -/
def Link.kfOkAtBy (E P : Id → Bool) (L : Link) (R : InputRead) (s : Id) (tps : List Ty) : Bool :=
  match lookup_sort R.sorts s with
  | .Ok (.Sort s' tparams _ _) => s' == s && tparams.length == tps.length &&
    L.srt (L.nmE s tps) == s &&
    Inox.Lowered.tysEqB (L.instTargs R (L.nmE s tps)) (erase_all tps) &&
    R.clTy (.ADTType s tps) &&
    (!richIn L.μ s tps || L.rich (L.nmE s tps)) &&
    R.ctors.all fun
      | .Constructor c s0 fs => s0 != s || (fs.all fun
          | .Param _ T => Inox.Lowered.tyEq 100 (erase (Inox.Simplified.substTy (tparams.zip tps) T))
              (erase (esubst (fun x => (tparams.zip tps).lookup x) T))) &&
        match L.ctorKinds R c (erase_all tps),
            kAs L.τ L.kfdom L.nmE (L.cgFn R) (fieldsAt R.ctors R.sorts s tps c) with
        | some (i, ks), some ks' => i == L.nmE s tps && LK.eqBs ks ks' && keysFos E P ks
        | _, _ => false
  | _ => false

/-- `kfOkAtBy` for the sorts whose equality the lowering keeps (`eqS`), and those of `kfP`. -/
def Link.kfOkAt (L : Link) (R : InputRead) (s : Id) (tps : List Ty) : Bool :=
  L.kfOkAtBy (L.eqS R) (L.kfP R) R s tps

/-- `kfOkAt` of each datatype of `kf`. -/
def Link.kfOk (L : Link) (R : InputRead) : Bool :=
  L.kf.all fun (s, tps) => L.kfOkAt R s tps

/-- The fields of the datatypes of `kf` have kinds without maps over Booleans or bit-vectors
(`LK.noFinKeys`). -/
def Link.kfNoFin (L : Link) (R : InputRead) : Bool :=
  L.kf.all fun (s, tps) => R.ctors.all fun
    | .Constructor c s0 _ => s0 != s ||
      match kAs L.τ L.kfdom L.nmE (L.cgFn R) (fieldsAt R.ctors R.sorts s tps c) with
      | some ks => LK.noFinKeyss ks
      | none => true

/-- The kind of the values of the type `T`, with function values inside, along the type. -/
def Link.fnK (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  if L.kfOk R then (kA L.τ L.kfdom L.nmE (L.cgFn R) T).filter
    (keysFo (L.eqS R) (L.kfP R)) else none

/-- `Link.eqS`, which reads the list of the sorts from `E`. -/
def Link.eqSOnce (E : Thunk (List Id)) (i : Id) : Bool := E.get.contains i

/-- `Link.kfP`, which reads the lists of the sorts from `E` and `C`. -/
def Link.kfPOnce (L : Link) (E C : Thunk (List Id)) (i : Id) : Bool :=
  (E.get.contains i || C.get.contains i) || L.kf.any fun (s, tps) => L.nmE s tps == i

/-- `Link.kfOkAt`, which computes the lists of the sorts once. -/
def Link.kfOkAtOnce (L : Link) (R : InputRead) (s : Id) (tps : List Ty) : Bool :=
  let E := Thunk.mk fun _ => L.eqList R
  let C := Thunk.mk fun _ => L.clList R
  L.kfOkAtBy (Link.eqSOnce E) (L.kfPOnce E C) R s tps

/-- `Link.kfOk` for the lists `E` and `C` of sorts. -/
def Link.kfOkOf (L : Link) (R : InputRead) (E C : Thunk (List Id)) : Bool :=
  L.kf.all fun (s, tps) => L.kfOkAtBy (Link.eqSOnce E) (L.kfPOnce E C) R s tps

/-- `Link.kfOk`, which computes the lists of the sorts once. -/
def Link.kfOkOnce (L : Link) (R : InputRead) : Bool :=
  let E := Thunk.mk fun _ => L.eqList R
  let C := Thunk.mk fun _ => L.clList R
  L.kfOkOf R E C

/-- `Link.fnK` for the lists `E` and `C` of sorts, where `ok` is `Link.kfOk`. -/
def Link.fnKOf (L : Link) (R : InputRead) (ok : Thunk Bool) (E C : Thunk (List Id)) (T : Ty) : Option LK :=
  if ok.get then (kA L.τ L.kfdom L.nmE (L.cgFn R) T).filter
    (keysFo (Link.eqSOnce E) (L.kfPOnce E C)) else none

/-- `Link.fnK`, which computes the lists of the sorts once. -/
def Link.fnKOnce (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  let E := Thunk.mk fun _ => L.eqList R
  let C := Thunk.mk fun _ => L.clList R
  L.fnKOf R (Thunk.mk fun _ => L.kfOkOf R E C) E C T

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.kfOkAt_eq_once : @Link.kfOkAt = @Link.kfOkAtOnce := rfl

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.kfOk_eq_once : @Link.kfOk = @Link.kfOkOnce := rfl

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.fnK_eq_once : @Link.fnK = @Link.fnKOnce := rfl

mutual
/-- A type whose values are the same where they are lowered to one value, if those of its data types
are: scalars, data types, and tuples of such types. -/
def toldParts : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .ADTType _ _ => true
  | .TupleType Ts => toldPartsL Ts
  | _ => false
/-- `toldParts` of each type. -/
def toldPartsL : List Ty → Bool
  | [] => true
  | T :: Ts => toldParts T && toldPartsL Ts
end

/-- The values of the erased type `T` are the same where they are lowered to one value (`ToldTy`): it is built of
scalars by tuples and data types, also of sorts with an equality of their own. -/
def toldB (P : Program) (T : Ty) : Bool :=
  toldParts T && covB (pCs P) (pSs P) (fun _ _ Fs => toldPartsL (erase_all Fs)) T

/-- The kind of the results of function values of the type `T` that are lowered along the type: sets,
maps and datatypes with function values inside, at any depth, and other datatypes of `kf`. -/
def Link.lowK (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  if collFn L.μ R.fo T && L.kfNoFin R then (L.fnK R T).filter LK.noFinKeys else none

/-- The instances of the sorts of the input (`Link.ins`), with those whose values are elements of sets
and maps, and with the types of results that are lowered along them. -/
def Link.ds (L : Link) (R : InputRead) : Insts :=
  { L.ins R with has := L.elemData R, rich := L.richAt R, low := L.lowK R }

/-- `Link.ds` for the lists `E` and `C` of sorts, where `ok` is `Link.kfOk`. -/
def Link.dsOf (L : Link) (R : InputRead) (ok : Thunk Bool) (E C : Thunk (List Id)) : Insts :=
  let kd := Thunk.mk fun _ => L.kdOk R
  let nf := Thunk.mk fun _ => L.kfNoFin R
  { L.ins R with
    has := fun s => L.dataKind R s && (L.srt s == s && L.nm s [] == s && (L.instTargs R s).isEmpty) &&
      E.get.contains s && fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s []) [])
    rich := fun s tps => L.kdom s tps && richIn L.μ s tps && kd.get && L.rich (L.nmE s tps) &&
      E.get.contains (L.nmE s tps)
    low := fun T => if collFn L.μ R.fo T && nf.get then (L.fnKOf R ok E C T).filter LK.noFinKeys else none }

/-- `Link.ds`, which computes the lists of the sorts once. -/
def Link.dsOnce (L : Link) (R : InputRead) : Insts :=
  let E := Thunk.mk fun _ => L.eqList R
  let C := Thunk.mk fun _ => L.clList R
  L.dsOf R (Thunk.mk fun _ => L.kfOkOf R E C) E C

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.ds_eq_once : @Link.ds = @Link.dsOnce := rfl

mutual
/-- The kind says what its values are lowered to, also inside tuples, sets and maps: none is `.any`. -/
def knownK : LK → Bool
  | .any => false
  | .tuple ks | .tupd _ ks => knownKs ks
  | .mset _ k => knownK k
  | .mmap _ _ a b => knownK a && knownK b
  | _ => true
/-- `knownK` of each kind. -/
def knownKs : List LK → Bool
  | [] => true
  | k :: ks => knownK k && knownKs ks
end

mutual
/-- The values of the type hold function values inside tuples, sets or maps, or are some. -/
def fnInside : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ => fnInside T
  | .TupleType Ts => fnInsides Ts
  | .SetType A => fnInside A
  | .MapType A B => fnInside A || fnInside B
  | _ => false
/-- `fnInside` of one of the types. -/
def fnInsides : List Ty → Bool
  | [] => false
  | T :: Ts => fnInside T || fnInsides Ts
end

/-- `instKinds`, where the parameters and the result with function values inside tuples, sets or maps
are of the kinds of their types, at the instance, with the codes of these (`argK`), and so are those of
a type parameter that is a datatype or a tuple at the instance, of datatypes at type arguments, whose fields are given
to functions at the same arguments, and of types that
hold datatypes whose values are lowered along the types of their fields, of datatypes that hold function
values, and next to quotients, all of them. -/
def Link.kindsAt (L : Link) (R : InputRead) (f : Id) (ks : List LK) (k : LK) : List LK × LK :=
  let (ks, k) := L.instKinds R f ks k
  match lookup_fun R.funs (L.fn f) with
  | .Ok (.FunDef _ tps _ pts ret _) =>
    if ks.length != pts.length then (ks, k) else
    let σ := fun a => (tps.zip ((L.θs.lookup f).getD [])).lookup a
    let atData : Ty → Bool := fun
      | .TypeParameter a => (σ a).any (· matches .ADTType _ _ | .TupleType _)
      | .ADTType _ Ts => !Ts.isEmpty
      | _ => false
    -- (and those that hold datatypes whose values are lowered along the types of their fields)
    let holdsRich (T : Ty) : Bool := (typeDatas 100 (esubst σ T)).any fun
      | .ADTType s Us => L.rich (L.nmE s Us)
      | _ => false
    -- (and datatypes at types of functions, or with fields of functions, whose kinds the values of the fields need)
    let holdsFns : Ty → Bool := fun
      | .ADTType s Us => !(fnTysIn (esubst σ (.ADTType s Us))).1.isEmpty || R.ctors.any fun
        | .Constructor _ s' fs => s' == s && (param_types fs).any isFnTy
      | _ => false
    let atTy : LK → Ty → LK := fun k T =>
      if knownK k || !(fnInside T || atData T || holdsRich T || holdsFns T || L.quots.isSome) then k else
      let k' := argK L.τ (L.ds R) (L.cg R) (esubst σ T)
      if knownK k' then k' else k
    -- the propositions that a predicate gives are of the kind of any value
    ((ks.zip pts).map fun (k, T) => atTy k T, if R.props.contains (L.fn f) then k else atTy k ret)
  | _ => (ks, k)

theorem lowK_coll {L : Link} {R : InputRead} {T : Ty} {k : LK} (h : (L.ds R).lowOf T = some k) :
    collFn L.μ R.fo T = true := by
  have h := (Insts.lowOf_low h).1
  simp only [Link.ds, Link.lowK] at h
  split at h
  · next hc => exact (Bool.and_eq_true_iff.mp hc).1
  · cases h

theorem lowK_spec {L : Link} {R : InputRead} {T : Ty} {k : LK} (h : (L.ds R).lowOf T = some k) :
    L.fnK R T = some k := by
  have h := (Insts.lowOf_low h).1
  simp only [Link.ds, Link.lowK] at h
  split at h
  · exact (Option.filter_eq_some_iff.mp h).1
  · cases h

/-- The kinds of the results that are lowered along their types have no maps over Booleans or
bit-vectors, nor have the fields of the datatypes of `kf`. -/
theorem lowK_noFin {L : Link} {R : InputRead} {T : Ty} {k : LK} (h : (L.ds R).lowOf T = some k) :
    k.noFinKeys = true ∧ L.kfNoFin R = true := by
  have h := (Insts.lowOf_low h).1
  simp only [Link.ds, Link.lowK] at h
  split at h
  · next hc =>
    exact ⟨(Option.filter_eq_some_iff.mp h).2, (Bool.and_eq_true_iff.mp hc).2⟩
  · cases h

/-- The typing symbol of the query whose type is the one that the result of the uninterpreted
function that `f` names (`Link.unintTyOf`) refines, of the kind of the results of the applications of
`f` (`symKind`): the lowering of the refinements of the calls of `f` assumes it of their results
(`LSig.rtyp`), as Inox does. -/
def Link.rtypOf (L : Link) (R : InputRead) (f : Id) : Option Id :=
  match L.unintTyOf R f, L.ψ.lookup f with
  | some (.PiType _ U), some g =>
    match (L.appTy R g).bind (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R)) with
    | some (_, k) =>
      if argTyOk R.ctors R.sorts (baseTy U) then
        L.tys.findSome? fun (t, _, _) => match L.tys.find? (·.1 == t) with
          | some (_, k', U') =>
            if symKind k' (((L.resCode g).map LK.code).getD k) && tyEq 100 U' (baseTy U) &&
                L.fnKindOk R U' (((L.resCode g).map LK.code).getD k) then some t
            else none
          | _ => none
      else none
    | none => none
  | _, _ => none

/-- The types of the elements of the sets, and of the keys and the values of the maps, of
arguments of function values: those whose values the lowering keeps as they are. -/
def primElTy : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType => true
  | .BVType s w => !s && decide (0 < w)
  | .RefinementType _ T _ => primElTy T
  | _ => false

mutual
/-- A type of values without function values that an argument of a function value may be, whose
kind (`valK`) carries the typing of its values: scalars, a type parameter that `τ` wraps, a sort
of the plain sorts `S` at its type arguments `A`, sets and maps of such types that `ekOf` has a kind
for (maps with `countless` keys) and `fo` says are first-order, first-order values of datatypes that are lowered along the types of
their fields, and refinements, tuples and dependent tuples of such types. -/
def argL (S : List Id) (A : Insts) (τ : List (Id × Id)) (ds : Insts)
    (fo : Ty → Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .RoundingModeType => true
  | .FPType e m => decide (1 ≤ e) && decide (2 ≤ m)
  | .BVType _ w => decide (0 < w)
  | .TypeParameter a => (τ.lookup a).isSome
  | .ADTType s Us => S.contains (A.name s Us) && A.sort (A.name s Us) == s &&
    tysEqB Us (A.targs (A.name s Us)) && A.eqTyped (A.name s Us) || ds.rich s Us && fo (.ADTType s Us)
  | .RefinementType _ T _ => argL S A τ ds fo T
  | .TupleType Ts => argLs S A τ ds fo Ts
  | .SigmaType ps U => argLps S A τ ds fo ps && argL S A τ ds fo U
  | .SetType E => (ekOf τ ds E).isSome && fo (.SetType E) && argL S A τ ds fo E
  | .MapType E F => (ekOf τ ds E).isSome && (ekOf τ ds F).isSome && countless (erase E) &&
    fo (.MapType E F) && argL S A τ ds fo E && argL S A τ ds fo F
  | _ => false
/-- `argL` of each type. -/
def argLs (S : List Id) (A : Insts) (τ : List (Id × Id)) (ds : Insts)
    (fo : Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => argL S A τ ds fo T && argLs S A τ ds fo Ts
/-- `argL` of the type of each parameter. -/
def argLps (S : List Id) (A : Insts) (τ : List (Id × Id)) (ds : Insts)
    (fo : Ty → Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => argL S A τ ds fo T && argLps S A τ ds fo ps
end

/-- The function values of the kind `k`, those of a dispatcher, are of the erased type `U`. -/
def Link.fnAt (L : Link) (R : InputRead) (k : LK) (U : Ty) : Bool :=
  match k with
  | .code g | .fn g _ => match L.appTy R g with
    | some T => Inox.Lowered.tyEq 100 U (erase T)
    | none => false
  | _ => false

/-- The instance `i` is one of `S`, of the datatype `s` at the type arguments `tps`. -/
def Link.instAt (L : Link) (R : InputRead) (S : List Id) (i s : Id) (tps : List Ty) : Bool :=
  S.contains i && s == L.srt i && Inox.Lowered.tysEqB tps (erase_all (L.instTargs R i))

/-- The sorts whose values have a first-order kind: those of `plainSorts`, and those whose equality
the lowering keeps. -/
def Link.foE (L : Link) (R : InputRead) (i : Id) : Bool :=
  (L.plainSorts R).contains i || (L.eqList R).contains i

/-- The instances of sorts whose values are of one class where they are lowered to equal values (`ck`). -/
def Link.classSorts (L : Link) (R : InputRead) : List Id :=
  filterFix (fun S i => ckSort R.program (L.foE R) (L.fnAt R) (L.instAt R S)
    (L.ctorKinds R) i (L.srt i) (erase_all (L.instTargs R i))) ((L.instIds R).length + 1)
      (L.instIds R)

/-- Values of the kind `k` and the erased type `U` that are lowered to equal values are of one
class. -/
def Link.classOk (L : Link) (R : InputRead) (k : LK) (U : Ty) : Bool :=
  ck R.ctors R.sorts (L.foE R) (L.fnAt R) (L.instAt R (L.classSorts R)) k U

theorem instAt_ok {L : Link} {R : InputRead} {i s : Id} {tps : List Ty}
    (h : L.instAt R (L.classSorts R) i s tps = true) :
    ckSort R.program (L.foE R) (L.fnAt R) (L.instAt R (L.classSorts R))
      (L.ctorKinds R) i s tps = true := by
  simp only [Link.instAt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rw [Inox.Lowered.tysEqB_eq h.2, h.1.2]
  exact List.all_eq_true.mp (filterFix_all (by simp)) i h.1.1

/-- The instances of sorts whose values are of one class where they are lowered to equal values, with fields whose
values are the same where they are lowered to one value (`ckT`). -/
def Link.classSortsT (L : Link) (R : InputRead) : List Id :=
  filterFix (fun S i => ckTSort R.program (L.foE R) (L.fnAt R) (L.instAt R (L.classSorts R)) (L.instAt R S)
    (toldB R.program) (L.ctorKinds R) i (L.srt i) (erase_all (L.instTargs R i))) ((L.instIds R).length + 1)
      (L.instIds R)

/-- `Link.classOk`, also of datatypes and tuples that hold values of types whose values are the same where they are
lowered to one value (`toldB`), such as the bags of an encoded input. -/
def Link.classOkT (L : Link) (R : InputRead) (k : LK) (U : Ty) : Bool :=
  ckT R.ctors R.sorts (L.foE R) (L.fnAt R) (L.instAt R (L.classSorts R)) (L.instAt R (L.classSortsT R))
    (toldB R.program) k U

theorem instAtT_ok {L : Link} {R : InputRead} {i s : Id} {tps : List Ty}
    (h : L.instAt R (L.classSortsT R) i s tps = true) :
    ckTSort R.program (L.foE R) (L.fnAt R) (L.instAt R (L.classSorts R)) (L.instAt R (L.classSortsT R))
      (toldB R.program) (L.ctorKinds R) i s tps = true := by
  simp only [Link.instAt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  rw [Inox.Lowered.tysEqB_eq h.2, h.1.2]
  exact List.all_eq_true.mp (filterFix_all (by simp)) i h.1.1

/-- `argL` of the plain sorts. -/
def Link.argP (L : Link) (R : InputRead) (T : Ty) : Bool :=
  argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo T

/-- The datatype `s` at the type arguments `Us` is one of `kd`, whose values are lowered along the types of their
fields, and its values are the same where they are lowered to one value (`toldB`). Its sort may have an equality
of its own, which has the types of the fields. -/
def Link.toldArg (L : Link) (R : InputRead) (s : Id) (Us : List Ty) : Bool :=
  L.kdom s Us && L.kdOk R && toldB R.program (erase (.ADTType s Us)) &&
    L.kd.all fun q => eqCovB R.program (erase (.ADTType q.1 q.2))

/-- A map over Booleans or bit-vectors (`finTag`) that an argument of a function value may be: its
keys and values are of `Link.argP`, its values are first-order types without maps over finite keys
(`InputRead.fo`), and the map is first-order. Such a map is lowered to a table (`tabAt`). -/
def Link.argT (L : Link) (R : InputRead) (A B : Ty) : Bool :=
  finTag (erase A) && L.argP R A && L.argP R B && R.fo B &&
    foTy R.sorts (foSorts R.ctors R.sorts) (erase (.MapType A B))

mutual
/-- A type of values that an argument of a function value may be, with function values inside, whose
kind (`argK`) carries the typing of its values: a type of `argL`, a type of function values that
`Link.cg` gives a graph, a sort of `cloSorts` at the type arguments of its instance, a datatype of `kf`
at its type arguments, one of `Link.toldArg`, and tuples of such types, sets of them, and maps of primitive keys to them, where the kinds of their elements give
their classes (`classOk`, and `classOkT` at the datatypes). -/
def Link.argN (L : Link) (R : InputRead) : Ty → Bool
  | .FunctionType As B => (fnTyGraph (L.cg R) (.FunctionType As B)).isSome
  | .PiType ps B => (fnTyGraph (L.cg R) (.PiType ps B)).isSome
  | .RefinementType _ T _ => L.argN R T
  | .TupleType Ts => L.argNs R Ts
  | .SetType E => L.argP R (.SetType E) || (ekOf L.τ (L.ds R) (.SetType E)).isNone &&
      L.argN R E && L.classOk R (argK L.τ (L.ds R) (L.cg R) E) (erase E)
  | .MapType A B => L.argP R (.MapType A B) || (ekOf L.τ (L.ds R) (.MapType A B)).isNone &&
      L.argP R A && (keyTy (erase A) && countless (erase A)) && L.argN R B &&
        L.classOk R (argK L.τ (L.ds R) (L.cg R) B) (erase B) || L.argT R A B
  | .ADTType s Us => L.argP R (.ADTType s Us) ||
      (L.cloArg R (.ADTType s Us) || L.kfOk R && L.kfdom s Us) &&
        L.classOkT R (.data (L.nm s (erase_all Us))) (erase (.ADTType s Us)) || L.toldArg R s Us
  | T => L.argP R T
/-- `argN` of each type. -/
def Link.argNs (L : Link) (R : InputRead) : List Ty → Bool
  | [] => true
  | T :: Ts => L.argN R T && L.argNs R Ts
end

mutual
/-- What `argN` asks, over what it reads of the link and of the input: `P` for `argP`, `F` for the types of
`cg`, `K` for the types that `ekOf` gives no kind, `C` for `classOk` at the kind of the type, and `D` for the
datatypes. Two links that give the same functions have the same `argN` by definition. -/
def argG (P F K C : Ty → Bool) (D : Id → List Ty → Bool) (M : Ty → Ty → Bool) : Ty → Bool
  | .FunctionType As B => F (.FunctionType As B)
  | .PiType ps B => F (.PiType ps B)
  | .RefinementType _ T _ => argG P F K C D M T
  | .TupleType Ts => argGs P F K C D M Ts
  | .SetType E => P (.SetType E) || K (.SetType E) && argG P F K C D M E && C E
  | .MapType A B => P (.MapType A B) || K (.MapType A B) &&
      P A && (keyTy (erase A) && countless (erase A)) && argG P F K C D M B && C B || M A B
  | .ADTType s Us => P (.ADTType s Us) || D s Us
  | T => P T
/-- `argG` of each type. -/
def argGs (P F K C : Ty → Bool) (D : Id → List Ty → Bool) (M : Ty → Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => argG P F K C D M T && argGs P F K C D M Ts
end

/-- `argN` as an instance of `argG`. -/
def Link.argR (L : Link) (R : InputRead) (T : Ty) : Bool :=
  argG (L.argP R) (fun T => (fnTyGraph (L.cg R) T).isSome) (fun T => (ekOf L.τ (L.ds R) T).isNone)
    (fun T => L.classOk R (argK L.τ (L.ds R) (L.cg R) T) (erase T))
    (fun s Us => (L.cloArg R (.ADTType s Us) || L.kfOk R && L.kfdom s Us) &&
      L.classOkT R (.data (L.nm s (erase_all Us))) (erase (.ADTType s Us)) ||
        L.toldArg R s Us) (L.argT R) T

mutual
theorem argR_eq (L : Link) (R : InputRead) : ∀ T : Ty, L.argR R T = L.argN R T
  | .RefinementType _ T _ => by
    have h := argR_eq L R T; unfold Link.argR at h ⊢; simp only [argG, Link.argN, h]
  | .TupleType Ts => by
    have h := argRs_eq L R Ts; unfold Link.argR; simp only [argG, Link.argN, h]
  | .SetType E => by
    have h := argR_eq L R E; unfold Link.argR at h ⊢; simp only [argG, Link.argN, h]
  | .MapType A B => by
    have h := argR_eq L R B; unfold Link.argR at h ⊢; simp only [argG, Link.argN, h]
  | .FunctionType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    unfold Link.argR; simp only [argG, Link.argN]
  | .ADTType _ _ => by unfold Link.argR; simp only [argG, Link.argN, Bool.or_assoc]
theorem argRs_eq (L : Link) (R : InputRead) : ∀ Ts : List Ty,
    argGs (L.argP R) (fun T => (fnTyGraph (L.cg R) T).isSome) (fun T => (ekOf L.τ (L.ds R) T).isNone)
      (fun T => L.classOk R (argK L.τ (L.ds R) (L.cg R) T) (erase T))
      (fun s Us => (L.cloArg R (.ADTType s Us) || L.kfOk R && L.kfdom s Us) &&
        L.classOkT R (.data (L.nm s (erase_all Us))) (erase (.ADTType s Us)) ||
          L.toldArg R s Us) (L.argT R) Ts = L.argNs R Ts
  | [] => by simp only [argGs, Link.argNs]
  | T :: Ts => by
    have h := argR_eq L R T; unfold Link.argR at h
    simp only [argGs, Link.argNs, h, argRs_eq L R Ts]
end

theorem argLps_append {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool} {U : Ty} :
    ∀ ps : List Param, argLs S A τ ds fo (param_types ps ++ [U]) = (argLps S A τ ds fo ps && argL S A τ ds fo U)
  | [] => by simp [param_types, argLs, argLps]
  | .Param _ _ :: ps => by
    simp only [param_types, List.cons_append, argLs, argLps, argLps_append ps, Bool.and_assoc]

theorem argL_sigma {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool} {ps : List Param}
    {U : Ty} (h : argL S A τ ds fo (.SigmaType ps U) = true) :
    argLs S A τ ds fo (param_types ps ++ [U]) = true := by
  rw [argLps_append]; simpa only [argL] using h

/-- A type of `primElTy` without refinements. -/
def primKeyTy : Ty → Bool
  | .RefinementType _ _ _ => false
  | T => primElTy T

theorem primKeyTy_spec {T : Ty} (h : primKeyTy T = true) :
    primElTy T = true ∧ ∀ cs ss, argTyOk cs ss T = true := by
  cases T <;> simp_all [primKeyTy, primElTy, argTyOk, argTyOk0]

/-- The types of sets and maps that the typing symbols of the query decide at their lowerings: of
primitive elements, maybe refined, primitive keys without refinements that are `countless`, as the SMT
value of a map says nothing of a key of the default, and refinements of such types by predicates that type check, with
the instances that `gt` gives, and make closures that the semantics admits (`lamsPure`). -/
def collTy (gt : Expr → List (Callee × List Ty × List Ty × Ty)) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .RefinementType x B p => collTy gt cs ss B && lamsPure cs ss (gt p) [] [(x, B)] p &&
    match tcE cs ss (gt p) [] [(x, B)] p with
    | some .BooleanType => (fvE p).all fun z => (ibVarTy [(x, B)] z).isSome
    | _ => false
  | .SetType E => primElTy E
  | .MapType K V => primKeyTy K && countless (erase K) && primElTy V
  | _ => false

/-- The types of sets and maps without refinements. -/
def freeColl : Ty → Bool
  | .SetType E => primKeyTy E
  | .MapType K V => primKeyTy K && primKeyTy V
  | _ => false

/-- The types of parameters of whose values Inox types all: of `argTyOk`, or of `freeColl`. -/
def freeArg (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  argTyOk cs ss T || freeColl T

/-- The parameters of the type `T` whose typing the query's typing symbol of `T` decides at their
lowerings: those of types of `argL`, with refinements anywhere in them, whose values keep no sets
or maps, whose elements have an order that their lowerings don't keep, and of the types of sets and
maps of `collTy`. The values of `T` are of the kind of those of its erasure, which the link types them
by. The datatypes in the first are those of `Link.plainSorts`: none of `Insts.rich`. -/
def Link.decTy (L : Link) (R : InputRead) (T : Ty) : Bool :=
  argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo T &&
    ((argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo (erase T) &&
        LK.eqB (valK L.τ (L.ds R) (erase T)) (valK L.τ (L.ds R) T)) &&
      (tcvTyC false R.sorts (tcvSortsC false R.ctors R.sorts) (erase T) &&
          argL (L.plainSorts R) (L.ins R) L.τ {} R.fo T || collTy R.stepGt R.ctors R.sorts T))

/-- A type of a parameter of function values whose arguments are function values that a graph
of `fg` applies: a type of function values, of any parameters and result. -/
def fnArg (fg : List (Ty × Id)) (T : Ty) : Bool :=
  (fnTyGraph fg T).isSome && isArrow T

theorem fnArg_spec {fg : List (Ty × Id)} {T : Ty} (h : fnArg fg T = true) :
    (∃ g, fnTyGraph fg T = some g) ∧ isArrow T = true := by
  simpa only [fnArg, Bool.and_eq_true, Option.isSome_iff_exists] using h

/-- The function values of the type `T`, without its contracts, are applied by a function of the
link: a graph of `fg`, or a dispatcher of their codes (`cg`). -/
def Link.fnPar (L : Link) (R : InputRead) (T : Ty) : Bool :=
  fnArg L.fg (erase T) || fnArg (L.cg R) (erase T)

/-- The kind of the values of a parameter of the type `T` of an uninterpreted function, whose codes
applications take without the contracts of the parameters (`plainTy`). -/
def Link.parKind (L : Link) (R : InputRead) (T : Ty) : LK :=
  paramKind L.τ (L.ds R) L.fg (L.cg R) (erase T)

/-- The types of parameters of whose values Inox types all: those of `freeArg`, and those of
function values that Inox types at the erased type, whose contracts are all on the parameters of
functions (`freeFnTy`). -/
def Link.freePar (L : Link) (R : InputRead) (T : Ty) : Bool :=
  freeArg R.ctors R.sorts T || L.fnPar R T && L.argTyped R (erase T) && freeFnTy R.total T

/-- The parameters of the type `T` of function values whose typing the query's typing symbol of `T`
decides at their lowerings: those that Inox types at the erased type, that a dispatcher applies the
codes of, and whose contracts, at any depth, say the same of all values of one class (`ctOk`). -/
def Link.decFn (L : Link) (R : InputRead) (T : Ty) : Bool :=
  L.fnPar R T && L.argTyped R (erase T) && (fnTyGraph (L.cg R) T).isSome && L.fnKindOk R T (L.parKind R T) &&
    ctOk R.ctors R.sorts (instL (tyGtU R T)) R.total (!R.exact) (!R.extEq) T

mutual
/-- The type `T` is one of maps of keys that are or hold sets or maps, or of sets, tuples and maps of
such values: two such keys are of one SMT value where they have the same members, if they store the
same types too. -/
def collKeys (ss : List ADTSort) (tc : List Id) : Ty → Bool
  | .MapType A B => !tcvTyC false ss tc (erase A) || collKeys ss tc B
  | .SetType A => collKeys ss tc A
  | .TupleType Ts => collKeyss ss tc Ts
  | .RefinementType _ T _ => collKeys ss tc T
  | _ => false
/-- `collKeys` of one of the types. -/
def collKeyss (ss : List ADTSort) (tc : List Id) : List Ty → Bool
  | [] => false
  | T :: Ts => collKeys ss tc T || collKeyss ss tc Ts
end

/-- The type of the parameter of the typing symbol of the type `T`, where the symbol says that the
lowerings that it holds of are of this type (`Mng.ty`): for the types that `sy` gives one, those of
`collKeys`, those of elements, and maps over keys of a kind of tables (`tabElemK`), so that the
symbol can guard quantifiers (`guardUp_ek`, `guardUp_tab`). -/
def Link.symTy (L : Link) (R : InputRead) (T : Ty) : Option Ty :=
  match (L.sy.find? fun (U, _) => tyBeq U T) with
  | some (_, A) => some A
  | none =>
    if collKeys R.sorts (tcvSortsC false R.ctors R.sorts) T || (ekOf L.τ (L.ds R) T).isSome ||
        (tabElemK L.τ (L.ds R) T).isSome then
      some (lowTy L.τs L.μ T)
    else none

/-- The parameters of the type `T` of sets, maps and tuples that hold function values whose typing the
query's typing symbol of `T` decides at their lowerings: whose contracts, at any depth, say the same of
all values of one class (`deepOk`), whose values Inox types at the erased type (`deepTy`) and have the
kind of those of this type, and none of whose function values are of a type that the query quantifies
over (`noDflt`). -/
def Link.decDeep (L : Link) (R : InputRead) (T : Ty) : Bool :=
  !L.decTy R T && !isFnTy T && !R.total && (fnTyGraph (L.cg R) T).isNone &&
    deepOk R.ctors R.sorts (instL (tyGtU R T)) R.total (!R.exact) (!R.extEq) T &&
    HasTyOk R.sorts T && hasTyFieldsB R.program && deepTy R.ctors R.sorts (erase T) &&
    noDflt R.ctors R.sorts L.jfTy (erase T) &&
    LK.eqB (argK L.τ (L.ds R) (L.cg R) (erase T)) (argK L.τ (L.ds R) (L.cg R) T) &&
    eqCovB R.program (erase T)

/-- The typing symbol of the query that says of the lowered argument of a parameter of the type `T`
that the argument is of `T`, for types of `Link.decTy`, `Link.decFn` or `Link.decDeep` that mention no variable: none
for the types of whose values Inox types all (`Link.freePar`). -/
def Link.paramSym (L : Link) (R : InputRead) (T : Ty) : Option (Option Id) :=
  if L.freePar R T then some none
  else if (L.decTy R T || L.decFn R T || L.decDeep R T) && closedIn 1000 [] T then
    (L.tys.findSome? fun (t, _, _) => match L.tys.find? (·.1 == t) with
      | some (_, k, U) => if (k.eqB (L.parKind R T) || L.decFn R T && symKind k (L.parKind R T)) &&
          tyAlpha U T && (!L.decDeep R T || (L.symTy R U).isSome) then some t else none
      | _ => none).map some
  else none

theorem paramSym_none {L : Link} {R : InputRead} {T : Ty} (h : L.paramSym R T = some none) :
    L.freePar R T = true := by
  unfold Link.paramSym at h
  split at h
  · assumption
  · split at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨_, -, h⟩ := h
      cases h
    · cases h

theorem paramSym_some {L : Link} {R : InputRead} {T : Ty} {t : Id}
    (h : L.paramSym R T = some (some t)) :
    L.freePar R T = false ∧ closedIn 1000 [] T = true ∧
      ∃ g k U, L.tys.find? (·.1 == t) = some (g, k, U) ∧ tyAlpha U T = true ∧
        (L.decFn R T = true ∧ symKind k (L.parKind R T) = true ∨
          L.decTy R T = true ∧ k = L.parKind R T ∨
          L.decDeep R T = true ∧ ∃ A, L.symTy R U = some A) := by
  unfold Link.paramSym at h
  split at h
  · cases h
  · next hn =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      simp only [Option.map_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, h, rfl⟩ := h
      obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some h
      simp only at he
      split at he
      · next g k U hf =>
        split at he
        · next hk =>
          cases he
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
          refine ⟨by simpa using hn, hc.2, g, k, U, hf, hk.1.2, ?_⟩
          rcases hk.1.1 with hk1 | hk1
          · obtain rfl := LK.eqB_eq _ _ hk1
            rcases hc.1 with (h | h) | h
            · exact .inr (.inl ⟨h, rfl⟩)
            · exact .inl ⟨h, by simp [symKind, like_refl]⟩
            · rw [h] at hk
              exact .inr (.inr ⟨h, Option.isSome_iff_exists.mp (by simpa using hk.2)⟩)
          · exact .inl hk1
        · cases he
      · cases he
    · cases h

/-- What `f` gives of each of the types `Ts`, if it gives something of each. -/
def symsBy (f : Ty → Option (Option Id)) : List Ty → Option (List (Option Id))
  | [] => some []
  | T :: Ts => match f T, symsBy f Ts with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- The typing symbols of the parameters of the types `Ts`, if they have them. -/
def Link.paramSyms (L : Link) (R : InputRead) (Ts : List Ty) : Option (List (Option Id)) :=
  symsBy (L.paramSym R) Ts

/-- The typing symbols of the parameters of the uninterpreted function that `f` names
(`Link.unintTyOf`), where its result is a refinement and some of its parameters have refinements
(`LSig.uguard`). Unrefined results are not guarded by parameter domain checks (#827). -/
def Link.uguardOf (L : Link) (R : InputRead) (f : Id) : Option (List (Option Id)) :=
  match L.unintTyOf R f with
  | some (.PiType ps (.RefinementType _ _ _)) =>
    if R.total || (param_types ps).all (L.freePar R) then none
    else L.paramSyms R (param_types ps)
  | _ => none

/-- The typing symbol `t` of the query is also `true` of the function values whose typing isn't
determined to fail (`typingGB`). The symbols of the types of function values that guard the
refinements of the results of uninterpreted functions (`Link.uguardOf`) are not: the input says that
these refinements hold only of arguments that are of the types of the parameters. -/
def Link.opn (L : Link) (R : InputRead) (t : Id) : Bool :=
  !((L.tys.find? (·.1 == t)).any fun (_, _, T) => isFnTy T) ||
    !(L.υ.map Prod.fst).any fun f => (L.uguardOf R f).any (·.contains (some t))

/-- What the typing symbol `t` of the query means (`typingGB`). -/
def Link.mng (L : Link) (R : InputRead) (t : Id) : Mng :=
  { opn := L.opn R t, ty := (L.tys.find? (·.1 == t)).bind fun (_, _, T) => L.symTy R T }

theorem mng_ty {L : Link} {R : InputRead} {t t' : Id} {k : LK} {T A : Ty}
    (hf : L.tys.find? (·.1 == t) = some (t', k, T)) (h : (L.mng R t).ty = some A) :
    L.symTy R T = some A := by
  simpa only [Link.mng, hf, Option.bind_some] using h

/-- The typing symbols of the link that are also `true` of the function values whose typing isn't
determined to fail (`Link.opn`). -/
def Link.openTys (L : Link) (R : InputRead) : List (Id × LK × Ty) :=
  L.tys.filter fun t => L.opn R t.1

theorem openTys_find {L : Link} {R : InputRead} {g g0 : Id} {k : LK} {T : Ty}
    (h : (L.openTys R).find? (·.1 == g) = some (g0, k, T)) :
    L.tys.find? (·.1 == g) = some (g0, k, T) ∧ L.opn R g = true := by
  have he : g0 = g := by simpa using List.find?_some h
  have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some h)).2
  simp only [he] at hm
  refine ⟨?_, hm⟩
  rw [← h, Link.openTys, List.find?_filter]
  congr 1
  funext t
  by_cases ht : t.1 = g
  · subst ht; simp [hm]
  · simp [ht]

/-- A type of an argument of a function value that is no function value: a type of `argN`. -/
def Link.argC (L : Link) (R : InputRead) (T : Ty) : Bool := !isFnTy T && L.argN R T

/-- The type of a parameter of an uninterpreted function whose refinements of results the lowering
assumes: without its contracts (`plainTy`), one of the types of arguments of function values
(`Link.argC`), or of function values that the link applies (`Link.fnPar`). -/
def Link.refPar (L : Link) (R : InputRead) (T : Ty) : Bool :=
  L.argC R (erase T) || L.fnPar R T

/-- Body of `Link.restypOf`. -/
def Link.restypOfAux (L : Link) (R : InputRead) (f t : Id) : Bool :=
  match L.unintTyOf R f, L.ψ.lookup f, L.tys.find? (·.1 == t) with
  | some T, some g, some (_, k', U') =>
    match unintSigTys T, (L.appTy R g).bind (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R)) with
    | some (Ts, U), some (_, k) =>
      (closedIn 100 [] U || closedIn 100 [] (baseTy U) && tyAlpha U' (baseTy U)) &&
        (Ts.all (argAsIs (L.argTyped R) R.ctors R.sorts) ||
          (T matches .PiType _ (.RefinementType _ _ _)) && Ts.all (L.refPar R) &&
            (R.refinedAt (L.fn f) || Ts.all (L.freePar R) || (L.uguardOf R f).isSome)) &&
        symKind k' (((L.resCode g).map LK.code).getD k) &&
        L.fnKindOk R U' (((L.resCode g).map LK.code).getD k) &&
        (tyAlpha U' U || tyAlpha U' (baseTy U))
    | _, _ => false
  | _, _, _ => false

/-- The typing symbol `t` of the query holds of the results of the uninterpreted function that `f`
names (`Link.unintTyOf`): its type is the type of the results of `f`, a closed type, or the one that
this type refines, its kind is the kind of the results of the applications of `f` (`symKind`), and
either the arguments of the applications are of the types of the parameters of `f` (`argAsIs`), or
`f` has a refined result with parameters of `Link.refPar` guarded by `Link.uguardOf` (#827).
Stripping `L.inBs`, `L.ur`, `L.rf`, and `R.interps` keeps definitional equality on `Link.sig` and
`guardSortsOk` fast without unfolding `Link.argN`. -/
def Link.restypOf (L : Link) (R : InputRead) (f t : Id) : Bool :=
  Link.restypOfAux { L with inBs := [], ur := [], rf := [] } { R with interps := [] } f t

mutual
private theorem argN_inBs' (L : Link) (R : InputRead) : ∀ T : Ty,
    Link.argN { L with inBs := [], ur := [], rf := [] } R T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_inBs' L R T]
  | .TupleType Ts => by simp only [Link.argN, argNs_inBs' L R Ts]
  | .SetType E => by simp only [Link.argN, argN_inBs' L R E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_inBs' L R B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl
private theorem argNs_inBs' (L : Link) (R : InputRead) : ∀ Ts : List Ty,
    Link.argNs { L with inBs := [], ur := [], rf := [] } R Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_inBs' L R T, argNs_inBs' L R Ts]
end

mutual
private theorem argN_interps' (L : Link) (R : InputRead) : ∀ T : Ty,
    L.argN { R with interps := [] } T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_interps' L R T]
  | .TupleType Ts => by simp only [Link.argN, argNs_interps' L R Ts]
  | .SetType E => by simp only [Link.argN, argN_interps' L R E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_interps' L R B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl
private theorem argNs_interps' (L : Link) (R : InputRead) : ∀ Ts : List Ty,
    L.argNs { R with interps := [] } Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_interps' L R T, argNs_interps' L R Ts]
end

private theorem restypOfAux_inBs' (L : Link) (R : InputRead) (f t : Id) :
    Link.restypOfAux { L with inBs := [], ur := [], rf := [] } R f t = L.restypOfAux R f t := by
  have hu : Link.unintTyOf { L with inBs := [], ur := [], rf := [] } R f = L.unintTyOf R f := rfl
  have ha : ∀ g, Link.appTy { L with inBs := [], ur := [], rf := [] } R g = L.appTy R g := fun _ => rfl
  have hd : Link.ds { L with inBs := [], ur := [], rf := [] } R = L.ds R := rfl
  have hcg : Link.cg { L with inBs := [], ur := [], rf := [] } R = L.cg R := rfl
  have hrd : Link.resData { L with inBs := [], ur := [], rf := [] } R = L.resData R := rfl
  have hat : Link.argTyped { L with inBs := [], ur := [], rf := [] } R = L.argTyped R := rfl
  have hfk : ∀ U k, Link.fnKindOk { L with inBs := [], ur := [], rf := [] } R U k = L.fnKindOk R U k := fun _ _ => rfl
  have hrc : ∀ g, Link.resCode { L with inBs := [], ur := [], rf := [] } g = L.resCode g := fun _ => rfl
  have hfg : ({ L with inBs := [], ur := [], rf := [] } : Link).fg = L.fg := rfl
  have hjf : Link.jfTy { L with inBs := [], ur := [], rf := [] } = L.jfTy := rfl
  have hfnP : Link.fnPar { L with inBs := [], ur := [], rf := [] } R = L.fnPar R := by
    funext T; simp only [Link.fnPar, hcg, hfg]
  have hfp : Link.freePar { L with inBs := [], ur := [], rf := [] } R = L.freePar R := by
    funext T; simp only [Link.freePar, hfnP, hat]
  have hps : Link.plainSorts { L with inBs := [], ur := [], rf := [] } R = L.plainSorts R := rfl
  have hins : Link.ins { L with inBs := [], ur := [], rf := [] } R = L.ins R := rfl
  have hdt : Link.decTy { L with inBs := [], ur := [], rf := [] } R = L.decTy R := by
    funext T; simp only [Link.decTy, hps, hins, hd]
  have hpk : Link.parKind { L with inBs := [], ur := [], rf := [] } R = L.parKind R := by
    funext T; simp only [Link.parKind, hd, hcg, hfg]
  have hdfn : Link.decFn { L with inBs := [], ur := [], rf := [] } R = L.decFn R := by
    funext T; simp only [Link.decFn, hfnP, hat, hcg, hfk, hpk]
  have hdd : Link.decDeep { L with inBs := [], ur := [], rf := [] } R = L.decDeep R := by
    funext T; simp only [Link.decDeep, hdt, hcg, hd, hjf]
  have hst : Link.symTy { L with inBs := [], ur := [], rf := [] } R = L.symTy R := by
    funext T; simp only [Link.symTy, hd]
  have hpsy : Link.paramSym { L with inBs := [], ur := [], rf := [] } R = L.paramSym R := by
    funext T; simp only [Link.paramSym, hfp, hdt, hdfn, hdd, hpk, hst]
  have hpsyms : Link.paramSyms { L with inBs := [], ur := [], rf := [] } R = L.paramSyms R := by
    funext Ts; simp only [Link.paramSyms, hpsy]
  have hug : Link.uguardOf { L with inBs := [], ur := [], rf := [] } R f = L.uguardOf R f := by
    simp only [Link.uguardOf, hu, hfp, hpsyms]
  have hRef : Link.refPar { L with inBs := [], ur := [], rf := [] } R = L.refPar R := by
    funext T; simp only [Link.refPar, Link.argC, argN_inBs' L R, hfnP]
  have hfn : ({ L with inBs := [], ur := [], rf := [] } : Link).fn = L.fn := rfl
  unfold Link.restypOfAux
  simp only [hRef, hu, ha, hd, hcg, hrd, hat, hfp, hug, hfk, hrc, hfg, hfn]

private theorem restypOfAux_interps' (L : Link) (R : InputRead) (f t : Id) :
    L.restypOfAux { R with interps := [] } f t = L.restypOfAux R f t := by
  have hu : L.unintTyOf { R with interps := [] } f = L.unintTyOf R f := rfl
  have ha : ∀ g, L.appTy { R with interps := [] } g = L.appTy R g := fun _ => rfl
  have hd : L.ds { R with interps := [] } = L.ds R := rfl
  have hcg : L.cg { R with interps := [] } = L.cg R := rfl
  have hrd : L.resData { R with interps := [] } = L.resData R := rfl
  have hat : L.argTyped { R with interps := [] } = L.argTyped R := rfl
  have hfk : ∀ U k, L.fnKindOk { R with interps := [] } U k = L.fnKindOk R U k := fun _ _ => rfl
  have hhtf : hasTyFieldsB ({ R with interps := [] } : InputRead).program =
      hasTyFieldsB R.program := rfl
  have hfnP : L.fnPar { R with interps := [] } = L.fnPar R := by
    funext T; simp only [Link.fnPar, hcg]
  have hfp : L.freePar { R with interps := [] } = L.freePar R := by
    funext T; simp only [Link.freePar, hfnP, hat]
  have hps : L.plainSorts { R with interps := [] } = L.plainSorts R := rfl
  have hins : L.ins { R with interps := [] } = L.ins R := rfl
  have hsg : InputRead.stepGt { R with interps := [] } = R.stepGt := rfl
  have hfo : InputRead.fo { R with interps := [] } = R.fo := rfl
  have hdt : L.decTy { R with interps := [] } = L.decTy R := by
    funext T; simp only [Link.decTy, hps, hins, hd, hsg, hfo]
  have hpk : L.parKind { R with interps := [] } = L.parKind R := by
    funext T; simp only [Link.parKind, hd, hcg]
  have hgtu : ∀ T, tyGtU { R with interps := [] } T = tyGtU R T := fun _ => rfl
  have hdfn : L.decFn { R with interps := [] } = L.decFn R := by
    funext T; simp only [Link.decFn, hfnP, hat, hcg, hfk, hpk, hgtu]
  have heqc : ∀ T, eqCovB ({ R with interps := [] } : InputRead).program T =
      eqCovB R.program T := fun T => eqCovB_interps T
  have hdd : L.decDeep { R with interps := [] } = L.decDeep R := by
    funext T; simp only [Link.decDeep, hdt, hcg, hd, hgtu, hhtf, heqc]
  have hst : L.symTy { R with interps := [] } = L.symTy R := by
    funext T; simp only [Link.symTy, hd]
  have hpsy : L.paramSym { R with interps := [] } = L.paramSym R := by
    funext T; simp only [Link.paramSym, hfp, hdt, hdfn, hdd, hpk, hst]
  have hpsyms : L.paramSyms { R with interps := [] } = L.paramSyms R := by
    funext Ts; simp only [Link.paramSyms, hpsy]
  have hug : L.uguardOf { R with interps := [] } f = L.uguardOf R f := by
    simp only [Link.uguardOf, hu, hfp, hpsyms]
  have hRef : L.refPar { R with interps := [] } = L.refPar R := by
    funext T; simp only [Link.refPar, Link.argC, argN_interps' L R, hfnP]
  have hra : InputRead.refinedAt { R with interps := [] } = R.refinedAt := rfl
  unfold Link.restypOfAux
  simp only [hRef, hu, ha, hd, hcg, hrd, hat, hfp, hug, hfk, hra]

theorem restypOf_eq (L : Link) (R : InputRead) (f t : Id) :
    L.restypOf R f t = L.restypOfAux R f t := by
  unfold Link.restypOf
  rw [restypOfAux_interps', restypOfAux_inBs']

/-- The typing symbol of the query of the type that the result of the uninterpreted function that `f`
names refines (`Link.rtypOf`): one that says that every value is of its type, or else one that holds of
every result of `f` (`Link.restypOf`), whatever its arguments. It is irreducible, since the comparison of two
signatures (`Link.sig`) would unfold it. -/
@[irreducible] def Link.rtypSym (L : Link) (R : InputRead) (f : Id) : Option Id :=
  (L.rtypOf R f).or (match L.unintTyOf R f, L.uguardOf R f with
    | some (.PiType _ (.RefinementType _ B _)), none =>
      L.tys.findSome? fun (t, _, U') => if tyAlpha U' (baseTy B) && L.restypOf R f t then some t else none
    | _, _ => none)

/-- What `Link.rtypSym` finds. -/
theorem rtypSym_some {L : Link} {R : InputRead} {f t : Id} (h : L.rtypSym R f = some t) :
    L.rtypOf R f = some t ∨ L.uguardOf R f = none ∧ L.restypOf R f t = true := by
  unfold Link.rtypSym at h
  cases hr : L.rtypOf R f with
  | some t' => rw [hr] at h; exact .inl h
  | none =>
    rw [hr] at h
    rw [Option.none_or] at h
    split at h
    · next hg =>
      obtain ⟨⟨t1, k, U'⟩, -, he⟩ := List.exists_of_findSome?_eq_some h
      simp only at he
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true] at hc
        exact .inr ⟨hg, hc.2⟩
      · cases he
    · cases h

/-- The primitive types are of `argL`. -/
theorem argL_basicTy {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} {T : Ty}
    (h : basicTy T = true) : argL S A τ ds fo T = true := by
  cases T <;> simp_all [basicTy, argL]

theorem argL_isFnTy {S : List Id} {A : Insts} {τ : List (Id × Id)} {ds : Insts}
    {fo : Ty → Bool} :
    ∀ {T : Ty}, argL S A τ ds fo T = true → isFnTy T = false
  | .RefinementType _ T _, h => by
    simp only [argL] at h; simp only [isFnTy]; exact argL_isFnTy h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .ADTType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp_all [argL, isFnTy]

/-- The graphs of the link that apply function values. -/
def Link.fnGraphs (L : Link) (R : InputRead) : List Id :=
  (L.ψ.map (·.2) ++ L.ψr.map (·.2) ++ L.fg.map (·.2) ++ (L.cg R).map (·.2)).eraseDups

/-- The kinds whose values the typing symbol `t` of the query holds of (`LSig.valKinds`): for a
type of values without function values whose typing asks nothing of them beyond their sort, the kind
of the parameters of that type, and for a type of function values, those of the graphs of that type
whose function values Inox types (`Link.clTyped`), as a code and as a closure. -/
def Link.valKindsOf (L : Link) (R : InputRead) (t : Id) : List LK :=
  match L.tys.find? (·.1 == t) with
  | some (_, k', U) =>
    (if (argTyOk R.ctors R.sorts U || collPlain R.ctors R.sorts U) &&
        argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo U &&
        (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
        symKind k' (paramKind L.τ (L.ds R) L.fg (L.cg R) U) &&
        L.fnKindOk R U (paramKind L.τ (L.ds R) L.fg (L.cg R) U) then
      [paramKind L.τ (L.ds R) L.fg (L.cg R) U] else []) ++
    match U with
    | .FunctionType As _ => (L.fnGraphs R).flatMap fun g => match L.appTy R g with
      | some T => if tyEq 100 U (erase T) && L.clTyped R g then
          [LK.code g, LK.fn g As.length].filter fun k => symKind k' k && L.fnKindOk R U k else []
      | none => []
    | _ => []
  | none => []

/-- The typing symbol `t` of the query holds of the results of the applications of the function values that
`g` applies (`LSig.apptyp`): Inox types these function values (`Link.clTyped`) and their arguments
(`argAsIs`), so that it types the results, of the type of `t`. The query assumes it of the results of the
variables of function types, such as of those that are datatypes with invariants. -/
def Link.apptypOf (L : Link) (R : InputRead) (g t : Id) : Bool :=
  match L.tys.find? (·.1 == t), L.appTy R g with
  | some (_, k', U'), some (.FunctionType Ts U) =>
    let k := ((L.resCode g).map LK.code).getD (resKindF L.τ (L.ds R) L.fg (L.cg R) (L.resData R) U)
    L.clTyped R g && tyEq 100 U' (erase U) && symKind k' k && L.fnKindOk R U' k &&
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
      Ts.all fun T => argAsIs (L.argTyped R) R.ctors R.sorts T && tyEq 100 (erase T) T &&
        (!isFnTy T && L.argR R T || fnArg L.fg T || fnArg (L.cg R) T)
  | _, _ => false

theorem argC_argR (L : Link) (R : InputRead) (T : Ty) : (!isFnTy T && L.argR R T) = L.argC R T := by
  rw [argR_eq]; rfl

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
function `u`, without type parameters, of the parameter types `Ts` and of a result type `U` (up to
its refinements) of `keptTy`, on its distinct parameters. -/
def gfInfo (R : InputRead) (f : Id) : Option (Id × List Ty × Ty) :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef f0 [] ps _ _ (.UninterpretedCall u [] es)) =>
    if f0 == f && argsAreVars ps es && decide ps.Nodup then
      match R.unintTys.find? (·.1 == u) with
      | some (_, [], T) => match unintSigTys T with
        | some (Ts, U) =>
          if Ts.length == ps.length && Ts.all keptTy && keptTy (baseTy U) then some (u, Ts, U) else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- The function `f` of the input, without type parameters, of distinct parameters `ps` of the
types `Ts` and of the result type `U`. -/
def giInfo (R : InputRead) (f : Id) : Option (List Id × List Ty × Ty) :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef f0 [] ps Ts U _) =>
    if f0 == f && decide ps.Nodup && ps.length == Ts.length then some (ps, Ts, U) else none
  | _ => none

theorem giInfo_spec {R : InputRead} {f : Id} {ps : List Id} {Ts : List Ty} {U : Ty}
    (h : giInfo R f = some (ps, Ts, U)) :
    ∃ b, lookup_fun R.funs f = .Ok (.FunDef f [] ps Ts U b) ∧ ps.Nodup ∧ ps.length = Ts.length := by
  unfold giInfo at h
  split at h
  · next f0 ps0 Ts0 U0 b hl =>
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨⟨rfl, hnd⟩, hl'⟩ := hc
      exact ⟨b, hl, hnd, hl'⟩
    · cases h
  · cases h

/-- The name of the instance of the function `f` that calls at the type arguments `o` are lowered
at, or of the function where they are lowered alike whatever their type arguments are (`none`). -/
def Link.nameAt (L : Link) (f : Id) : Option (List Ty) → Option Id
  | some θ => L.fkey f θ
  | none => if L.plainFn f then some f else none

theorem nameAt_spec {L : Link} {f h : Id} {o : Option (List Ty)} (hk : L.nameAt f o = some h) :
    L.fn h = f ∧ L.θs.lookup h = o := by
  cases o with
  | some θ => exact fkey_spec hk
  | none =>
    simp only [Link.nameAt] at hk
    split at hk
    · next hp => cases hk; exact plainFn_spec hp
    · cases hk

/-- A chain of refinements of a type of `keptTy`: its base and its refinements, innermost
first. -/
def refChainB : Ty → Option (Ty × List (Id × Expr))
  | .RefinementType y t p => (refChainB t).map fun r => (r.1, r.2 ++ [(y, p)])
  | T => if keptTy T then some (T, []) else none

/-- The base of a chain of refinements is of `keptTy`. -/
theorem refChainB_kept : ∀ {T b : Ty} {rs : List (Id × Expr)}, refChainB T = some (b, rs) →
    keptTy b = true
  | T, b, rs, h => by
    cases T with
    | RefinementType y t p =>
      simp only [refChainB, Option.map_eq_some_iff] at h
      obtain ⟨⟨b', rs'⟩, h', he⟩ := h
      cases he
      exact refChainB_kept h'
    | _ =>
      simp only [refChainB] at h
      split at h
      · next hk => cases h; exact hk
      · cases h

/-- A chain of refinements of a type of `keptTy` isn't of function values. -/
theorem refChainB_isFnTy {T b : Ty} {rs : List (Id × Expr)} (h : refChainB T = some (b, rs)) :
    isFnTy T = false := by
  have key : ∀ (n : Nat) (T b : Ty) (rs : List (Id × Expr)), sizeOf T ≤ n →
      refChainB T = some (b, rs) → isFnTy T = false := by
    intro n
    induction n with
    | zero => intro T; cases T <;> simp
    | succ n ih =>
      intro T b rs hn h
      cases T <;> first
        | rfl
        | (simp [refChainB, keptTy] at h; done)
        | (rename_i y t p
           simp only [refChainB, Option.map_eq_some_iff] at h
           obtain ⟨⟨b', rs'⟩, h', -⟩ := h
           exact ih t b' rs' (by simp at hn; omega) h')
  exact key _ T b rs (Nat.le_refl _) h

/-- The type of a typing symbol of `L.tys` for a chain of refinements of a type of `keptTy`, at the
kind of that type. -/
def tysKept : Option (Id × LK × Ty) → Option Ty
  | some (_, k, T) => (refChainB T).bind fun r => if LK.eqB k (primK r.1) then some T else none
  | none => none

theorem tysKept_spec {q : Option (Id × LK × Ty)} {T b : Ty} {rs : List (Id × Expr)}
    (h : tysKept q = some T) (hb : refChainB T = some (b, rs)) :
    ∃ g, q = some (g, primK b, T) := by
  match q, h with
  | some (g, k, T'), h =>
    simp only [tysKept, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    split at h
    · next hk =>
      cases h
      rw [hb] at hr
      cases hr
      exact ⟨g, by rw [LK.eqB_eq _ _ hk]⟩
    · cases h
/-- The function that applies the codes of the function values of the type `T`, where every integer
stands for a function value of `T`, as Inox types it: a type without refinements over which a
quantifier of the query quantifies (`qfTy`), with a default function value, where the functions are
partial, or the classes go by results (`Link.qt`) and the function values of `T` are total, whatever function
values they take (`looseUp`). -/
def Link.qfn (L : Link) (R : InputRead) (T : Ty) : Option Id :=
  if (T matches .FunctionType _ _) && tyEq 100 (erase T) T && L.qfTy (erase T) &&
    (if R.total then L.qt && !looseUp R.loosePats (erase T) else typedPart R.ctors R.sorts (erase T)) && (dfltV R.ctors R.sorts (erase T)).isSome then fnTyGraph (L.cg R) T
  else none

/-- The type of a variable `x` that the lambda `c` captures and that `Link.capG` doesn't read as a function
value. -/
def Link.ltTy (L : Link) (c x : Id) : Ty := (L.lt.lookup (c, x)).getD .IntegerType

/-- The kind of the field `f` of the values of the instance `i`. -/
def Link.fieldKindAt (L : Link) (R : InputRead) (i f : Id) : Option LK := R.ctors.findSome? fun
  | .Constructor _ s fs => if s != L.srt i then none else
    ((L.instFields R i fs).find? (paramName · == f)).map (L.fieldKind R i)

/-- `Link.fieldKindAt`, which reads the sort of the instance once. -/
def Link.fieldKindAtOnce (L : Link) (R : InputRead) (i f : Id) : Option LK :=
  let s0 := L.srt i
  R.ctors.findSome? fun
  | .Constructor _ s fs => if s != s0 then none else
    ((L.instFields R i fs).find? (paramName · == f)).map (L.fieldKind R i)

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.fieldKindAt_eq_once : @Link.fieldKindAt = @Link.fieldKindAtOnce := rfl

/-- The typing symbols of the link, with their kinds and types. -/
def Link.tysAll (L : Link) : List (Id × LK × Ty) := L.tys ++ L.tysD.map fun t => (t.1, t.2.1, t.2.2.1)

/-- The constructor declares fields without refinements: the lowered input of a link with quotients only
constructs these (`LSig.builds`), as a construction doesn't check the refinements. -/
def ctorPlainB (cs : List Constructor) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ _ fs) => Inox.Quotient.simpleA (param_types fs)
  | _ => true

/-- The signature of the names of the input that are matched. -/
def Link.sig (L : Link) (R : InputRead) : LSig where
  abs := L.τ.map (·.1)
  tenv := Inox.Lowered.absTys (L.τ.map (·.1))
  total := R.total
  isPartial := !R.total && R.keepStuck
  qtys T := if L.quots.isSome then none else
    (L.qe.find? fun p => Inox.Lowered.tyEq 100 p.1 T).map (·.2)
  propAsm := R.propAsm
  holdsP p := L.quots.isNone && closedTrue R.funs R.ctors R.sorts p
  lemmas f := if R.propAsm then (L.lem.lookup f).bind fun g => (R.sigs.lookup f).map fun (ks, _) => (g, ks)
    else none
  eqSorts s := (L.eqList R).contains s
  clSorts s := (L.eqList R).contains s || (L.clList R).contains s
  injSorts s := (L.injList R).contains s
  funs f o := match L.nameAt f o with
    | some h => match L.φ.lookup h, R.sigs.lookup f with
      | some g, some (ks, k) =>
      some (g, (L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2))
      | _, _ => none
    | none => none
  merges g kk := L.mg.any fun m => m.g == g && Inox.Lowered.mergeKeyMatch m.keyTy kk
  consts g := L.cs.any (·.1 == g)
  constKey g := (L.cs.find? (·.1 == g)).map (·.2.1)
  fps g := (L.fps.find? (·.1 == g)).map (·.2)
  mergeOf kk w :=
    ((L.mg.find? fun m => mergeEkMatch L.τ L.τs m.keyTy kk && mergeEkMatch L.τ L.τs m.valTy w) <|>
     (L.mg.find? fun m => Inox.Lowered.mergeKeyMatch m.keyTy kk &&
       Inox.Lowered.mergeKeyMatch m.valTy w) <|>
     (L.mg.find? fun m => Inox.Lowered.mergeKeyMatch m.keyTy kk)).map (·.g)
  constOf K V := (L.cs.find? fun p =>
    Inox.Lowered.tyEq 100 p.2.1 (lowTy L.τs L.μ K) &&
    Inox.Lowered.tyEq 100 p.2.2 (lowTy L.τs L.μ V)).map (·.1)
  fpOf o := (L.fps.find? fun p => Inox.Lowered.fpFnEqB p.2 o).map (·.1)
  ctors := L.ctorAt R
  ctors1 c := match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s _) => if L.oneInst s then L.κ.lookup (c, s) else none
    | _ => none
  fields i f := L.σ.lookup (i, f)
  fields1 f := match L.σ.find? (·.1.2 == f) with
    | some (_, f') => if L.σ.all fun ((i, g), g') => (g == f) == (g' == f') &&
        (g != f || (L.fieldKindAt R i f).all (Inox.Lowered.Sub · .any)) then some f' else none
    | none => none
  tctors c := (L.td.find? (·.2.1 == c)).map (·.2.2)
  kinds := L.ctorKinds R
  anyCtors c' := L.fieldsAllOf R (Inox.Lowered.Sub · .any) (· == c')
  wraps a := match L.τ.lookup a, L.τs.lookup a with
    | some c, some s => some (c, s)
    | _, _ => none
  wrapSort s := L.τs.any (·.2 == s)
  fieldKinds := L.fieldKindAt R
  dsorts s θ := (L.dataArg R s θ).isSome
  dtargs s := L.instTargs R s
  instOf := L.nm
  insts x := R.ctors.flatMap fun
    | .Constructor c s fs => if c == x || fs.any (paramName · == x) then
        (L.instIds R).filter (L.srt · == s) else []
  invs c := match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s fs) => match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ (some inv) _) => match lookup_fun R.funs inv with
        | .Ok (.FunDef g _ [p] _ _ B) => if g = inv then some (p, fs, B) else none
        | _ => none
      | _ => none
    | _ => none
  invHead := invHeadB R.funs R.ctors R.sorts
  invSep := L.quots.isSome
  builds c := L.quots.isNone || ctorPlainB R.ctors c
  invFuns f o := match L.nameAt f o with
    | some h => match L.ri.contains h, L.φ.lookup h, R.sigs.lookup f with
      | true, some g, some (ks, k) =>
      some (g, (L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2))
      | _, _, _ => none
    | none => none
  invFn c := match lookup_ctor R.ctors c with
    | .Ok (.Constructor _ s _) => match lookup_sort R.sorts s with
      | .Ok (.Sort _ _ (some inv) _) => some inv
      | _ => none
    | _ => none
  apps g := if L.na.contains g then none else
    (L.appTy R g).bind fun T => (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) T).map fun (ks, k) =>
      (ks, ((L.resCode g).map LK.code).getD k)
  unints f := match L.υ.lookup f, L.ψ.lookup f, L.plainFn f with
    | some c, some g, true => some (c, g)
    | _, _, _ => none
  unintsT f θ := match L.ukey f θ with
    | some h => match L.υ.lookup h, L.ψ.lookup h with
      | some c, some g => some (c, g)
      | _, _ => none
    | none => none
  uconst f θ := if L.quots.isSome then none else
    (L.ukey f θ).bind fun h => (L.uk.lookup h).map fun p => (p.2, p.1)
  utyp f θ := (L.ukey f θ).bind (L.utypOf R)
  rtyp f θ := (L.ukey f θ).bind (L.rtypSym R)
  restyp f θ t := (L.ukey f θ).any fun h => L.restypOf R h t
  valKinds t := L.valKindsOf R t
  apptyp g t := L.apptypOf R g t
  typs t := L.tysAll.any (·.1 == t)
  gfuns f := match L.gf.lookup f, gfInfo R f with
    | some g, some (_, Ts, U) => some (g, Ts.map primK, primK (baseTy U))
    | some g, none => match giInfo R f with
      | some (_, Ts, U) => (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R)
          (.FunctionType Ts U)).map fun (ks, k) => (g, ks, k)
      | none => none
    | none, _ => none
  tysI t := tysKept (L.tys.find? (·.1 == t))
  inl f := if L.quots.any (·.readFns.contains f) then none else match lookup_fun R.funs f with
    | .Ok (.FunDef f0 _ ps _ _ b) => if f0 = f then some (ps, b) else none
    | _ => none
  inlT f := match lookup_fun R.funs f with
    | .Ok (.FunDef f0 tps _ _ _ _) => if f0 = f then some tps else none
    | _ => none
  urefs := L.ur.map fun (h, x) => ((L.fn h, L.unintTargs h), x)
  uguard f θ := (L.ukey f θ).bind (L.uguardOf R)
  nf f := (L.nf.find? (·.1 == f)).map (·.2)
  rfuns f o := match L.nameAt f o with
    | some h => match L.rf.contains h, L.φ.lookup h, R.sigs.lookup f with
      | true, some g, some (ks, k) =>
      some (g, (L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2))
      | _, _, _ => none
    | none => none
  held := heldSet R.funs R.ctors R.sorts
  heldSel := heldIds R.funs R.ctors R.sorts
  typFns := L.typFns ++ L.typFnsK
  typSyms := L.typSyms
  invSorts := L.invSorts
  shapes i := some (R.ctors.filterMap fun
    | .Constructor c s fs => if s == L.srt i then some (c, Inox.Lowered.fieldNames fs) else none)
  lams c := ((L.lm.lookup c).map fun (ps, b, h) => (ps, b, .fn h ps.length)) <|>
    (L.lc.lookup c <|> L.lf.lookup c).map fun (ps, b, h) => (ps, b, .code h)
  lamRens c := (L.lr.filter (·.1 == c)).map Prod.snd
  qfn T := L.qfn R T
  gfn T := if !R.fnOk T then none else fnTyGraph (L.cg R) T
  cfn T := fnTyGraph (L.cg R) T
  lamArgs c := (L.la.lookup c).getD []
  lamDefs c := (L.ld.lookup c).getD []
  lamKind c x := match L.capG R c x with
    | some g => match L.fnT.lookup g with
      | some n => .fn g n
      | none => .code g
    | none => tdK (L.ltd.lookup x) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))
  -- next to quotients, the graph of the input answers the applications of the function values, and of the
  -- closures of the lambdas that the query may name by codes
  betas e := L.quots.isNone || L.ψ.isEmpty && !R.codes e
  lamInst e := L.quots.isNone || R.codes e
  hasQuots := L.quots.isSome
  quots c := L.quots.isSome && (sort_equality R.sorted c).isSome
  quotf f := match L.quots with
    | some Q => Q.sels.contains f
    | none => false
  partInv c := L.quots.any (·.part.contains c)
  absf c θ := match L.quots with
    | some Q => Q.absf (L.ctorKinds R) c θ
    | none => none
  reads f s := match L.quots with
    | some Q => Q.readAt f s
    | none => none
  selReads f s := match L.quots with
    | some Q => Q.selReadAt f s
    | none => none
  loose := L.looseLets

/-- The kinds of the fields of the constructor `p.1` of the instance `p.2`. -/
def Link.kindRow (L : Link) (R : InputRead) (p : Id × Id) : List LK :=
  match lookup_ctor R.ctors p.1 with
  | .Ok (.Constructor _ _ fs) => (L.instFields R p.2 fs).map (L.fieldKind R p.2)
  | _ => []

/-- `Link.kindRow` of the constructors of the instances that `κ` matches, each computed where it is
first needed. -/
def Link.kindRows (L : Link) (R : InputRead) : List ((Id × Id) × Thunk (List LK)) :=
  L.κ.map fun p => (p.1, Thunk.mk fun _ => L.kindRow R p.1)

omit [Inox.Bridge.FunTyping] in
theorem lookup_kindRows {κ : List ((Id × Id) × Id)} {β : Type} (f : Id × Id → β) (k : Id × Id) :
    (κ.map fun p => (p.1, f p.1)).lookup k = (κ.lookup k).map fun _ => f k := by
  induction κ with
  | nil => rfl
  | cons p κ ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    split
    · next h => rw [eq_of_beq h]; rfl
    · exact ih

/-- `Link.ctorKinds`, given the instances `l` of the link and the kinds of `kindRows`. -/
def Link.ctorKindsIn (R : InputRead) (l : List (Id × Id × List Ty)) (targs : Id → List Ty)
    (T : List ((Id × Id) × Thunk (List LK))) (c : Id) (θ : List Ty) : Option (Id × List LK) :=
  match lookup_ctor R.ctors c with
  | .Ok (.Constructor _ s _) =>
    let i := instName l s θ
    match T.lookup (c, i) with
    | some ks => if srtIn l i == s && tysEqB (targs i) θ then some (i, ks.get) else none
    | none => none
  | _ => none

omit [Inox.Bridge.FunTyping] in
theorem ctorKinds_eq_in (L : Link) (R : InputRead) :
    L.ctorKinds R = Link.ctorKindsIn R L.insts (L.instTargs R) (L.kindRows R) := by
  funext c θ
  unfold Link.ctorKinds Link.ctorKindsIn
  split
  · next c0 s fs h =>
    have hl : (L.kindRows R).lookup (c, instName L.insts s θ) =
        (L.κ.lookup (c, instName L.insts s θ)).map fun _ =>
          Thunk.mk fun _ => L.kindRow R (c, instName L.insts s θ) :=
      lookup_kindRows (fun p => Thunk.mk fun _ => L.kindRow R p) _
    have hk : L.kindRow R (c, instName L.insts s θ) =
        (L.instFields R (instName L.insts s θ) fs).map (L.fieldKind R (instName L.insts s θ)) := by
      simp only [Link.kindRow, h]
    dsimp only
    rw [hl]
    show (if (L.κ.lookup (c, instName L.insts s θ)).isSome && srtIn L.insts (instName L.insts s θ) == s &&
      tysEqB (L.instTargs R (instName L.insts s θ)) θ then _ else none) = _
    cases L.κ.lookup (c, instName L.insts s θ) with
    | none => simp
    | some c' =>
      simp only [Option.isSome_some, Bool.true_and, Option.map_some]
      show _ = if _ then some (_, L.kindRow R (c, instName L.insts s θ)) else none
      rw [hk]
      rfl
  · rfl

/-- `Link.sig`, where what it reads of the instances of the sorts, of the kinds of the fields of their
constructors and of the sorts that are compared is computed once, where it is first needed. -/
def Link.sigOnce (L : Link) (R : InputRead) : LSig :=
  let l := Thunk.mk fun _ => L.insts
  let T := Thunk.mk fun _ => L.kindRows R
  let E := Thunk.mk fun _ => L.eqList R
  let C := Thunk.mk fun _ => L.clList R
  let J := Thunk.mk fun _ => L.injList R
  let targs : Id → List Ty := fun i => match lookup_sort R.sorts (srtIn l.get i) with
    | .Ok (.Sort _ tps _ _) => if tps.isEmpty then [] else erase_all (L.sortTargsIn l.get i)
    | _ => []
  { L.sig R with
    eqSorts := fun s => E.get.contains s
    clSorts := fun s => E.get.contains s || C.get.contains s
    injSorts := fun s => J.get.contains s
    kinds := fun c θ => Link.ctorKindsIn R l.get targs T.get c θ
    dtargs := targs
    instOf := fun s θ => instName l.get s θ
    ctors := fun c θ => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ s _) => L.κ.lookup (c, instName l.get s θ)
      | _ => none
    insts := fun x => R.ctors.flatMap fun
      | .Constructor c s fs => if c == x || fs.any (paramName · == x) then
          (L.instIds R).filter (srtIn l.get · == s) else [] }

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.sig_eq_once : @Link.sig = @Link.sigOnce := by
  funext L R
  show L.sig R = { L.sig R with kinds := Link.ctorKindsIn R L.insts (L.instTargs R) (L.kindRows R) }
  rw [← ctorKinds_eq_in]
  rfl

/-- A signature reads the quotients of `L.quots` as the lowering of quotients does. -/
theorem sig_readsQuots {L : Link} {R : InputRead} {Q : Inox.Lowered.Quots} (h : L.quots = some Q) :
    Inox.Lowered.ReadsQuots R.program (L.sig R) Q where
  hasQuots := by simp [Link.sig, h]
  quots c := by simp only [Link.sig, h, Option.isSome_some, Bool.true_and]; rfl
  quotf f := by simp only [Link.sig, h]
  absf c θ := by simp only [Link.sig, h]
  reads f s := by simp only [Link.sig, h]
  selReads f s := by simp only [Link.sig, h]

/-- The applications that `Link.sig` lowers to calls of a graph `g` that is none of `Link.na`. -/
theorem sig_apps {L : Link} {R : InputRead} {g : Id} (h : L.na.contains g = false) :
    (L.sig R).apps g = (L.appTy R g).bind fun T =>
      (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) T).map fun (ks, k) =>
        (ks, ((L.resCode g).map LK.code).getD k) := by
  simp only [Link.sig, h, Bool.false_eq_true, ite_false]

theorem sig_apps_inv {L : Link} {R : InputRead} {g : Id} {p : List LK × LK}
    (h : (L.sig R).apps g = some p) : L.na.contains g = false ∧
      ((L.appTy R g).bind fun T =>
        (funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) T).map fun (ks, k) =>
          (ks, ((L.resCode g).map LK.code).getD k)) = some p := by
  cases hn : L.na.contains g with
  | true =>
    simp only [Link.sig, hn, ite_true] at h
    cases h
  | false => exact ⟨rfl, (sig_apps hn).symm.trans h⟩

/-- The type may be one of values of quotients of the input, or of collections, tuples or constructions of them, which the lambdas of an input
with quotients capture as members of their classes (`Inox.Joined.capClsTy`). -/
def quotCapTy (R : InputRead) (T : Ty) : Bool :=
  (R.sorts.any fun | .Sort _ _ _ q => q.isSome) && match erase T with
    | .SetType _ | .BagType _ | .ADTType _ _ | .TupleType _ => true
    | _ => false

/-- The values of the type `T` that a lambda captures are those that an argument of a function value
may be (`Link.argN`): their kind (`argK`) carries their typing, and those that a value of the query
stands for are of one class. Next to quotients they may be of a type of `quotCapTy`. -/
def Link.capTy (L : Link) (R : InputRead) (T : Ty) : Bool :=
  (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) &&
    (L.argN R T || quotCapTy R T)

theorem elemData_spec {L : Link} {R : InputRead} {s : Id} (h : L.ds R s = true) :
    (L.dataKind R s = true ∧ L.srt s = s ∧ L.nm s [] = s ∧ L.instTargs R s = []) ∧ (L.sig R).eqSorts s = true ∧
      fieldTyOk L.μ (.ADTType s []) (.ADTType (lowData L.μ s []) []) = true := by
  change L.elemData R s = true at h
  simp only [Link.elemData, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  exact ⟨⟨h.1.1.1, h.1.1.2.1.1, h.1.1.2.1.2, h.1.1.2.2⟩, h.1.2, h.2⟩

/-- The uninterpreted functions of the input, and their instances, whose results are refined,
of parameters of types of `Link.refPar`, whose results are refined at all arguments
(`InputRead.refinedAt`) or whose refinements, if any, have
typing symbols (`Link.paramSym`), that have codes: their parameters, the result and the
refinement, a Boolean expression or a proposition. -/
def Link.refsOf (L : Link) (R : InputRead) : List (Id × List Id × Id × Expr) :=
  (L.υ ++ L.uk.map fun p => (p.1, p.2.2)).filterMap fun (f, _) => match L.unintTyOf R f with
    | some (.PiType ps (.RefinementType r _ pred)) =>
      if (param_types ps).all (L.refPar R) &&
          (R.refinedAt (L.fn f) || (param_types ps).all (L.freePar R) ||
            (L.paramSyms R (param_types ps)).isSome) &&
          (boolExpr R.funs pred || Inox.FMono.propForm pred) then
        some (f, param_ids ps, r, pred)
      else none
    | _ => none

theorem refsOf_spec {L : Link} {R : InputRead} {f : Id} {xs : List Id} {y : Id} {pred : Expr}
    (h : (f, xs, y, pred) ∈ L.refsOf R) :
    ∃ ps B, L.unintTyOf R f = some (.PiType ps (.RefinementType y B pred)) ∧
      xs = param_ids ps ∧
      ((∀ T ∈ param_types ps, L.refPar R T = true) ∧
        ((R.refinedAt (L.fn f) = true ∨ ∀ T ∈ param_types ps, L.freePar R T = true) ∨
          (L.paramSyms R (param_types ps)).isSome = true)) ∧
      (boolExpr R.funs pred = true ∨ Inox.FMono.propForm pred = true) := by
  simp only [Link.refsOf, List.mem_filterMap] at h
  obtain ⟨⟨f0, c0⟩, -, he⟩ := h
  split at he
  · next ps y0 B pred0 hfd =>
    split at he
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hc
      exact ⟨ps, B, hfd, rfl, ⟨hc.1.1, hc.1.2⟩, hc.2⟩
    · cases he
  · cases he

/-- An uninterpreted function that the link lowers the calls of, at the type arguments `θ`, has a
name, whose code and dispatcher the lowering calls. -/
theorem unintAt_key {L : Link} {R : InputRead} {f c g : Id} {θ : List Ty}
    (h : (L.sig R).UnintAt f θ c g) : ∃ n, L.ukey f θ = some n ∧ L.fn n = f ∧ L.unintTargs n = θ ∧
      L.υ.lookup n = some c ∧ L.ψ.lookup n = some g := by
  rcases h with ⟨rfl, h⟩ | h
  · simp only [Link.sig] at h
    split at h
    · next hc hg hp =>
      cases h
      exact ⟨f, ukey_plain hp, (ukey_spec (ukey_plain hp)).1, (ukey_spec (ukey_plain hp)).2, hc, hg⟩
    · cases h
  · simp only [Link.sig] at h
    split at h
    · next n hn =>
      split at h
      · next hc hg =>
        cases h
        exact ⟨n, hn, (ukey_spec hn).1, (ukey_spec hn).2, hc, hg⟩
      · cases h
    · cases h

/-- The refinement that the lowering assumes of the calls of `f` at `θ` is one of `Link.ur`. -/
theorem uref_ur {L : Link} {R : InputRead} {f : Id} {θ : List Ty} {x : List Id × Id × Expr}
    (h : (L.sig R).uref f θ = some x) : ∃ n, (n, x) ∈ L.ur ∧ L.fn n = f ∧ L.unintTargs n = θ := by
  have hm := Inox.Lowered.uref_mem h
  simp only [Link.sig, List.mem_map] at hm
  obtain ⟨⟨n, y⟩, hn, he⟩ := hm
  cases he
  exact ⟨n, hn, rfl, rfl⟩

/-- The kind of a variable of the input of the type `T`: that of the values of `T`, and for a
bit-vector its signedness and its width. The Booleans and the strings are of their own kinds, which
the parameters of functions and of function values are of (`valK`). -/
def varKindOfTy : Ty → LK
  | .BooleanType => .bool
  | .StringType => .str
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

mutual
/-- The kind of a component of a variable of a type of tuples, whatever its refinements: the integers,
the Booleans, the reals, the strings and the unsigned bit-vectors, the values of a sort that `dk` holds of at its type arguments, the codes of the function
values of a type that `cf` gives a function of, and tuples of these. -/
def compKind (dk : Id → List Ty → Option Id) (cf : Ty → Option Id) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .BVType false w => some (.bv false w)
  | .RefinementType _ T _ => compKind dk cf T
  | .ADTType s Us => (dk s Us).map .data
  | .TupleType Ts => (compKinds dk cf Ts).map .tuple
  | .FunctionType As W => (cf (.FunctionType As W)).map .code
  | .PiType qs W => (cf (.PiType qs W)).map .code
  | _ => none
/-- `compKind` of each component. -/
def compKinds (dk : Id → List Ty → Option Id) (cf : Ty → Option Id) : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match compKind dk cf T, compKinds dk cf Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

/-- Whether the function `g` applies, as codes, the function values of a type with the erasure of
`T`: no graph of a typed function variable (`fnT`), applying function values (`appTy`) of a type
of function values with the erasure of `T`. -/
def Link.codeFor (L : Link) (R : InputRead) (T : Ty) (g : Id) : Bool :=
  (L.fnT.lookup g).isNone && match L.appTy R g with
    | some (.FunctionType Ts U) => tyEq 100 (erase (.FunctionType Ts U)) (erase T)
    | _ => false

/-- The function that applies the codes of the function values of the type `T` of a component of
a tuple: the first of the functions of the link applying function values (`wa`, `ψ`, `gt`) of
`codeFor`. -/
def Link.compFn (L : Link) (R : InputRead) (T : Ty) : Option Id :=
  (L.wa.map (·.1) ++ L.ψ.map (·.2) ++ L.gt.map (·.1)).find? (L.codeFor R T)

theorem compFn_spec {L : Link} {R : InputRead} {T : Ty} {g : Id} (h : L.compFn R T = some g) :
    ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
      erase (.FunctionType Ts U) = erase T := by
  have hc := List.find?_some h
  simp only [Link.codeFor, Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
  split at hc
  · next Ts U ha =>
    exact ⟨Ts, U, ha, Inox.Lowered.tyEq_eq _ _ _ hc⟩
  · cases hc

/-- The kind of a variable of the input of the type `T` whose values have function values inside, at any
depth, and are lowered along the type: one of `alongTy` that `smKind` gives none, whose values the typing of the input
makes type-checked closures and what they capture (`InputRead.clTy`). -/
def Link.fk (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  if alongTy L.μ T && (smKind L.τ (L.ds R) T).isNone && R.clTy T then L.fnK R T else none

/-- The kind of the variable `y` of the query that a variable of the input of the kind `k` of
`Link.fk` is matched with: that of the constructions of a datatype of its components where it names
a tuple by one (`Link.td`). -/
def Link.ctxF (L : Link) (y : Id) (k : LK) : LK :=
  match L.td.lookup y, k with
  | some (c, _), .tuple ks => .tupd c ks
  | _, k => k

/-- Inox types the function values inside of a value of the type `T'`, which is lowered along the type
`T` of the same erasure, whose applications call the functions of `Link.clTyped`: it types all function
values of their types, or `T'` says it of them (`InputRead.innerOk`). The graphs of `Link.cgFn` say so
themselves where `Link.kfIn` doesn't hold. -/
def Link.innerTy (L : Link) (R : InputRead) (T' T : Ty) : Bool :=
  !L.kfIn R || R.innerOk T' || (kindGs (L.cg R) (L.kfGs R) T).all fun g =>
    !L.clTyped R g || !R.total && (L.appTy R g).any fun U => typedPart R.ctors R.sorts (erase U)

/-- The kind of the values of a type `T` other than of function values, along the type: those that may
have function values inside, type-checked closures (`InputRead.clTy`) of the functions that the link
types (`Link.innerTy`), and those of dependent tuples. Where the classes go by results (`Link.qt`), the
types are ones whose values are of the classes: without function values inside, of `toldTy`, or whose function
values inside Inox types (`Link.kfIn`, `InputRead.innerOk`). -/
def Link.gk (L : Link) (R : InputRead) (T : Ty) : Option LK :=
  if R.clTy T && !isFnTy T && L.innerTy R T T && (!L.qt ||
      foTy R.sorts (foSorts R.ctors R.sorts) (erase T) && foKeys R.ctors R.sorts (erase T) ||
      Inox.Lowered.tyEq 100 (erase T) T && toldTy R.loosePats true true R.ctors R.sorts T ||
      L.kfIn R && R.innerOk T && perTy (defsProg R.funs R.ctors R.sorts) (erase T))
  then (L.fnK R T).filter (·.noFn) else none

/-- What a variable of the input of the type `T` is lowered to, where it is matched with the
variable `y` of the query: of the kind of the values of its sort for a sort of `dataKind` or of
`fnSort`, and of the kinds of its components for a type of tuples of `compKind`. -/
def Link.ctxD (L : Link) (R : InputRead) (y : Id) (T : Ty) : Expr × LK :=
  match T with
  | .ADTType s Us =>
    let i := L.nm s (erase_all Us)
    if (L.dataKind R i || L.fnSort R i && (!R.total || R.looseArgs || tysEqB (erase_all Us) Us)) &&
        L.instIs R i s Us then
      (.Variable y, .data i)
    else ctxOf y T
  | .TupleType Ts => match compKinds (L.compArg R) (L.compFn R) Ts with
    | some ks => match L.td.lookup y with
      | some (c, _) => (.Variable y, .tupd c ks)
      | none => (.Variable y, .tuple ks)
    | none => ctxOf y T
  | .RefinementType _ B _ => match baseTy B with
    | .ADTType s Us =>
      let i := L.nm s (erase_all Us)
      if L.dataKind R i && L.instIs R i s Us then (.Variable y, .data i) else ctxOf y T
    | _ => ctxOf y T
  | _ => ctxOf y T

theorem ctxVar_ctxD (L : Link) (R : InputRead) (y : Id) (T : Ty) :
    ctxVar (L.ctxD R y T).1 = some y := by
  unfold Link.ctxD; split
  · dsimp only
    split
    · rfl
    · exact ctxVar_ctxOf _ _
  · split
    · split <;> rfl
    · exact ctxVar_ctxOf _ _
  · split
    · dsimp only
      split
      · rfl
      · exact ctxVar_ctxOf _ _
    · exact ctxVar_ctxOf _ _
  · exact ctxVar_ctxOf _ _

theorem ctxD_cases (L : Link) (R : InputRead) (y : Id) (T : Ty) :
    L.ctxD R y T = ctxOf y T ∨
      (∃ i s Us, T = .ADTType s Us ∧
        (L.dataKind R i || L.fnSort R i && (!R.total || R.looseArgs || tysEqB (erase_all Us) Us)) = true ∧
        L.instIs R i s Us = true ∧ L.ctxD R y T = (.Variable y, .data i)) ∨
      (∃ Ts ks, T = .TupleType Ts ∧ compKinds (L.compArg R) (L.compFn R) Ts = some ks ∧
        L.td.lookup y = none ∧ L.ctxD R y T = (.Variable y, .tuple ks)) ∨
      (∃ i s Us x B p, T = .RefinementType x B p ∧ baseTy B = .ADTType s Us ∧
        L.dataKind R i = true ∧ L.instIs R i s Us = true ∧
        L.ctxD R y T = (.Variable y, .data i)) ∨
      ∃ Ts ks c fs, T = .TupleType Ts ∧ compKinds (L.compArg R) (L.compFn R) Ts = some ks ∧
        L.td.lookup y = some (c, fs) ∧ L.ctxD R y T = (.Variable y, .tupd c ks) := by
  unfold Link.ctxD; split
  · dsimp only
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact .inr (.inl ⟨_, _, _, rfl, h.1, h.2, rfl⟩)
    · exact .inl rfl
  · split
    · next ks h =>
      split
      · next c fs htd => exact .inr (.inr (.inr (.inr ⟨_, _, c, fs, rfl, h, htd, rfl⟩)))
      · next htd => exact .inr (.inr (.inl ⟨_, _, rfl, h, htd, rfl⟩))
    · exact .inl rfl
  · split
    · next hB =>
      dsimp only
      split
      · next h =>
        simp only [Bool.and_eq_true] at h
        exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, rfl, hB, h.1, h.2, rfl⟩)))
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- A variable of the input of the type of tuples `T'` that is lowered to the construction `c` of
the datatype of `T`: the types match (`tdTyOk`) and the components of the tuples have kinds. -/
def Link.tdOk (L : Link) (R : InputRead) (D : List Data) (c : Id) (T' T : Ty) : Bool :=
  tdTyOk D L.μ c T' T && match T' with
    | .TupleType Ts => (compKinds (L.compArg R) (L.compFn R) Ts).isSome
    | _ => false

/-- A variable of the input of the type of tuples `T'` of a kind of `Link.fk` that is lowered to the
construction `c` of the datatype of `T`: the fields of `c` are of the types that those of the
components are lowered to. -/
def Link.tdFnOk (L : Link) (R : InputRead) (D : List Data) (c : Id) (T' T : Ty) : Bool :=
  (L.fk R T').isSome && match T', T with
    | .TupleType Ts, .ADTType s [] => match findCtor D c with
      | some (d, _, fs) => d.name == s &&
        Inox.Lowered.tysEqB (fs.map Prod.snd) (lowTys L.τs L.μ Ts) && ekTysOk D L.τ L.τs L.μ Ts
      | none => false
    | _, _ => false

theorem tdFnOk_spec {L : Link} {R : InputRead} {D : List Data} {c : Id} {T' T : Ty}
    (h : L.tdFnOk R D c T' T = true) : ∃ Ts k d i fs, T' = .TupleType Ts ∧ T = .ADTType d.name [] ∧
      L.fk R (.TupleType Ts) = some k ∧ findCtor D c = some (d, i, fs) ∧
      fs.map Prod.snd = lowTys L.τs L.μ Ts ∧ ekTysOk D L.τ L.τs L.μ Ts = true := by
  simp only [Link.tdFnOk, Bool.and_eq_true] at h
  obtain ⟨hk, h⟩ := h
  split at h
  · split at h
    · next d i fs hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨_, k, d, i, fs, rfl, by rw [h.1.1], hk, hc, Inox.Lowered.tysEqB_eq h.1.2, h.2⟩
    · cases h
  · cases h

theorem ctxD_td {L : Link} {R : InputRead} {D : List Data} {c y : Id} {fs : List Id} {T' T : Ty}
    (h : L.tdOk R D c T' T = true) (hy : L.td.lookup y = some (c, fs)) :
    ∃ Ts ks, T' = .TupleType Ts ∧ compKinds (L.compArg R) (L.compFn R) Ts = some ks ∧
      L.ctxD R y T' = (.Variable y, .tupd c ks) := by
  simp only [Link.tdOk, Bool.and_eq_true] at h
  obtain ⟨Ts, s, d, i, fs', rfl, -⟩ := tdTyOk_spec h.1
  have h2 : (compKinds (L.compArg R) (L.compFn R) Ts).isSome = true := h.2
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp h2
  exact ⟨Ts, ks, rfl, hks, by simp only [Link.ctxD, hks, hy]⟩


/-- The variables of the input that are matched, with their kinds: a function value that no
application of `ψ` applies has the kind of the codes of a graph of its type, where there is one. -/
def Link.ctx (L : Link) (R : InputRead) : Id → Option (Expr × LK) := fun x =>
  match L.ρ.lookup x, R.vars.lookup x with
  | some y, some T =>
    if isFunArrow T then match L.ψ.lookup x with
      | some g => some (.Variable y, match L.fnT.lookup g with
        | some n => .fn g n
        | none => .code g)
      | none => (fnTyGraph (L.cg R) T).map fun g => (.Variable y, .code g)
    else
      match smKind L.τ (L.ds R) T with
      | some k => some (.Variable y, k)
      | none => match L.fk R T with
      | some k => some (.Variable y, L.ctxF y k)
      | none => match wrapTy L.τ T with
        | some c => some (.Variable y, .wrap c)
        | none => some (L.ctxD R y T)
  | _, _ => none

/-- `Link.ctx` with the kinds of the types that `ds` and `fk` say. -/
def Link.ctxOf (L : Link) (R : InputRead) (ds : Insts) (fk : Ty → Option LK) :
    Id → Option (Expr × LK) := fun x =>
  match L.ρ.lookup x, R.vars.lookup x with
  | some y, some T =>
    if isFunArrow T then match L.ψ.lookup x with
      | some g => some (.Variable y, match L.fnT.lookup g with
        | some n => .fn g n
        | none => .code g)
      | none => (fnTyGraph (L.cg R) T).map fun g => (.Variable y, .code g)
    else
      match smKind L.τ ds T with
      | some k => some (.Variable y, k)
      | none => match fk T with
      | some k => some (.Variable y, L.ctxF y k)
      | none => match wrapTy L.τ T with
        | some c => some (.Variable y, .wrap c)
        | none => some (L.ctxD R y T)
  | _, _ => none

/-- `Link.ctx` of each of the variables `xs`, which computes the lists of the sorts once. -/
def Link.ctxAll (L : Link) (R : InputRead) (xs : List Id) : List (Id × Option (Expr × LK)) :=
  let E := Thunk.mk fun _ => L.eqList R
  let C := Thunk.mk fun _ => L.clList R
  let ok := Thunk.mk fun _ => L.kfOkOf R E C
  let ds := L.dsOf R ok E C
  let fk := fun T => if alongTy L.μ T && (smKind L.τ ds T).isNone && R.clTy T then L.fnKOf R ok E C T else none
  xs.map fun x => (x, L.ctxOf R ds fk x)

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

mutual
/-- The values of the type `U` are lowered by `lowerR` to those of the type `T'` of Logos: they
are the integers, the Booleans, the reals, the strings or the unsigned bit-vectors, or the
wrappers of a type parameter, or values of a sort that `M` matches with the datatype `T'`, or
characters, the value of the unit type, floating-point numbers or rounding modes lowered as
variables are (`convEq`), or signed bit-vectors (`sbvEq`), or sets and maps whose elements the
query reads as it reads those of its variables of sets and maps (`smTyOk`), of a type that `fo`
says is first-order, or values of datatypes with such fields, or function values, lowered to their codes, or tuples of such values, of a
datatype of `D`. -/
def resTyOk (D : List Data) (M : List (Ty × Id)) (τ τs : List (Id × Id)) (ds : Insts)
    (fo : Ty → Bool) : Ty → Ty → Bool
  | .TypeParameter a, T' => match τ.lookup a with
    | some c => match T' with
      | .ADTType d [] => wrapOk D c d
      | _ => false
    | none => false
  | .ADTType s Us, T' => fieldTyOk M (.ADTType s Us) T' ||
    smTyOk D τ τs ds M (.ADTType s Us) T' && fo (.ADTType s Us)
  | .TupleType Ts, T' => match T' with
    | .TupleType Ts' => resTysOk D M τ τs ds fo Ts Ts' && (findTuple D (trTs D Ts')).isSome
    | _ => false
  | .RefinementType _ T _, T' => resTyOk D M τ τs ds fo T T'
  | .SetType E, T' => smTyOk D τ τs ds M (.SetType E) T' && fo (.SetType E)
  | .MapType A B, T' => smTyOk D τ τs ds M (.MapType A B) T' && fo (.MapType A B)
  | .FunctionType _ _, T' => (T' matches .IntegerType)
  | .PiType _ _, T' => (T' matches .IntegerType)
  | .BVType s w, T' => if s then sbvEq (.BVType true w) T' else tyEq 100 T' (.BVType false w)
  | U, T' => if isConvTy U then convEq D M U T' else
    tyEq 100 T' U && (U matches .IntegerType || U matches .BooleanType || U matches .RealType ||
      U matches .StringType)
/-- `resTyOk` position by position. -/
def resTysOk (D : List Data) (M : List (Ty × Id)) (τ τs : List (Id × Id)) (ds : Insts)
    (fo : Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, T' :: Ts' => resTyOk D M τ τs ds fo T T' && resTysOk D M τ τs ds fo Ts Ts'
  | _, _ => false
end

/-- The results of the type `U` of function values are lowered to those of the type `T'` of
Logos (`resTyOk`), or, for the types of `Insts.low`, to those of `lowTy`, and are not function values: the type `U` is neither a refinement nor a type of
function values. -/
def resOk (D : List Data) (M : List (Ty × Id)) (τ τs : List (Id × Id)) (ds : Insts)
    (fo : Ty → Bool) (U T' : Ty) : Bool :=
  !isArrow U && !(U matches .RefinementType _ _ _) &&
    if (ds.lowOf U).isSome then ekTyOk D τ τs M U && tyEq 100 T' (lowTy τs M U)
    else resTyOk D M τ τs ds fo U T'

/-- The results of `resOk` are no function values. -/
theorem fnRes_resOk {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)}
    {ds : Insts} {fo : Ty → Bool} {U T' : Ty} {fg : List (Ty × Id)}
    (h : resOk D M τ τs ds fo U T' = true) : fnRes fg U = none := by
  cases U <;> first | rfl | simp [resOk, isArrow] at h

theorem isFnTy_resOk {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)}
    {ds : Insts} {fo : Ty → Bool} {U T' : Ty}
    (h : resOk D M τ τs ds fo U T' = true) : isFnTy U = false := by
  cases U <;> first | rfl | simp [resOk, isArrow] at h

theorem baseTy_of_resOk {D : List Data} {M : List (Ty × Id)} {τ τs : List (Id × Id)}
    {ds : Insts} {fo : Ty → Bool} {U T' : Ty}
    (h : resOk D M τ τs ds fo U T' = true) : baseTy U = U := by
  cases U <;> simp_all [resOk, baseTy]

/-- What the checks of a link read of the certificate again and again, read once: the datatypes of the
certificate (`dataOf`), the signatures of the functions that no equation defines (`freeSigs`), those
of all its functions (`sigsR`), and the datatypes whose values are compared by their terms
(`foDatas`). Each is computed where it is first read (`stepsOnce`); the variants of the checks that
take it compute what the checks do. -/
structure StepsOnce where
  dataT : Thunk (List Data)
  freeT : Thunk (List Sig)
  sigsT : Thunk (List Sig)
  foT : Thunk (List Id)

/-- The datatypes of `StepsOnce`. -/
@[inline] def StepsOnce.data (O : StepsOnce) : List Data := O.dataT.get
/-- The signatures of the functions that no equation defines, of `StepsOnce`. -/
@[inline] def StepsOnce.free (O : StepsOnce) : List Sig := O.freeT.get
/-- The signatures of `StepsOnce`. -/
@[inline] def StepsOnce.sigs (O : StepsOnce) : List Sig := O.sigsT.get
/-- The datatypes whose values are compared by their terms, of `StepsOnce`. -/
@[inline] def StepsOnce.fo (O : StepsOnce) : List Id := O.foT.get

/-- The lists of `StepsOnce` of the certificate `r`, each computed once, where it is first read. -/
def stepsOnce (r : TermSteps) : StepsOnce :=
  let D : Thunk (List Data) := .mk fun _ => dataOf r
  let FS : Thunk (List Sig) := .mk fun _ => freeSigs r
  { dataT := D, freeT := FS, sigsT := .mk fun _ => sigsOf r.equations ++ FS.get,
    foT := .mk fun _ => foDatas D.get }

@[simp] theorem stepsOnce_data (r : TermSteps) : (stepsOnce r).data = dataOf r := rfl
@[simp] theorem stepsOnce_free (r : TermSteps) : (stepsOnce r).free = freeSigs r := rfl
@[simp] theorem stepsOnce_sigs (r : TermSteps) : (stepsOnce r).sigs = sigsR r := rfl
@[simp] theorem stepsOnce_fo (r : TermSteps) : (stepsOnce r).fo = foDatas (dataOf r) := rfl

/-- The results of the type `U` of the function values that the function `g` applies are values of the
type `T'` of Logos: they are lowered as `resOk` says, or, where `Link.resCode` gives a function that
applies them, they are function values whose codes that function applies. -/
def Link.resTo (L : Link) (R : InputRead) (r : TermSteps) (g : Id) (U T' : Ty) : Bool :=
  match L.resCode g with
  | none => resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T'
  | some g0 => (T' matches .IntegerType) && (U matches .FunctionType _ _) &&
    (fnRes L.fg U).isNone && (L.appTy R g0).any (tyEq 100 U)

/-- `Link.resTo`, which reads the lists of `StepsOnce` from `O`. -/
def Link.resToO (O : StepsOnce) (L : Link) (R : InputRead) (g : Id) (U T' : Ty) : Bool :=
  match L.resCode g with
  | none => resOk O.data L.μ L.τ L.τs (L.ds R) R.fo U T'
  | some g0 => (T' matches .IntegerType) && (U matches .FunctionType _ _) &&
    (fnRes L.fg U).isNone && (L.appTy R g0).any (tyEq 100 U)

/-- `Link.resTo`, which reads the lists of `StepsOnce` once. -/
def Link.resToOnce (L : Link) (R : InputRead) (r : TermSteps) (g : Id) (U T' : Ty) : Bool :=
  Link.resToO (stepsOnce r) L R g U T'

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem Link.resTo_eq_once : @Link.resTo = @Link.resToOnce := rfl

theorem resTo_spec {L : Link} {R : InputRead} {r : TermSteps} {g : Id} {U T' : Ty}
    (h : L.resTo R r g U T' = true) :
    L.resCode g = none ∧ resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' = true ∨
      ∃ g0 Ts1 U1, L.resCode g = some g0 ∧ U = .FunctionType Ts1 U1 ∧ T' = .IntegerType ∧
        fnRes L.fg U = none ∧ L.appTy R g0 = some U := by
  unfold Link.resTo at h
  split at h
  · next hr => exact .inl ⟨hr, h⟩
  · next g0 hr =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, T, hT, h4⟩ := h
    obtain rfl := Inox.Lowered.tyEq_eq _ _ _ h4
    refine .inr ⟨g0, ?_⟩
    cases U <;> cases T' <;> simp at h1 h2; exact ⟨_, _, hr, rfl, rfl, h3, hT⟩

theorem resTo_ty {L : Link} {R : InputRead} {r : TermSteps} {g : Id} {U T' : Ty}
    (h : L.resTo R r g U T' = true) :
    resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ T' = .IntegerType ∧ fnRes L.fg U = none :=
  (resTo_spec h).imp (·.2) fun ⟨_, Ts1, U1, _, hU, hT, hf, _⟩ => ⟨⟨Ts1, U1, hU⟩, hT, hf⟩

/-- The variable of the input that is matched with the variable `y` of the query. -/
def Link.pre (L : Link) (y : Id) : Option Id := (L.ρ.find? (·.2 == y)).map (·.1)

/-- The applications of the variable `x` of the input call the function `g` of Logos: `x` is of
the type of function values of `g`, and `g` is a function that no equation defines and that
the lowering doesn't call otherwise, whose parameters are the code of the function value, an
integer, and its arguments, and whose result is of the type of the result of the function value,
or no function of the query, where the query doesn't apply `x` or has the result as a function of no
parameters (`Link.uk`). The arguments are integers or values of sorts whose values are integers and values of such sorts,
and so are the parameters of `g` after the first, with Booleans also, so that values of them
that are the same SMT values are the same. Next to quotients the arguments may be of any type: the graph
of the query answers the dispatchers there (`QuotBase.disp`), at the kinds that `dispatchOk` checks. -/
def appCheck (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunArrow T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := foDatas (dataOf r)
      (L.quots.isSome || S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
        Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T)) &&
      SD.all (foData (dataOf r) SD) &&
      (((freeSigs r).any fun s => s.name == g &&
        L.resTo R r g U s.ret &&
        (match s.params.map Prod.snd with
          | .IntegerType :: Ts' => qArgsT (dataOf r) SD Ts Ts'
          | _ => false)) ||
        (freeSigs r).all (·.name != g) && ((L.resCode g).isNone &&
          resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U U ||
          L.uk.any fun p => p.2.1 == g && (freeSigs r).any fun s => s.name == p.2.2 &&
            L.resTo R r g U s.ret))
    | _ => false
  | _, _ => false

/-- `appCheck`, which reads the lists of `StepsOnce` from `O`. -/
def appCheckO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunArrow T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := O.fo
      (L.quots.isSome || S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
        Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T)) &&
      SD.all (foData O.data SD) &&
      ((O.free.any fun s => s.name == g &&
        L.resToO O R g U s.ret &&
        (match s.params.map Prod.snd with
          | .IntegerType :: Ts' => qArgsT O.data SD Ts Ts'
          | _ => false)) ||
        O.free.all (·.name != g) && ((L.resCode g).isNone &&
          resOk O.data L.μ L.τ L.τs (L.ds R) R.fo U U ||
          L.uk.any fun p => p.2.1 == g && O.free.any fun s => s.name == p.2.2 &&
            L.resToO O R g U s.ret))
    | _ => false
  | _, _ => false

/-- `appCheck`, which reads the lists of `StepsOnce` once. -/
def appCheckOnce (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  appCheckO (stepsOnce r) R r L x g

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem appCheck_eq_once : @appCheck = @appCheckOnce := rfl

/-- Whether `a` and `b` are different types (`tyNeq_ne`). -/
def tyNeq (a b : Ty) : Bool := (tyFullEqFuel (tyDepth a + 1) a b) == some false

theorem tyNeq_ne {a b : Ty} (h : tyNeq a b = true) : a ≠ b := by
  intro he
  have := ((fullEqFuel_spec (tyDepth a + 1)).1 a b false (beq_iff_eq.mp h)).mpr he
  cases this

/-- The query applies none of the function values whose results the graph `h` gives, as values of
the type `B`: the link lowers no result of `h` (`Link.na`), and no dispatcher of the query has
results of the type `B`. -/
def Link.naFits (L : Link) (r : TermSteps) (h : Id) (B : Ty) : Bool :=
  L.na.contains h && (sigsR r).all fun s => !s.app || tyNeq s.ret B

theorem naFits_spec {L : Link} {r : TermSteps} {h : Id} {B : Ty} (hn : L.naFits r h B = true)
    {s : Sig} (hs : s ∈ sigsR r) (ha : s.app = true) : s.ret ≠ B := by
  simp only [Link.naFits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hn
  exact tyNeq_ne ((hn.2 s hs).resolve_left (by simp [ha]))

/-- The results of the type `U` of the graphs of the types `ap` are values of the type `B`, as `ok`
says or, where `B` is a type of function values, as the closures of a graph of `fg` (`fnRes`) whose
results are, in turn, of the result type of `B`, or that the query doesn't apply (`na`). -/
def fitsTy (ok : Ty → Ty → Bool) (fg : List (Ty × Id)) (ap : Id → Option Ty)
    (na : Id → Ty → Bool) : Ty → Ty → Bool
  | .FunctionType As B, U =>
    match fnRes fg U with
    | some (h, n) => n == As.length &&
      match ap h with
      | some (.FunctionType _ U') => na h B || fitsTy ok fg ap na B U'
      | _ => false
    | none => false
  | B, U => ok U B

/-- The query has the results of the type `U` of the graphs of the link as values of the type `B`:
as `resOk` says, or as the closures of a graph (`fitsTy`). -/
def Link.resFits (L : Link) (R : InputRead) (r : TermSteps) (B U : Ty) : Bool :=
  fitsTy (resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo) L.fg (L.appTy R)
    (L.naFits r) B U

/-- The query has the results of the type `U` of the graph `h` of the link as values of the type
`B`, where it applies `h` (`Link.naFits`, `Link.resFits`). -/
def Link.fitsAt (L : Link) (R : InputRead) (r : TermSteps) (h : Id) (B U : Ty) : Bool :=
  L.naFits r h B || L.resFits R r B U

theorem resFits_spec {L : Link} {R : InputRead} {r : TermSteps} {B U : Ty}
    (h : L.resFits R r B U = true) :
    resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U B = true ∨
      ∃ As B' h' Ts U', B = .FunctionType As B' ∧ fnRes L.fg U = some (h', As.length) ∧
        L.appTy R h' = some (.FunctionType Ts U') ∧ L.fitsAt R r h' B' U' = true := by
  unfold Link.resFits fitsTy at h
  split at h
  · next As B' =>
    split at h
    · next h' n hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next Ts U' hT => exact .inr ⟨As, B', h', Ts, U', rfl, hf, hT, h⟩
      · cases h
    · cases h
  · exact .inl h

theorem fitsAt_congr {L L' : Link} {R : InputRead} {r : TermSteps} (hμ : L'.μ = L.μ)
    (hτ : L'.τ = L.τ) (hτs : L'.τs = L.τs) (hed : L'.ds R = L.ds R)
    (hfg : L'.fg = L.fg) (hap : L'.appTy R = L.appTy R)
    (hna : L'.na = L.na) :
    ∀ {h : Id} {B U : Ty}, L'.fitsAt R r h B U = L.fitsAt R r h B U := by
  intro h B U
  have hn : L'.naFits r = L.naFits r := by
    funext h B
    simp only [Link.naFits, hna]
  simp only [Link.fitsAt, Link.resFits, hμ, hτ, hτs, hed, hfg, hap, hn]

/-- The variable `x` of the input, of a type of function values, is lowered to a typed function
variable of the query of type `T` (the reading with the hints for function values): `ψ` maps it
to a graph `h` of `fnT` of as many arguments as `T`, the closure that calls `h`, and the results
of `h` are of the result type of `T` (`Link.fitsAt`). -/
def Link.typedVar (L : Link) (R : InputRead) (r : TermSteps) (x : Id) (T : Ty) : Bool :=
  (kind (dataOf r) T).isSome &&
  match T, L.ψ.lookup x with
  | .FunctionType As B, some h => L.fnT.lookup h == some As.length &&
      match L.appTy R h with
      | some (.FunctionType _ U) => L.fitsAt R r h B U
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
      | some (.FunctionType _ U) => L.fitsAt R r h B U
      | _ => false
  | _, _ => false

theorem lamVar_spec {L : Link} {R : InputRead} {r : TermSteps} {y : Id} {T : Ty}
    (hv : L.lamVar R r y T = true) : (kind (dataOf r) T).isSome = true ∧
    ∃ As B ps b h Ts U, T = .FunctionType As B ∧ L.lm.lookup y = some (ps, b, h) ∧
      L.fnT.lookup h = some As.length ∧ L.appTy R h = some (.FunctionType Ts U) ∧
      L.fitsAt R r h B U = true := by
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
      L.fitsAt R r h B U = true := by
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


/-- The types of the query that the results of the type `U` of function values may be lowered to:
the type itself with its type parameters, datatypes and scalars replaced (`lowTy`), the type itself,
or a datatype of the query.
`resOk` checks which of these is one. -/
def resTys (D : List Data) (M : List (Ty × Id)) (τs : List (Id × Id)) (U : Ty) : List Ty :=
  lowTy τs M U ::
    U ::
    D.map fun d => .ADTType d.name []

/-- The applications of the variable `x` of the input are applications of a typed function
variable of the query (the reading with the hints for function values), which the link lowers to
a closure that applies its value through the function `g` of the graph (`fnT`): `x` is of the type
of function values of `g`, `g` is no function of the query, of the equations or of `φ`, its
arguments are as `appCheck` asks (of any type next to quotients), and the query has a type for its results (`resOk`), whether it
applies function values of the type or not, or a graph applies them (`fnRes`). -/
def appCheckT (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunArrow T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := foDatas (dataOf r)
      (L.quots.isSome || S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
        Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T)) &&
      SD.all (foData (dataOf r) SD) &&
      (sigsR r).all (·.name != g) && (L.resCode g).isNone &&
      L.fnT.lookup g == some Ts.length &&
      ((fnRes L.fg U).isSome || (resTys (dataOf r) L.μ L.τs U ++ (freeSigs r).map (·.ret)).any
        (resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U))
    | _ => false
  | _, _ => false

/-- `appCheckT`, which reads the lists of `StepsOnce` from `O`. -/
def appCheckTO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunArrow T && tyEq 100 T T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) &&
    match T with
    | .FunctionType Ts U =>
      let S := L.plainSorts R
      let SD := O.fo
      (L.quots.isSome || S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
        Ts.all (fun T => L.argC R T || fnArg L.fg T || fnArg (L.cg R) T)) &&
      SD.all (foData O.data SD) &&
      O.sigs.all (·.name != g) && (L.resCode g).isNone &&
      L.fnT.lookup g == some Ts.length &&
      ((fnRes L.fg U).isSome || (resTys O.data L.μ L.τs U ++ O.free.map (·.ret)).any
        (resOk O.data L.μ L.τ L.τs (L.ds R) R.fo U))
    | _ => false
  | _, _ => false

/-- `appCheckT`, which reads the lists of `StepsOnce` once. -/
def appCheckTOnce (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  appCheckTO (stepsOnce r) R r L x g

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem appCheckT_eq_once : @appCheckT = @appCheckTOnce := rfl

/-- The graph `g` of `Link.na` applies the function values of the variable `x` of the input: it is
of the type of `x`, and no function of the query, of its equations or of `φ`. -/
def appCheckN (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunArrow T && tyEq 100 T T' && (sigsR r).all (·.name != g) &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) && (L.resCode g).isNone
  | _, _ => false

/-- `appCheckN`, which reads the lists of `StepsOnce` from `O`. -/
def appCheckNO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some T, some T' => isFunArrow T && tyEq 100 T T' && O.sigs.all (·.name != g) &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) && (L.resCode g).isNone
  | _, _ => false

/-- `appCheckN`, which reads the lists of `StepsOnce` once. -/
def appCheckNOnce (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  appCheckNO (stepsOnce r) R r L x g

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem appCheckN_eq_once : @appCheckN = @appCheckNOnce := rfl

/-- `appCheckN` where `na` has `g`, `appCheckT` where `fnT` has it, or `appCheck`. -/
def appCheckL (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  if L.na.contains g then appCheckN R r L x g else
  if (L.fnT.lookup g).isSome then appCheckT R r L x g else
    appCheck R r L x g

/-- `appCheckL`, which reads the lists of `StepsOnce` from `O`. -/
def appCheckLO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  if L.na.contains g then appCheckNO O R r L x g else
  if (L.fnT.lookup g).isSome then appCheckTO O R r L x g else
    appCheckO O R r L x g

/-- `appCheckL`, which reads the lists of `StepsOnce` once. -/
def appCheckLOnce (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  appCheckLO (stepsOnce r) R r L x g

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem appCheckL_eq_once : @appCheckL = @appCheckLOnce := rfl

/-- The applications of the results of the applications of the curried function value `x` call
the function `g` of Logos: the results are of the type of function values of `g`, and `g` is
a function that no equation defines and that the lowering doesn't call otherwise, whose
parameters are the code of the function value, an integer, and its arguments, and whose result
is of the type of the result of the function value, as `appCheck` checks. The results of the
curried function value are function values whose arguments are as `appCheck` asks. -/
def rappCheck (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some (.FunctionType _ (.FunctionType Ts U)), some T' =>
    !L.na.contains g && (fnRes L.fg (.FunctionType Ts U)).isNone &&
    Ts.all (fun T => L.argC R T || fnArg (L.cg R) T) &&
    tyEq 100 (.FunctionType Ts U) T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) && L.ψ.all (·.2 != g) &&
    let S := L.plainSorts R
    let SD := foDatas (dataOf r)
    S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
    SD.all (foData (dataOf r) SD) &&
    (freeSigs r).any fun s => s.name == g && L.resTo R r g U s.ret &&
      match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (qArgF (dataOf r) SD)
      | _ => false
  | _, _ => false

/-- `rappCheck`, which reads the lists of `StepsOnce` from `O`. -/
def rappCheckO (O : StepsOnce) (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  match L.xTy R x, L.appTy R g with
  | some (.FunctionType _ (.FunctionType Ts U)), some T' =>
    !L.na.contains g && (fnRes L.fg (.FunctionType Ts U)).isNone &&
    Ts.all (fun T => L.argC R T || fnArg (L.cg R) T) &&
    tyEq 100 (.FunctionType Ts U) T' &&
    (sigsOf r.equations).all (·.name != g) && L.φ.all (·.2 != g) && L.ψ.all (·.2 != g) &&
    let S := L.plainSorts R
    let SD := O.fo
    S.all (plainSort R.ctors R.sorts S (L.ins R)) &&
    SD.all (foData O.data SD) &&
    O.free.any fun s => s.name == g && L.resToO O R g U s.ret &&
      match s.params.map Prod.snd with
      | .IntegerType :: Ts' => Ts'.all (qArgF O.data SD)
      | _ => false
  | _, _ => false

/-- `rappCheck`, which reads the lists of `StepsOnce` once. -/
def rappCheckOnce (R : InputRead) (r : TermSteps) (L : Link) (x g : Id) : Bool :=
  rappCheckO (stepsOnce r) R r L x g

omit [Inox.Bridge.FunTyping] in
@[csimp] theorem rappCheck_eq_once : @rappCheck = @rappCheckOnce := rfl

/-- The projection on the last argument is a value of the type `T` (`has_type_projV`): `T` is
`(A, B, C) → C`, without refinements, of types whose values are those of type-checked closures. -/
def projOk (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType [A, B, C] C' =>
    let T := Ty.FunctionType [A, B, C] C'
    tyEq 100 C' C && tyEq 100 (erase T) T && congTy cs ss T &&
      congTys cs ss [A, B, C]
  | _ => false

/-- The type of the function values that the free constant `c` of the query gives the code of, where a
function that merges maps calls `c`. -/
def Link.mergeTy (L : Link) (c : Id) : Option Ty := (L.mg.find? (·.c == c)).bind (·.cty)

/-- The typing symbol `t` holds of the code of the constant `c` that a function that merges maps calls. -/
def Link.mergeTyped (L : Link) (R : InputRead) (c t : Id) : Bool :=
  match L.tys.find? (·.1 == t), L.mergeTy c with
  | some (_, k, T), some T' => tyEq 100 T T' && projOk (pCs R.program) (pSs R.program) T &&
    (k matches .any | .code _)
  | _, _ => false

end Inox.Joined
