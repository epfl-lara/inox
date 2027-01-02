/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Closures
public import Inox.Joined.StepIn
public import Inox.Joined.OwnNames
public import Inox.Joined.AlphaStep
public import Inox.Steps.AcceptsCalls
public import Inox.Steps.Apply

@[expose] public section

/-!
# The steps of the evaluation of a call

Inox evaluates a ground call in one step, also where its result is a function value or data that
holds some, as `f(3)` to `\y. y + 3`. The closure of the result has other parameters and captures
other variables than that of the call, so where the call is an operand of another one, no check of
values alone relates the two. `callSteps` gives the steps in between, each of which has a check at any
position: the call is its body under lets of its arguments (`unfold`), a variable is the value of its
let (`expand`), a let that nothing reads is its body and a conditional is its branch (`logic`), and
ground arithmetic has its value (`evaluate`). The last steps simplify the bodies of the lambdas
(`alignSteps`). What is left are the names of parameters (`Inox.Joined.stepAlpha`).

A simplification of a let may also put its value in the places of its variable, as from
`let x = c in let y = x + 1 in p` to `let y = c + 1 in p`. The value then goes there first (`expand`).

Nothing is proved of these steps here: `Inox.Joined.stepXC` checks each of them.
-/

namespace Inox.Joined.CallSteps

open Inox.Semantics Inox.Simplified

/-- The term at the position `p` of `e`, also in the arguments of calls and in the bodies of lambdas. -/
def termAt : List Nat → Expr → Option Expr
  | [], e => some e
  | i :: p, e =>
    let arg := fun (es : List Expr) => if i = 0 then none else es[i - 1]?.bind (termAt p)
    match e with
    | .Let _ v b => if i = 2 then termAt p b else match p with
      | 0 :: 1 :: p => termAt p v
      | _ => none
    | .Lambda _ b | .Forall _ b => if i = 2 then termAt p b else none
    | .IfExpr a b c | .PropIf a b c => arg [a, b, c]
    | .Assume a b | .Implies a b | .PropAssume a b | .PropImplies a b | .PropEquals a b
    | .ExtEquals a b => arg [a, b]
    | .PropNot a => arg [a]
    | .And es | .Or es | .PropAnd es | .PropOr es => arg es
    | e => (view e).bind fun (_, es) => arg es

/-- The positions of the variable `x` in `e`, `n` deep, where no binder in between has its name. -/
def occAt (x : Id) : Nat → Expr → List (List Nat)
  | 0, _ => []
  | n + 1, e =>
    let go := occAt x n
    let args := fun (es : List Expr) => (es.zipIdx 1).flatMap fun (a, i) => (go a).map (i :: ·)
    match e with
    | .Variable y => if y == x then [[]] else []
    | .Let y v b => (go v).map ([1, 0, 1] ++ ·) ++ if y == x then [] else (go b).map (2 :: ·)
    | .Lambda ps b => if (param_ids ps).contains x then [] else (go b).map (2 :: ·)
    | .IfExpr a b c => args [a, b, c]
    | .Assume a b | .Implies a b => args [a, b]
    | .And es | .Or es => args es
    | e => match view e with
      | some (_, es) => args es
      | none => []

/-- `e` with `v` in the places of the variable `x`. -/
def putVar (x : Id) (v e : Expr) : Expr :=
  (occAt x 1000 e).foldl (fun e q => (putExprAt v q e).getD e) e

/-- The steps that evaluate the ground expression `e` at the position `p`, `n` deep, and what they give:
`run` of the operands of an operation, one after the other. -/
def operandSteps (run : List Nat → Expr → List Step × Expr) (p : List Nat) (es : List Expr) :
    List Step × List Expr :=
  let rs := (es.zipIdx 1).map fun (a, i) => run (p ++ [i]) a
  (rs.flatMap (·.1), rs.map (·.2))

/-- The steps that evaluate the ground expression `e` at the position `p`, `n` deep, and what they
give. -/
def evalSteps (fns : List FunDef) : Nat → List Nat → Expr → List Step × Expr
  | 0, _, e => ([], e)
  | n + 1, p, e =>
    let run := evalSteps fns n
    let next := fun (ss : List Step) (rule : String) (u : Expr) =>
      let (ss', r) := run p u
      (ss ++ ⟨rule, p, u⟩ :: ss', r)
    match e with
    | .Variable _ | .Lambda _ _ | .IntegerLiteral _ | .BooleanLiteral _ | .StringLiteral _
    | .FractionLiteral _ _ | .BVLiteral _ _ _ | .CharLiteral _ => ([], e)
    | .FunctionInvocation f tps args =>
      let (ss, args) := operandSteps run p args
      match lookup_fun fns f with
      | .Ok (.FunDef _ [] ids _ _ b) => next ss "unfold" (Inox.Joined.letArgs ids args b)
      | _ => (ss, .FunctionInvocation f tps args)
    | .Application g args =>
      let (ss, es) := operandSteps run p (g :: args)
      match es with
      | .Lambda ps b :: args => next ss "beta" (Inox.Joined.letArgs (param_ids ps) args b)
      | g :: args => (ss, .Application g args)
      | [] => (ss, e)
    | .Let x v b =>
      let (ss, v) := run (p ++ [1, 0, 1]) v
      next (ss ++ (occAt x 1000 b).map fun q => ⟨"expand", p ++ 2 :: q, v⟩) "logic" (putVar x v b)
    | .IfExpr c a b =>
      let (ss, c) := run (p ++ [1]) c
      match c with
      | .BooleanLiteral d => next ss "logic" (if d then a else b)
      | c => (ss, .IfExpr c a b)
    | e =>
      let (ss, e) := match view e with
        | some (op, es) => let (ss, es) := operandSteps run p es; (ss, op es)
        | none => ([], e)
      match (geval 100 e).bind Inox.Steps.AcceptsCalls.litOf with
      | some l => (ss ++ [⟨"evaluate", p, l⟩], l)
      | none => (ss, e)

/-- The steps from `e` at the position `p` to `e'`, `n` deep, where these differ only in ground terms of
`e` that have their values in `e'`. -/
def valueSteps : Nat → List Nat → Expr → Expr → Option (List Step)
  | 0, _, _, _ => none
  | n + 1, p, e, e' =>
    if Inox.Lowered.exprEq 1000 e e' then some []
    else if ((geval 100 e).bind Inox.Steps.AcceptsCalls.litOf).any (Inox.Lowered.exprEq 1000 · e') then
      some [⟨"evaluate", p, e'⟩]
    else match view e, view e' with
      | some (op, es), some (_, es') =>
        if es.length == es'.length && Inox.Lowered.exprEq 1000 (op es') e' then
          (((es.zip es').zipIdx 1).mapM fun ((a, a'), i) => valueSteps n (p ++ [i]) a a').map List.flatten
        else none
      | _, _ => none

/-- The steps from `e` at the position `p` to `e'`, `n` deep, where they differ in the bodies of their
lambdas, with the names of `e` for the parameters. -/
def alignSteps : Nat → List Nat → Expr → Expr → List Step
  | 0, _, _, _ => []
  | n + 1, p, e, e' =>
    let args := fun (es es' : List Expr) =>
      ((es.zip es').zipIdx 1).flatMap fun ((a, a'), i) => alignSteps n (p ++ [i]) a a'
    match e, e' with
    | .Lambda ps b, .Lambda ps' b' =>
      alignSteps n (p ++ [2]) b (((param_ids ps').zip (param_ids ps)).foldl
        (fun e (x, y) => if x = y then e else putVar x (.Variable y) e) b')
    | .ADT _ _ es, .ADT _ _ es' | .Tuple es, .Tuple es' => args es es'
    | e, e' => (valueSteps 100 p e e').getD [⟨"logic", p, e'⟩]

/-- The steps that give the operands of the connectives of the proposition `e` at the position `p`, `n`
deep under quantifiers, the shape of Booleans: twice their negation, where they don't have it. -/
def shapeSteps : Nat → List Nat → Expr → List Step
  | 0, _, _ => []
  | n + 1, p, e => match e with
    | .Forall _ b => shapeSteps n (p ++ [2]) b
    | .PropAnd es | .PropOr es => (es.zipIdx 1).flatMap fun (a, i) => shapeSteps n (p ++ [i]) a
    | .PropImplies a b => shapeSteps n (p ++ [1]) a ++ shapeSteps n (p ++ [2]) b
    | e => if Inox.Simplified.boolShaped 1000 e || Inox.FMono.propForm e then [] else
      [⟨"logic", p, .Not (.Not e)⟩]

/-- The steps in between of a step at `p` that takes quantifiers out of the proposition `t`, whose
connective becomes the one of Booleans in `t'`: the quantifiers come out where the operands have the shape of
Booleans (`shapeSteps`), which they lose again in the quantifier that comes out. -/
def prenexSteps (p : List Nat) (t t' : Expr) : List Step :=
  let shape := fun e => if Inox.Simplified.boolShaped 1000 e then e else .Not (.Not e)
  let back := fun (es : List Expr) => (es.zipIdx 1).filterMap fun (e, i) =>
    if Inox.Simplified.boolShaped 1000 e then none else some ⟨"logic", p ++ [2, i], e⟩
  match shapeSteps 100 p t, t' with
  | [], _ => []
  | ss, .Forall ps (.And es) => ss ++ ⟨"prenex", p, .Forall ps (.And (es.map shape))⟩ :: back es
  | ss, .Forall ps (.Or es) => ss ++ ⟨"prenex", p, .Forall ps (.Or (es.map shape))⟩ :: back es
  | ss, .Forall ps (.Implies a b) => ss ++ ⟨"prenex", p, .Forall ps (.Implies (shape a) (shape b))⟩ :: back [a, b]
  | _, _ => []

/-- The operand `i` of `e`, also in the body of a binder, and what `e` is of another one. -/
def operandAt (e : Expr) (i : Nat) : Option (Expr × (Expr → Expr)) :=
  let arg := fun (es : List Expr) (mk : List Expr → Expr) =>
    if i = 0 then none else es[i - 1]?.map fun a => (a, fun b => mk (es.set (i - 1) b))
  match e with
  | .Let x v b => if i = 2 then some (b, .Let x v) else none
  | .Lambda ps b => if i = 2 then some (b, .Lambda ps) else none
  | .Forall ps b => if i = 2 then some (b, .Forall ps) else none
  | .PropNot (.Forall ps (.PropNot b)) =>
    if i = 2 then some (b, fun b => .PropNot (.Forall ps (.PropNot b))) else arg [.Forall ps (.PropNot b)] (ofOp1 .PropNot)
  | .PropNot (.Forall ps (.Not b)) =>
    if i = 2 then some (b, fun b => .PropNot (.Forall ps (.Not b))) else arg [.Forall ps (.Not b)] (ofOp1 .PropNot)
  | .PropNot a => arg [a] (ofOp1 .PropNot)
  | .IfExpr a b c => arg [a, b, c] (ofOp3 .IfExpr)
  | .PropIf a b c => arg [a, b, c] (ofOp3 .PropIf)
  | .Assume a b => arg [a, b] (ofOp2 .Assume)
  | .Implies a b => arg [a, b] (ofOp2 .Implies)
  | .PropAssume a b => arg [a, b] (ofOp2 .PropAssume)
  | .PropImplies a b => arg [a, b] (ofOp2 .PropImplies)
  | .PropEquals a b => arg [a, b] (ofOp2 .PropEquals)
  | .And es => arg es .And
  | .Or es => arg es .Or
  | .PropAnd es => arg es .PropAnd
  | .PropOr es => arg es .PropOr
  | e => (view e).bind fun (op, es) => arg es op

/-- The steps of the step `s` at the position `p` of `e`, which is at the position `q`, and what they make
of `e`, where the operands of the connectives of propositions on the way know of the Booleans before them: an
operand of a disjunction is that of a conditional on these while the step is taken, and so on. -/
def pathGo (s : Step) : Nat → List Nat → Expr → List Nat → Option (List Step × Expr)
  | _, q, _, [] => some ([⟨s.rule, q, s.result⟩], s.result)
  | 0, _, _, _ => none
  | n + 1, q, e, i :: p =>
    let bools := fun (es : List Expr) => (es.take (i - 1)).filter (!Inox.FMono.propForm ·)
    -- the conditional `ite` of the operand, whose branch `j` it is
    let guarded := fun (ite : Expr → Expr) (j : Nat) => do
      let (a, mk) ← operandAt e i
      let (ss, a') ← pathGo s n (q ++ [i, j]) a p
      return (⟨"logic", q, mk (ite a)⟩ :: ss ++ [⟨"logic", q, mk a'⟩], mk a')
    let plain := do
      let (a, mk) ← operandAt e i
      let (ss, a') ← pathGo s n (q ++ [i]) a p
      return (ss, mk a')
    match e with
    | .PropOr es => match bools es with
      | [] => plain
      | [c] => guarded (.IfExpr c (.BooleanLiteral true)) 3
      | cs => guarded (.IfExpr (.Or cs) (.BooleanLiteral true)) 3
    | .PropAnd es => match bools es with
      | [] => plain
      | [c] => guarded (.IfExpr c · (.BooleanLiteral false)) 2
      | cs => guarded (.IfExpr (.And cs) · (.BooleanLiteral false)) 2
    | .PropImplies c _ => if i = 2 && !Inox.FMono.propForm c then
        guarded (.IfExpr c · (.BooleanLiteral true)) 2 else plain
    | _ => plain

/-- The steps of `pathGo`, where there are others than `s`. -/
def pathSteps (e : Expr) (s : Step) : List Step :=
  match pathGo s 1000 [] e s.pos with
  | some (ss@(_ :: _ :: _), _) => ss
  | _ => []

/-- The steps in between of the step `s` of `e`, but for the last one that renames the parameters of the
lambdas of its result: those of the evaluation of a ground call, and those of a simplification that also
puts the value of a let in the places of its variable, which come first, and those of `prenexSteps`
and of `pathSteps`. -/
def callSteps (fns : List FunDef) (e : Expr) (s : Step) : List Step :=
  match s.rule, termAt s.pos e with
  | "evaluate", some t@(.FunctionInvocation _ _ _) | "evaluate", some t@(.Application _ _) =>
    let (ss, r) := evalSteps fns 100 s.pos t
    ss ++ alignSteps 100 s.pos r s.result
  | "logic", some (.Let x v b) =>
    match occAt x 1000 b with
    | [] => pathSteps e s
    | qs => qs.map (fun q => ⟨"expand", s.pos ++ 2 :: q, v⟩) ++ [s]
  | "prenex", some t => prenexSteps s.pos t s.result
  | _, _ => pathSteps e s

end Inox.Joined.CallSteps
