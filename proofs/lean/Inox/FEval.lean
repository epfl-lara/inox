/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.MonoAll
import all Inox.Semantics

@[expose] public section


/-!
# The evaluator with a graph for the functions that no equation defines, and with a truth for
the quantifiers that are assumed

`fevalA A G` is a copy of the evaluator of the semantics (`eval`) where a call of a function `f`
with `G f = some g` has the result `g` of its arguments, whatever the program says of `f`: a
function of the query that no equation defines may then be any function of its arguments, such as
the application of a closure of the input in the program of the input.

The semantics never evaluates a proposition: a quantifier or a connective of propositions
evaluates to a value that holds its term, and whether it holds is not a matter of evaluation.
`fevalA` does the same. The semantics goes through the assumption of a proposition without
deciding it either, and the theorems about certificates are about the evaluations in which the
assumed propositions hold: that is their hypothesis, which the evaluator carries. It goes through
the assumption of a proposition only where the proposition holds, is stuck where it fails, and
has no value where it does neither.

Whether a proposition holds or fails is `ftruthA`, defined with the evaluator: a negation holds
when its operand fails, the connectives read their operands in order, as those of Booleans do,
and an operand that isn't a proposition is evaluated, to a Boolean or to a proposition. A
quantifier holds or fails as the assignment `A` says.

`feval G O P` is `fevalA` with the assignment `asmC G O P`, the truth of quantifiers: a
quantifier holds when each instance at values of the types of its parameters holds with some
fuel, which may differ from an instance to the next, and fails when one fails. The instances are
read with the same evaluator, so that the propositions that they assume hold too. That is a
definition by recursion on a depth (`Depth`), which is well-founded: the instances of a
quantifier are read with the truth of quantifiers at the depths below (`asmD`), and `asmC` is
the truth at a depth that reaches them all (`dstar`).
-/

set_option linter.unusedVariables false

namespace Inox.FMono
open Inox.Semantics

/-- The expressions that `ftruthA` reads as propositions, without evaluating them: those that
evaluate to a value that holds them, which the oracle's `prop-holds` and `prop-fails` answer. -/
def propForm : Expr → Bool
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .PropIf _ _ _ | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | _ => false

end Inox.FMono

namespace Inox.Semantics

noncomputable section

open Classical

/-- A graph answers the calls of some functions, the applications of some function values, the
selections of some fields and the calls of some uninterpreted functions: `G f = some g` gives the
result `g vs` to the calls of `f` to the values `vs`, `G.app v = some g` to the applications of `v`
to them, `G.sel s = some g` the result `g v` to the selections of the field `s` of the value `v`, and
`G.unint f tps = some g` the result `g vs` to the calls of the uninterpreted function `f` at the types
`tps`. The lambdas evaluate to the members `G.clo v` that the graph takes for their closures `v`: these themselves,
or closures that capture other members of the classes of the captured values. -/
structure Graph where
  call : Id → Option (List Value → Result Value)
  app : Value → Option (List Value → Result Value) := fun _ => none
  sel : Id → Option (Value → Result Value) := fun _ => none
  unint : Id → List Ty → Option (List Value → Result Value) := fun _ _ => none
  clo : Value → Value := fun v => v

instance : CoeFun Graph (fun _ => Id → Option (List Value → Result Value)) := ⟨Graph.call⟩

/-- The graph answers no application and no call of an uninterpreted function: those of closures
evaluate their bodies, and the calls those of the interpretations. Lambdas evaluate to their closures. -/
class Graph.Unfolds (G : Graph) : Prop where
  app : ∀ v, G.app v = none
  unint : ∀ f tps, G.unint f tps = none
  clo : ∀ v, G.clo v = v

theorem Graph.clo_unfolds (G : Graph) [h : G.Unfolds] (v : Value) : G.clo v = v := h.clo v

/-- The graph answers no selection: selections read the fields of the values. -/
class Graph.Reads (G : Graph) : Prop where
  sel : ∀ s, G.sel s = none

/-- The field `sel` of the value `v` of `P`, as a selection reads it where no graph answers it. -/
def selectField (P : Program) (v : Value) (sel : Id) : Result Value :=
  match v with
  | .ADTV c _ vs => match P with
    | .Program _ cs _ _ _ _ => match lookup_ctor cs c with
      | .Ok (.Constructor _ _ fields) => select_field fields vs sel
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
  | _ => .Stuck

/-- The selection `sel` of the value `v` of `P`, which the graph `G` answers where it has an answer. -/
def Graph.select (G : Graph) (P : Program) (sel : Id) (v : Value) : Result Value :=
  match G.sel sel with
  | some g => g v
  | none => selectField P v sel

theorem Graph.select_reads (G : Graph) [h : G.Reads] (P : Program) (sel : Id) (v : Value) :
    G.select P sel v = selectField P v sel := by
  simp only [Graph.select, h.sel]

/-- A truth assignment says of some quantifiers, of an environment, parameters and a body, whether
they hold (`fa`), and of some propositions assumed in an environment whether they hold (`as`). -/
structure Asm where
  fa : Env → List Param → Expr → Option Bool
  as : Env → Expr → Option Bool

instance : CoeFun Asm (fun _ => Env → List Param → Expr → Option Bool) := ⟨Asm.fa⟩

/-- An assignment says what another one does, where that one says something. -/
def Asm.Le (A A' : Asm) : Prop :=
  (∀ env ps b r, A env ps b = some r → A' env ps b = some r) ∧
    ∀ env p r, A.as env p = some r → A'.as env p = some r

theorem Asm.Le.refl (A : Asm) : A.Le A := ⟨fun _ _ _ _ h => h, fun _ _ _ h => h⟩

theorem Asm.Le.trans {A B C : Asm} (h : A.Le B) (h' : B.Le C) : A.Le C :=
  ⟨fun _ _ _ _ e => h'.1 _ _ _ _ (h.1 _ _ _ _ e), fun _ _ _ e => h'.2 _ _ _ (h.2 _ _ _ e)⟩

/-- The membership of `a` in `xs` by extensional equality is decided: the oracle's answers to
`ext_equal` of `a` and each element are determined (`Oracle.Det`), or one of them is determined by
class (`Oracle.WFC`) to be `true`, or all of them are determined by class. -/
def ExtMemDet (O : Oracle) (P : Program) (xs : List Value) (a : Value) : Prop :=
  (∀ x ∈ xs, O.Det (.ext_equal P a x) (O.ext_equal P a x)) ∨
  (∃ x ∈ xs, O.WFC (.ext_equal P a x) ∧ O.ext_equal P a x = true) ∨
  (∀ x ∈ xs, O.WFC (.ext_equal P a x))

/-- The inclusion of `xs` in `ys` by extensional equality is decided: the membership of each
element of `xs` is, or that of one of them is decided to be `false`. -/
def ExtSubDet (O : Oracle) (P : Program) (xs ys : List Value) : Prop :=
  (∀ x ∈ xs, ExtMemDet O P ys x) ∨ (∃ x ∈ xs, ExtMemDet O P ys x ∧ ext_member O P ys x = false)

theorem ext_member_true {O : Oracle} {P : Program} {a x : Value} {xs : List Value} (hx : x ∈ xs)
    (h : O.ext_equal P a x = true) : ext_member O P xs a = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [ext_member]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · simp [ih hx]

theorem ext_subset_false {O : Oracle} {P : Program} {xs ys : List Value} {x : Value} (hx : x ∈ xs)
    (h : ext_member O P ys x = false) : ext_subset O P xs ys = false := by
  induction xs with
  | nil => cases hx
  | cons y zs ih =>
    rw [ext_subset]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · simp [ih hx]

mutual
def fcallA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) : Result Value :=
  (if _h : fuel ≤ (0 : Int) then
    Result.OutOfFuel
  else
    (match G f with
    | (Option.some g) => (g vs)
    | Option.none =>
    (match P with
    | (Program.Program fs _ _ _ _ _) =>
      (match (lookup_fun fs f) with
      | Result.Ok fd =>
        (match fd with
        | (FunDef.FunDef _ tparams params _ _ body) =>
          (match (bind_all params vs) with
          | Result.Ok bs =>
            (fevalA A G O P (fuel - (1 : Int)) (Env.Env (bind_types tparams tps tenv) bs) body)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))))
termination_by (fuel.toNat, 0, 0)

def fevalA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  match e with
  | (Expr.Assume pred body) =>
    (match (feval_boolA A G O P fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (fevalA A G O P fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Variable x) =>
    (lookup_var (env_vars env) x)
  | (Expr.Let x value body) =>
    (match (fevalA A G O P fuel env value) with
    | Result.Ok v =>
      (fevalA A G O P fuel (env_bind env x v) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Application callee args) =>
    (match (fevalA A G O P fuel env callee) with
    | Result.Ok f =>
      (match (feval_listA A G O P fuel env args) with
      | Result.Ok vs =>
        (fapplyA A G O P fuel f vs)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Lambda params body) =>
    (Result.Ok (G.clo (Value.ClosureV params body (capture env e))))
  | (Expr.Forall params body) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropAnd _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropOr _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropImplies _ _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropNot _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropEquals _ _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropIf _ _ _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtEquals _ _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtElementOfSet _ _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtSubsetOf _ _) => (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropAssume pred body) =>
    (match A.as env pred with
    | Option.some true => (fevalA A G O P fuel env body)
    | Option.some false => Result.Stuck
    | Option.none => Result.OutOfFuel)
  | (Expr.UninterpretedCall f tps args) =>
    (match (feval_listA A G O P fuel env args) with
    | Result.Ok vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match G.unint f (erase_all (O.resolve_all (env_types env) tps)) with
        | Option.some g => g vs
        | Option.none =>
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (match (lookup_interpretation is f (erase_all (O.resolve_all (env_types env) tps))) with
          | Result.Ok i =>
            (match i with
            | (Interpretation.Interpretation _ _ params _ _ body) =>
              (match (bind_all params vs) with
              | Result.Ok bs =>
                (fevalA A G O P (fuel - (1 : Int)) (Env.Env List.nil bs) body)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | Expr.Error =>
    Result.Stuck
  | (Expr.FunctionInvocation f tps args) =>
    (match (feval_listA A G O P fuel env args) with
    | Result.Ok vs =>
      (fcallA A G O P fuel f tps (env_types env) vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IfExpr cond thenn elze) =>
    (match (feval_boolA A G O P fuel env cond) with
    | Result.Ok b =>
      (if _h : b = true then
        (fevalA A G O P fuel env thenn)
      else
        (fevalA A G O P fuel env elze))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.CharLiteral c) =>
    (Result.Ok (Value.CharV c))
  | (Expr.BVLiteral s w x) =>
    (Result.Ok (Value.BVV s w x))
  | (Expr.IntegerLiteral i) =>
    (Result.Ok (Value.IntV i))
  | (Expr.FractionLiteral n d) =>
    (real n d)
  | (Expr.FPLiteral e s x) =>
    (Result.Ok (Value.FPV e s (fp_canonical e s x)))
  | (Expr.BooleanLiteral b) =>
    (Result.Ok (Value.BoolV b))
  | (Expr.StringLiteral cs) =>
    (Result.Ok (Value.StringV cs))
  | Expr.UnitLiteral =>
    (Result.Ok Value.UnitV)
  | Expr.RoundNearestTiesToEven =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNE))
  | Expr.RoundNearestTiesToAway =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNA))
  | Expr.RoundTowardPositive =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTP))
  | Expr.RoundTowardNegative =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTN))
  | Expr.RoundTowardZero =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTZ))
  | (Expr.ADT c tps args) =>
    (match (feval_listA A G O P fuel env args) with
    | Result.Ok vs =>
      (fconstructA A G O P fuel env c tps vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IsConstructor adt c) =>
    (match (fevalA A G O P fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV d _ _) =>
        (Result.Ok (Value.BoolV (decide (c = d))))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ADTSelector adt sel) =>
    (match (fevalA A G O P fuel env adt) with
    | Result.Ok v =>
      (match G.sel sel with
      | (Option.some g) => (g v)
      | Option.none =>
      (match v with
      | (Value.ADTV c _ vs) =>
        (match P with
        | (Program.Program _ cs _ _ _ _) =>
          (match (lookup_ctor cs c) with
          | Result.Ok k =>
            (match k with
            | (Constructor.Constructor _ _ fields) =>
              (select_field fields vs sel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | _ =>
        Result.Stuck))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Equals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (match (O.value_eq P fuel a b) with
        | Result.Ok same =>
          (Result.Ok (Value.BoolV same))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.And es) =>
    (feval_andA A G O P fuel env es)
  | (Expr.Or es) =>
    (feval_orA A G O P fuel env es)
  | (Expr.Implies lhs rhs) =>
    (match (feval_boolA A G O P fuel env lhs) with
    | Result.Ok a =>
      (if _h : a = true then
        (match (feval_boolA A G O P fuel env rhs) with
        | Result.Ok b =>
          (Result.Ok (Value.BoolV b))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      else
        (Result.Ok (Value.BoolV true)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Not expr) =>
    (match (feval_boolA A G O P fuel env expr) with
    | Result.Ok a =>
      (Result.Ok (Value.BoolV (!a)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringConcat lhs rhs) =>
    (match (feval_stringA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (feval_stringA A G O P fuel env rhs) with
      | Result.Ok b =>
        (Result.Ok (Value.StringV (append_chars a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubString expr start end_) =>
    (match (feval_stringA A G O P fuel env expr) with
    | Result.Ok cs =>
      (match (feval_intA A G O P fuel env start) with
      | Result.Ok b =>
        (match (feval_intA A G O P fuel env end_) with
        | Result.Ok c =>
          (if _h : (b < (0 : Int)) ∨ (c ≤ b) then
            (Result.Ok (Value.StringV List.nil))
          else
            (Result.Ok (Value.StringV (take (c - b) (drop b cs)))))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringLength expr) =>
    (match (feval_stringA A G O P fuel env expr) with
    | Result.Ok cs =>
      (Result.Ok (Value.IntV (length cs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Plus lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_plus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Minus lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_minus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.UMinus expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (arith_neg a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Times lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_times a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Division lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_div a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Remainder lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_rem a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Modulo lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (arith_mod a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessThan lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterThan lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessEquals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterEquals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNot expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAnd lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AndOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVOr lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.OrOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVXor lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.XorOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVShiftLeft lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.ShiftLeftOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAShiftRight lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVLShiftRight lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.LShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNarrowingCast expr w) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVWideningCast expr w) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVUnsignedToSigned expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV false w x) =>
        (Result.Ok (Value.BVV true w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVSignedToUnsigned expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV true w x) =>
        (Result.Ok (Value.BVV false w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVToInt expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.IntV (bv_int s w x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IntToBV w s expr) =>
    (match (feval_intA A G O P fuel env expr) with
    | Result.Ok i =>
      (Result.Ok (bv s w i))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPEquals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPEqRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAdd rm lhs rhs) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env lhs) with
      | Result.Ok a =>
        (match (fevalA A G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPAddOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPSub rm lhs rhs) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env lhs) with
      | Result.Ok a =>
        (match (fevalA A G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPSubOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPUMinus expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_neg e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFMA rm e1 e2 e3) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env e1) with
      | Result.Ok a =>
        (match (fevalA A G O P fuel env e2) with
        | Result.Ok b =>
          (match (fevalA A G O P fuel env e3) with
          | Result.Ok c =>
            (match a with
            | (Value.FPV e s x) =>
              (match b with
              | (Value.FPV e2 s2 y) =>
                (match c with
                | (Value.FPV e3 s3 z) =>
                  (if _h : ((e = e2) ∧ (s = s2)) ∧ ((e = e3) ∧ (s = s3)) then
                    (Result.Ok (Value.FPV e s (fp_fma m e s x y z)))
                  else
                    Result.Stuck)
                | _ =>
                  Result.Stuck)
              | _ =>
                Result.Stuck)
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMul rm lhs rhs) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env lhs) with
      | Result.Ok a =>
        (match (fevalA A G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPMulOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPDiv rm lhs rhs) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env lhs) with
      | Result.Ok a =>
        (match (fevalA A G O P fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPDivOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAbs expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_abs e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMax lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMin lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMinOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPRound rm expr) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_round_integral m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Sqrt rm expr) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_sqrt m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPCast e s rm expr) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env expr) with
      | Result.Ok a =>
        (match (fp_cast m e s a) with
        | Result.Ok x =>
          (Result.Ok (Value.FPV e s x))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFromBinary e s expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV _ w x) =>
        (if _h : w = (e + s) then
          (Result.Ok (Value.FPV e s (fp_canonical e s x)))
        else
          Result.Stuck)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToBV w sg rm expr) =>
    (match (feval_rmA A G O P fuel env rm) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (let lo := (if _h : sg = true then
              ((0 : Int) - (pow2 (w - (1 : Int))))
            else
              (0 : Int))
          (let hi := (if _h : sg = true then
              ((pow2 (w - (1 : Int))) - (1 : Int))
            else
              ((pow2 w) - (1 : Int)))
          (Result.Ok (bv sg w (fp_to_int m e s x lo hi)))))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToReal expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (if _h : ((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true) then
          Result.Stuck
        else
          (match (fp_rat e s x) with
          | (Rat.Rat n d) =>
            (real n d)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessThan lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterThan lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessEquals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterEquals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsZero expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.ZeroClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsInfinite expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.InfiniteClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNaN expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NaNClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNegative expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NegativeClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsPositive expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.PositiveClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNormal expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsSubnormal expr) =>
    (match (fevalA A G O P fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.SubnormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Tuple es) =>
    (match (feval_listA A G O P fuel env es) with
    | Result.Ok vs =>
      (Result.Ok (Value.TupleV vs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.TupleSelect tuple i) =>
    (match (fevalA A G O P fuel env tuple) with
    | Result.Ok t =>
      (match t with
      | (Value.TupleV vs) =>
        (nth vs i)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteSet es base) =>
    (match (feval_listA A G O P fuel env es) with
    | Result.Ok vs =>
      (match (set_insert_all O P fuel List.nil vs) with
      | Result.Ok xs =>
        (Result.Ok (Value.SetV (O.resolve (env_types env) base) xs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetAdd set elem) =>
    (match (feval_setA A G O P fuel env set) with
    | Result.Ok s =>
      (match (fevalA A G O P fuel env elem) with
      | Result.Ok v =>
        (match (set_insert O P fuel (set_elems s) v) with
        | Result.Ok ys =>
          (Result.Ok (set_with s ys))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ElementOfSet elem set) =>
    (match (fevalA A G O P fuel env elem) with
    | Result.Ok v =>
      (match (feval_setA A G O P fuel env set) with
      | Result.Ok s =>
        (match (O.set_contains P fuel (set_elems s) v) with
        | Result.Ok in_ =>
          (Result.Ok (Value.BoolV in_))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubsetOf lhs rhs) =>
    (match (feval_setA A G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_setA A G O P fuel env rhs) with
      | Result.Ok u =>
        (match (O.subset P fuel (set_elems s) (set_elems u)) with
        | Result.Ok sub =>
          (Result.Ok (Value.BoolV sub))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetIntersection lhs rhs) =>
    (match (feval_setA A G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_setA A G O P fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) true) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetUnion lhs rhs) =>
    (match (feval_setA A G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_setA A G O P fuel env rhs) with
      | Result.Ok u =>
        (match (set_insert_all O P fuel (set_elems s) (set_elems u)) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetDifference lhs rhs) =>
    (match (feval_setA A G O P fuel env lhs) with
    | Result.Ok s =>
      (match (feval_setA A G O P fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) false) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteBag es base) =>
    (match (feval_bag_entriesA A G O P fuel env List.nil es) with
    | Result.Ok xs =>
      (Result.Ok (Value.BagV (O.resolve (env_types env) base) xs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagAdd bag elem) =>
    (match (feval_bagA A G O P fuel env bag) with
    | Result.Ok b =>
      (match (fevalA A G O P fuel env elem) with
      | Result.Ok v =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (match (bag_set O P fuel (bag_entries b) v (n + (1 : Int))) with
          | Result.Ok ys =>
            (Result.Ok (bag_with b ys))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MultiplicityInBag elem bag) =>
    (match (fevalA A G O P fuel env elem) with
    | Result.Ok v =>
      (match (feval_bagA A G O P fuel env bag) with
      | Result.Ok b =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (Result.Ok (Value.IntV n))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagIntersection lhs rhs) =>
    (match (feval_bagA A G O P fuel env lhs) with
    | Result.Ok b =>
      (match (feval_bagA A G O P fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.IntersectionOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagUnion lhs rhs) =>
    (match (feval_bagA A G O P fuel env lhs) with
    | Result.Ok b =>
      (match (feval_bagA A G O P fuel env rhs) with
      | Result.Ok c =>
        (match (bag_add_all O P fuel (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagDifference lhs rhs) =>
    (match (feval_bagA A G O P fuel env lhs) with
    | Result.Ok b =>
      (match (feval_bagA A G O P fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.DifferenceOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteMap pairs default kt vt) =>
    (match (feval_map_entriesA A G O P fuel env List.nil pairs) with
    | Result.Ok xs =>
      (match (fevalA A G O P fuel env default) with
      | Result.Ok d =>
        (Result.Ok (Value.MapV (O.resolve (env_types env) kt) (O.resolve (env_types env) vt) xs d))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapApply map key) =>
    (match (fevalA A G O P fuel env map) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env key) with
      | Result.Ok k =>
        (match m with
        | (Value.MapV _ _ xs d) =>
          (O.map_get P fuel xs k d)
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapUpdated map key value) =>
    (match (fevalA A G O P fuel env map) with
    | Result.Ok m =>
      (match (fevalA A G O P fuel env key) with
      | Result.Ok k =>
        (match (fevalA A G O P fuel env value) with
        | Result.Ok v =>
          (match m with
          | (Value.MapV kt vt xs d) =>
            (match (map_put O P fuel xs k v) with
            | Result.Ok ys =>
              (Result.Ok (Value.MapV kt vt ys d))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapMerge mask map1 map2) =>
    (match (feval_setA A G O P fuel env mask) with
    | Result.Ok ks =>
      (match (fevalA A G O P fuel env map1) with
      | Result.Ok m1 =>
        (match (fevalA A G O P fuel env map2) with
        | Result.Ok m2 =>
          (match m1 with
          | (Value.MapV _ _ xs d1) =>
            (match m2 with
            | (Value.MapV kt vt ys d2) =>
              (match (map_without O P fuel ys (set_elems ks)) with
              | Result.Ok rest =>
                (match (map_take O P fuel rest (set_elems ks) xs d1) with
                | Result.Ok zs =>
                  (Result.Ok (Value.MapV kt vt zs d2))
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 0)

def feval_listA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result (List Value) :=
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons e rest) =>
    (match (fevalA A G O P fuel env e) with
    | Result.Ok v =>
      (match (feval_listA A G O P fuel env rest) with
      | Result.Ok vs =>
        (Result.Ok (List.cons v vs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def feval_intA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  (match (fevalA A G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.IntV i) =>
      (Result.Ok i)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_boolA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Bool :=
  (match (fevalA A G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BoolV b) =>
      (Result.Ok b)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def fconstructA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (c : Id) (tps : List Ty) (vs : List Value) : Result Value :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match (lookup_ctor cs c) with
    | Result.Ok k =>
      (match k with
      | (Constructor.Constructor _ s _) =>
        (match (lookup_sort ss s) with
        | Result.Ok srt =>
          (match srt with
          | (ADTSort.Sort _ _ Option.none _) =>
            (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
          | (ADTSort.Sort _ _ (Option.some inv) _) =>
            (match (fcallA A G O P fuel inv tps (env_types env) (List.cons (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) List.nil)) with
            | Result.Ok holds =>
              (match holds with
              | (Value.BoolV true) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | (Value.PropV t penv) =>
                (match A.as penv t with
                | Option.some true => (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
                | Option.some false => Result.Stuck
                | Option.none => Result.OutOfFuel)
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, 0, 1)

def feval_andA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV true))
  | (List.cons e rest) =>
    (match (feval_boolA A G O P fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (feval_andA A G O P fuel env rest)
      else
        (Result.Ok (Value.BoolV false)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def feval_orA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV false))
  | (List.cons e rest) =>
    (match (feval_boolA A G O P fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (Result.Ok (Value.BoolV true))
      else
        (feval_orA A G O P fuel env rest))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def fapplyA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (f : Value) (vs : List Value) : Result Value :=
  (match G.app f with
  | (Option.some g) => (if fuel ≤ (0 : Int) then Result.OutOfFuel else g vs)
  | Option.none =>
  (match f with
  | (Value.ClosureV params body (Env.Env tys vars)) =>
    (if _h : fuel ≤ (0 : Int) then
      Result.OutOfFuel
    else
      (match (bind_all (param_ids params) vs) with
      | Result.Ok bs =>
        (fevalA A G O P (fuel - (1 : Int)) (Env.Env tys (append_env bs vars)) body)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
  | _ =>
    Result.Stuck))
termination_by (fuel.toNat, 0, 0)

def feval_rmA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result RoundingMode :=
  (match (fevalA A G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.RoundingModeV rm) =>
      (Result.Ok rm)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_stringA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result (List Int) :=
  (match (fevalA A G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.StringV cs) =>
      (Result.Ok cs)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_setA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (fevalA A G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.SetV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_bagA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (fevalA A G O P fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BagV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def feval_bag_entriesA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (acc : List BagEntry) (es : List ExprPair) : Result (List BagEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k c) rest) =>
    (match (fevalA A G O P fuel env k) with
    | Result.Ok v =>
      (match (feval_intA A G O P fuel env c) with
      | Result.Ok n =>
        (match (bag_set O P fuel acc v n) with
        | Result.Ok acc2 =>
          (feval_bag_entriesA A G O P fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def feval_map_entriesA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (acc : List MapEntry) (es : List ExprPair) : Result (List MapEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k v) rest) =>
    (match (fevalA A G O P fuel env k) with
    | Result.Ok kv =>
      (match (fevalA A G O P fuel env v) with
      | Result.Ok vv =>
        (match (map_put O P fuel acc kv vv) with
        | Result.Ok acc2 =>
          (feval_map_entriesA A G O P fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

/-- Whether a proposition holds (`Ok true`) or fails (`Ok false`), with the assignment `A` for
its quantifiers: the connectives read their operands in order, and an operand that isn't a
proposition is evaluated, to a Boolean or to a proposition, which is then read with one unit of
fuel less. A proposition value whose term isn't a proposition neither holds nor fails, as in the
semantics, where `prop-holds` and `prop-fails` are false of it. An equality of functions
(`ExtEquals`) evaluates its operands and holds as the oracle's answer to `ext_equal` of their
values, where that answer is determined (`Oracle.Det`) or determined by class (`Oracle.WFC`);
elsewhere it is undecided. The membership of a function in a set (`ExtElementOfSet`) evaluates
its operands and holds as `ext_member` of them, where that membership is decided by the answers
that are determined (`ExtMemDet`). The inclusion of a set of functions in another
(`ExtSubsetOf`) evaluates its operands and holds as `ext_subset` of them, where that inclusion is
decided likewise (`ExtSubDet`). -/
def ftruthA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (e : Expr) : Result Bool :=
  match e with
  | (Expr.Forall params body) =>
    (match A env params body with
    | Option.some r => Result.Ok r
    | Option.none => Result.OutOfFuel)
  | (Expr.PropAnd es) => (ftruth_allA A G O P fuel env es)
  | (Expr.PropOr es) => (ftruth_anyA A G O P fuel env es)
  | (Expr.PropImplies lhs rhs) =>
    (match (ftruthA A G O P fuel env lhs) with
    | Result.Ok b =>
      (if _h : b = true then
        (ftruthA A G O P fuel env rhs)
      else
        (Result.Ok true))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.PropNot a) =>
    (match (ftruthA A G O P fuel env a) with
    | Result.Ok b => (Result.Ok (!b))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.PropEquals lhs rhs) =>
    (match (ftruthA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (ftruthA A G O P fuel env rhs) with
      | Result.Ok b => (Result.Ok (a == b))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.PropIf cond thenn elze) =>
    (match (ftruthA A G O P fuel env cond) with
    | Result.Ok b =>
      (if _h : b = true then
        (ftruthA A G O P fuel env thenn)
      else
        (ftruthA A G O P fuel env elze))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ExtEquals lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok b =>
        (if _h : O.Det (.ext_equal P a b) (O.ext_equal P a b) ∨ O.WFC (.ext_equal P a b) then
          Result.Ok (O.ext_equal P a b)
        else
          Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ExtElementOfSet elem set) =>
    (match (fevalA A G O P fuel env elem) with
    | Result.Ok a =>
      (match (fevalA A G O P fuel env set) with
      | Result.Ok (Value.SetV _ xs) =>
        (if _h : ExtMemDet O P xs a then
          Result.Ok (ext_member O P xs a)
        else
          Result.OutOfFuel)
      | Result.Ok _ => Result.Stuck
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ExtSubsetOf lhs rhs) =>
    (match (fevalA A G O P fuel env lhs) with
    | Result.Ok (Value.SetV _ xs) =>
      (match (fevalA A G O P fuel env rhs) with
      | Result.Ok (Value.SetV _ ys) =>
        (if _h : ExtSubDet O P xs ys then
          Result.Ok (ext_subset O P xs ys)
        else
          Result.OutOfFuel)
      | Result.Ok _ => Result.Stuck
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Ok _ => Result.Stuck
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | leaf =>
    (match (fevalA A G O P fuel env leaf) with
    | Result.Ok (Value.BoolV b) => (Result.Ok b)
    | Result.Ok (Value.PropV t penv) =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else if Inox.FMono.propForm t then
        (ftruthA A G O P (fuel - (1 : Int)) penv t)
      else
        Result.Stuck)
    | Result.Ok _ => Result.Stuck
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 2)

def ftruth_allA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Bool :=
  (match es with
  | List.nil => (Result.Ok true)
  | (List.cons e rest) =>
    (match (ftruthA A G O P fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (ftruth_allA A G O P fuel env rest)
      else
        (Result.Ok false))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def ftruth_anyA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (es : List Expr) : Result Bool :=
  (match es with
  | List.nil => (Result.Ok false)
  | (List.cons e rest) =>
    (match (ftruthA A G O P fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (Result.Ok true)
      else
        (ftruth_anyA A G O P fuel env rest))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)
end

/-- Whether the instance of a quantifier of the parameters `params` and the body `body` at the
values `vs` holds or fails. -/
def ftinstanceA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (params : List Param) (vs : List Value) (body : Expr) : Result Bool :=
  (match env with
  | (Env.Env tys vars) =>
    (match (bind_all (param_ids params) vs) with
    | Result.Ok bs =>
      (ftruthA A G O P fuel (Env.Env tys (append_env bs vars)) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

/-- The instance of a quantifier of the parameters `params` and the body `body` at the values
`vs`. -/
def finstanceA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env) (params : List Param) (vs : List Value) (body : Expr) : Result Value :=
  (match env with
  | (Env.Env tys vars) =>
    (match (bind_all (param_ids params) vs) with
    | Result.Ok bs =>
      (fevalA A G O P fuel (Env.Env tys (append_env bs vars)) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

/-! ## The truth of quantifiers -/

/-- Whether the function values of the program may get stuck or diverge (`PartialFunctions`), in
which case the instances of a quantifier that get stuck don't count against it, as in the
semantics. -/
def partialFns : Program → Bool
  | .Program _ _ _ _ _ .PartialFunctions => true
  | .Program _ _ _ _ _ .TotalFunctions => false

/-- The depths of the truth of quantifiers: at `node g`, the instance at `vs` of the quantifier
`env`, `ps`, `b` is evaluated with the truth at the depth `g env ps b vs`. -/
inductive Depth : Type where
  | zero : Depth
  | node (g : Env → List Param → Expr → List Value → Depth) : Depth

/-- A depth with the truth of two depths. -/
def Depth.join : Depth → Depth → Depth
  | .zero, d => d
  | .node g, .zero => .node g
  | .node g, .node g' => .node fun env ps b vs => (g env ps b vs).join (g' env ps b vs)

/-- The truth of quantifiers at a depth: none at `zero`, and at `node g`, a quantifier is false
when an instance at values that are determined (by answers that answer equivalent questions
alike, `Oracle.WFC`) to be of the types of its parameters evaluates to `false` with some fuel, and
true when the instances at all values that aren't so determined to be of other types evaluate to
`true`, each with some fuel: as in the semantics, a quantifier holds
when its body holds whatever the answers of the questions of types that its definitions leave
open. The instances are evaluated in the environment that the quantifier captures, and the types
of its parameters in the one that they capture. Under `PartialFunctions`, the instances that get
stuck don't count, as in the semantics, while one that diverges makes the quantifier neither hold
nor fail. -/
def asmD (G : Graph) (O : Oracle) (P : Program) : Depth → Asm
  | .zero => ⟨fun _ _ _ => none, fun _ _ => none⟩
  | .node g => ⟨fun env0 ps b =>
    let env := capture env0 (.Forall ps b)
    let penv := capture env0 (.Forall ps (.BooleanLiteral true))
    if ∃ vs, O.WFC (.params_have_types P penv vs ps) ∧ O.params_have_types P penv vs ps = true ∧
        ∃ m, ftinstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Ok false then
      some false
    else if ∀ vs, (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
        (partialFns P = true → (∃ bs, bind_all (param_ids ps) vs = .Ok bs) → ¬ ∃ m, finstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Stuck) →
        ∃ m, ftinstanceA (asmD G O P (g env ps b vs)) G O P m env ps vs b = .Ok true then
      some true
    else none,
    fun env0 p =>
    let env := capture env0 p
    if ∃ m, ftruthA (asmD G O P (g env [] p [])) G O P m env p = .Ok true then some true
    else if ∃ m, ftruthA (asmD G O P (g env [] p [])) G O P m env p = .Ok false then some false
    else none⟩

/-- A depth at which the truth of a quantifier, and of the assumption of a proposition, is what it
is at any depth that gives it one: the instances of a quantifier, and an assumed proposition (as
the instance at no values of a quantifier of no parameters), are read at a depth that reaches both
of these. -/
def dstar (G : Graph) (O : Oracle) (P : Program) : Depth :=
  .node fun env ps b vs =>
    (if h : ∃ d, asmD G O P d env ps b ≠ none then
      match choose h with
      | .node g => g env ps b vs
      | .zero => .zero
    else .zero).join
    (if h : ps = [] ∧ vs = [] ∧ ∃ d, (asmD G O P d).as env b ≠ none then
      match choose h.2.2 with
      | .node g => g env [] b []
      | .zero => .zero
    else .zero)

/-- The truth of quantifiers and of assumptions. -/
def asmC (G : Graph) (O : Oracle) (P : Program) : Asm := asmD G O P (dstar G O P)

end

end Inox.Semantics

namespace Inox.Semantics
notation:max "feval_bag_entries " G:max O:max P:max => feval_bag_entriesA (asmC G O P) G O P
notation:max "feval_map_entries " G:max O:max P:max => feval_map_entriesA (asmC G O P) G O P
notation:max "feval_string " G:max O:max P:max => feval_stringA (asmC G O P) G O P
notation:max "feval_list " G:max O:max P:max => feval_listA (asmC G O P) G O P
notation:max "feval_bool " G:max O:max P:max => feval_boolA (asmC G O P) G O P
notation:max "feval_int " G:max O:max P:max => feval_intA (asmC G O P) G O P
notation:max "feval_and " G:max O:max P:max => feval_andA (asmC G O P) G O P
notation:max "feval_or " G:max O:max P:max => feval_orA (asmC G O P) G O P
notation:max "feval_rm " G:max O:max P:max => feval_rmA (asmC G O P) G O P
notation:max "feval_set " G:max O:max P:max => feval_setA (asmC G O P) G O P
notation:max "feval_bag " G:max O:max P:max => feval_bagA (asmC G O P) G O P
notation:max "fconstruct " G:max O:max P:max => fconstructA (asmC G O P) G O P
notation:max "fapply " G:max O:max P:max => fapplyA (asmC G O P) G O P
notation:max "fcall " G:max O:max P:max => fcallA (asmC G O P) G O P
notation:max "feval " G:max O:max P:max => fevalA (asmC G O P) G O P
notation:max "finstance " G:max O:max P:max => finstanceA (asmC G O P) G O P
notation:max "ftruth " G:max O:max P:max => ftruthA (asmC G O P) G O P
notation:max "ftruth_all " G:max O:max P:max => ftruth_allA (asmC G O P) G O P
notation:max "ftruth_any " G:max O:max P:max => ftruth_anyA (asmC G O P) G O P
notation:max "ftinstance " G:max O:max P:max => ftinstanceA (asmC G O P) G O P

end Inox.Semantics

namespace Inox.Semantics

/-- A selection is the one that the graph answers, of the value of the selected expression. -/
theorem fevalA_select (A : Asm) (G : Graph) (O : Oracle) (P : Program) (fuel : Int) (env : Env)
    (e : Expr) (sel : Id) :
    fevalA A G O P fuel env (.ADTSelector e sel) = match fevalA A G O P fuel env e with
      | .Ok v => G.select P sel v
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel := by
  rw [fevalA]
  rcases fevalA A G O P fuel env e with v | _ | _
  · dsimp only [Graph.select]
    cases G.sel sel with
    | some g => rfl
    | none =>
      dsimp only [selectField]
      cases v <;> try rfl
      cases P with
      | Program _ cs _ _ _ _ =>
      dsimp only
      cases lookup_ctor cs _ with
      | Ok k => cases k; rfl
      | Stuck => rfl
      | OutOfFuel => rfl
  · rfl
  · rfl

end Inox.Semantics
