/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.LamHasType
public import Inox.Joined.LamInstances
public import Inox.Joined.BodyVal
public import Inox.Joined.CallArgs
public import Inox.Joined.LamsPure
public import Inox.Joined.LamTyped
public import Inox.Joined.NoAsmFo
public import Inox.Joined.RecValued
public import Inox.Joined.SafeUnints
public import Inox.Joined.UnintInstances
public import Inox.Joined.OperandLam
public import Inox.ClosedEval
public import Inox.Refined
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

/-!
# Expressions that call uninterpreted functions, under total functions

Where the functions of the input are total, a call of an uninterpreted function has a value at
arguments of the types of its parameters, of the type of its result (`unint_tcv`). `typeU` finds the
type of the value of an expression with such calls (`typeU_ok`): it follows the calls, the functions
of the input and the variables that the expression binds. Of the other operations it asks `valued`
whether they have a value where their operands are variables of the types of theirs, so that it has
all those that `valued` has, at every type: integers, reals, bit-vectors, strings, tuples,
datatypes, sets, bags and maps. `typeH` finds the types that Inox gives the function values of variables, calls
and applications, whose applications have values too (`typeH_ok`). The arguments of the calls may be of any type of `typedTy` without
function values, or of a type that `typeH` finds, as `g` in `f(g)`. A lambda has its type where the two find
that of its body, at any values of its parameters.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes Inox.TypedTerms
open Eo SmtEval Smtm

/-! ## Operations and their operands -/

/-- The operation on two operands. -/
def op2 (f : Expr → Expr → Expr) : List Expr → Expr
  | [a, b] => f a b
  | _ => .UnitLiteral

/-- The operation on one operand. -/
def op1 (f : Expr → Expr) : List Expr → Expr
  | [a] => f a
  | _ => .UnitLiteral

/-- The operation on three operands. -/
def op3 (f : Expr → Expr → Expr → Expr) : List Expr → Expr
  | [a, b, c] => f a b c
  | _ => .UnitLiteral

/-- The operation on four operands. -/
def op4 (f : Expr → Expr → Expr → Expr → Expr) : List Expr → Expr
  | [a, b, c, d] => f a b c d
  | _ => .UnitLiteral

/-- The keys and the values of entries, in turn. -/
def unpair : List ExprPair → List Expr
  | [] => []
  | .ExprPair a b :: es => a :: b :: unpair es

/-- The entries of `unpair`. -/
def repair : List Expr → List ExprPair
  | a :: b :: es => .ExprPair a b :: repair es
  | _ => []

/-- The map of a default value and entries. -/
def opMap (K V : Ty) : List Expr → Expr
  | d :: es => .FiniteMap (repair es) d K V
  | [] => .UnitLiteral

/-- The operands of an operation, and the operation on others. A divisor that is a literal is none
of them. -/
def parts : Expr → Option (List Expr × (List Expr → Expr))
  | .Not a => some ([a], op1 .Not)
  | .And es => some (es, .And)
  | .Or es => some (es, .Or)
  | .Implies a b => some ([a, b], op2 .Implies)
  | .IfExpr c a b => some ([c, a, b], op3 .IfExpr)
  | .Equals a b => some ([a, b], op2 .Equals)
  | .Plus a b => some ([a, b], op2 .Plus)
  | .Minus a b => some ([a, b], op2 .Minus)
  | .Times a b => some ([a, b], op2 .Times)
  | .UMinus a => some ([a], op1 .UMinus)
  | .Division a b => some (if nzLit b then ([a], op1 (.Division · b)) else ([a, b], op2 .Division))
  | .Remainder a b => some (if nzLit b then ([a], op1 (.Remainder · b)) else ([a, b], op2 .Remainder))
  | .Modulo a b => some (if nzLit b then ([a], op1 (.Modulo · b)) else ([a, b], op2 .Modulo))
  | .LessThan a b => some ([a, b], op2 .LessThan)
  | .LessEquals a b => some ([a, b], op2 .LessEquals)
  | .GreaterThan a b => some ([a, b], op2 .GreaterThan)
  | .GreaterEquals a b => some ([a, b], op2 .GreaterEquals)
  | .StringLength a => some ([a], op1 .StringLength)
  | .StringConcat a b => some ([a, b], op2 .StringConcat)
  | .Tuple es => some (es, .Tuple)
  | .TupleSelect a i => some ([a], op1 (.TupleSelect · i))
  | .ADT c tps es => some (es, .ADT c tps)
  | .IsConstructor a c => some ([a], op1 (.IsConstructor · c))
  | .ADTSelector a f => some ([a], op1 (.ADTSelector · f))
  | .BVNot a => some ([a], op1 .BVNot)
  | .BVUnsignedToSigned a => some ([a], op1 .BVUnsignedToSigned)
  | .BVSignedToUnsigned a => some ([a], op1 .BVSignedToUnsigned)
  | .BVToInt a => some ([a], op1 .BVToInt)
  | .FPUMinus a => some ([a], op1 .FPUMinus)
  | .FPAbs a => some ([a], op1 .FPAbs)
  | .FPIsZero a => some ([a], op1 .FPIsZero)
  | .FPIsInfinite a => some ([a], op1 .FPIsInfinite)
  | .FPIsNaN a => some ([a], op1 .FPIsNaN)
  | .FPIsNegative a => some ([a], op1 .FPIsNegative)
  | .FPIsPositive a => some ([a], op1 .FPIsPositive)
  | .FPIsNormal a => some ([a], op1 .FPIsNormal)
  | .FPIsSubnormal a => some ([a], op1 .FPIsSubnormal)
  | .BVAnd a b => some ([a, b], op2 .BVAnd)
  | .BVOr a b => some ([a, b], op2 .BVOr)
  | .BVXor a b => some ([a, b], op2 .BVXor)
  | .BVShiftLeft a b => some ([a, b], op2 .BVShiftLeft)
  | .BVAShiftRight a b => some ([a, b], op2 .BVAShiftRight)
  | .BVLShiftRight a b => some ([a, b], op2 .BVLShiftRight)
  | .FPMax a b => some ([a, b], op2 .FPMax)
  | .FPMin a b => some ([a, b], op2 .FPMin)
  | .FPEquals a b => some ([a, b], op2 .FPEquals)
  | .FPLessThan a b => some ([a, b], op2 .FPLessThan)
  | .FPGreaterThan a b => some ([a, b], op2 .FPGreaterThan)
  | .FPLessEquals a b => some ([a, b], op2 .FPLessEquals)
  | .FPGreaterEquals a b => some ([a, b], op2 .FPGreaterEquals)
  | .SetAdd a b => some ([a, b], op2 .SetAdd)
  | .ElementOfSet a b => some ([a, b], op2 .ElementOfSet)
  | .SubsetOf a b => some ([a, b], op2 .SubsetOf)
  | .SetIntersection a b => some ([a, b], op2 .SetIntersection)
  | .SetUnion a b => some ([a, b], op2 .SetUnion)
  | .SetDifference a b => some ([a, b], op2 .SetDifference)
  | .BagAdd a b => some ([a, b], op2 .BagAdd)
  | .MultiplicityInBag a b => some ([a, b], op2 .MultiplicityInBag)
  | .BagIntersection a b => some ([a, b], op2 .BagIntersection)
  | .BagUnion a b => some ([a, b], op2 .BagUnion)
  | .BagDifference a b => some ([a, b], op2 .BagDifference)
  | .MapApply a b => some ([a, b], op2 .MapApply)
  | .FPAdd a b c => some ([a, b, c], op3 .FPAdd)
  | .FPSub a b c => some ([a, b, c], op3 .FPSub)
  | .FPMul a b c => some ([a, b, c], op3 .FPMul)
  | .FPDiv a b c => some ([a, b, c], op3 .FPDiv)
  | .SubString a b c => some ([a, b, c], op3 .SubString)
  | .MapUpdated a b c => some ([a, b, c], op3 .MapUpdated)
  | .MapMerge a b c => some ([a, b, c], op3 .MapMerge)
  | .FPFMA r a b c => some ([r, a, b, c], op4 .FPFMA)
  | .FPRound r a => some ([r, a], op2 .FPRound)
  | .Sqrt r a => some ([r, a], op2 .Sqrt)
  | .FPCast e s r a => some ([r, a], op2 (.FPCast e s))
  | .BVNarrowingCast a w => some ([a], op1 (.BVNarrowingCast · w))
  | .BVWideningCast a w => some ([a], op1 (.BVWideningCast · w))
  | .IntToBV w s a => some ([a], op1 (.IntToBV w s))
  | .FiniteSet es T => some (es, (.FiniteSet · T))
  | .FiniteBag es T => some (unpair es, fun ks => .FiniteBag (repair ks) T)
  | .FiniteMap es d K V => some (d :: unpair es, opMap K V)
  | _ => none

section
variable {O : Oracle} {P : Program} {n : Int} {env env' : Env}

theorem list_cons {a : Expr} {es : List Expr} {vs : List Value}
    (h : eval_list O P true n env (a :: es) = .Ok vs) : ∃ v ws, vs = v :: ws ∧
      eval O P true n env a = .Ok v ∧ eval_list O P true n env es = .Ok ws := by
  rw [eval_list] at h
  split at h
  · next v hv =>
    split at h
    · next ws hws => cases h; exact ⟨v, ws, rfl, hv, hws⟩
    all_goals cases h
  all_goals cases h

/-- Conjunctions and disjunctions of operands of the same values. -/
theorem andor_eval : ∀ {es ks : List Expr} {vs : List Value},
    eval_list O P true n env es = .Ok vs → eval_list O P true n env' ks = .Ok vs →
      eval_and O P true n env es = eval_and O P true n env' ks ∧
        eval_or O P true n env es = eval_or O P true n env' ks
  | [], ks, vs, h, h' => by
    rw [eval_list] at h; cases h
    cases ks with
    | nil => exact ⟨by rw [eval_and, eval_and], by rw [eval_or, eval_or]⟩
    | cons k ks => obtain ⟨_, _, h, _⟩ := list_cons h'; cases h
  | e :: es, ks, vs, h, h' => by
    obtain ⟨v, ws, rfl, h1, h2⟩ := list_cons h
    cases ks with
    | nil => rw [eval_list] at h'; cases h'
    | cons k ks =>
      obtain ⟨_, _, he, h3, h4⟩ := list_cons h'
      cases he
      obtain ⟨i1, i2⟩ := andor_eval h2 h4
      constructor
      · rw [eval_and, eval_and]; simp only [eval_bool, h1, h3, i1]
      · rw [eval_or, eval_or]; simp only [eval_bool, h1, h3, i2]

theorem lists_one {a : Expr} {ks : List Expr} {vs : List Value}
    (h1 : eval_list O P true n env [a] = .Ok vs) (h2 : eval_list O P true n env' ks = .Ok vs) :
    ∃ v k, ks = [k] ∧ eval O P true n env a = .Ok v ∧ eval O P true n env' k = .Ok v := by
  obtain ⟨v, _, rfl, ha, h1⟩ := list_cons h1
  rw [eval_list] at h1; cases h1
  match ks, h2 with
  | [], h2 => rw [eval_list] at h2; cases h2
  | [k], h2 =>
    obtain ⟨_, _, he, hk, _⟩ := list_cons h2
    cases he
    exact ⟨v, k, rfl, ha, hk⟩
  | k :: l :: ks, h2 =>
    obtain ⟨_, _, he, _, h3⟩ := list_cons h2
    cases he
    obtain ⟨_, _, h, _⟩ := list_cons h3; cases h

theorem lits_eval {b : Expr} (h : nzLit b = true) :
    eval O P true n env b = eval O P true n env' b := by
  cases b <;> simp only [nzLit, Bool.false_eq_true] at h <;> rw [eval, eval]

theorem lists_two {a b : Expr} {ks : List Expr} {vs : List Value}
    (h1 : eval_list O P true n env [a, b] = .Ok vs) (h2 : eval_list O P true n env' ks = .Ok vs) :
    ∃ v w k l, ks = [k, l] ∧ eval O P true n env a = .Ok v ∧ eval O P true n env b = .Ok w ∧
      eval O P true n env' k = .Ok v ∧ eval O P true n env' l = .Ok w := by
  obtain ⟨v, vs', rfl, ha, h1⟩ := list_cons h1
  cases ks with
  | nil => rw [eval_list] at h2; cases h2
  | cons k ks =>
    obtain ⟨_, _, he, hk, h2⟩ := list_cons h2
    cases he
    obtain ⟨w, l, rfl, hb, hl⟩ := lists_one h1 h2
    exact ⟨v, w, k, l, rfl, ha, hb, hk, hl⟩

theorem lists_three {a b c : Expr} {ks : List Expr} {vs : List Value}
    (h1 : eval_list O P true n env [a, b, c] = .Ok vs) (h2 : eval_list O P true n env' ks = .Ok vs) :
    ∃ u v w j k l, ks = [j, k, l] ∧ eval O P true n env a = .Ok u ∧ eval O P true n env b = .Ok v ∧
      eval O P true n env c = .Ok w ∧ eval O P true n env' j = .Ok u ∧ eval O P true n env' k = .Ok v ∧
      eval O P true n env' l = .Ok w := by
  obtain ⟨u, vs', rfl, ha, h1⟩ := list_cons h1
  cases ks with
  | nil => rw [eval_list] at h2; cases h2
  | cons j ks =>
    obtain ⟨_, _, he, hj, h2⟩ := list_cons h2
    cases he
    obtain ⟨v, w, k, l, rfl, hb, hc, hk, hl⟩ := lists_two h1 h2
    exact ⟨u, v, w, j, k, l, rfl, ha, hb, hc, hj, hk, hl⟩

/-- Entries of the same keys and values. -/
theorem entries_eval : ∀ {es : List ExprPair} {ks : List Expr} {vs : List Value},
    eval_list O P true n env (unpair es) = .Ok vs → eval_list O P true n env' ks = .Ok vs →
      (∀ acc, eval_bag_entries O P true n env acc es =
        eval_bag_entries O P true n env' acc (repair ks)) ∧
      ∀ acc, eval_map_entries O P true n env acc es =
        eval_map_entries O P true n env' acc (repair ks)
  | [], ks, vs, h, h' => by
    rw [unpair, eval_list] at h; cases h
    cases ks with
    | nil => exact ⟨fun _ => by rw [repair, eval_bag_entries, eval_bag_entries]; simp,
        fun _ => by rw [repair, eval_map_entries, eval_map_entries]; simp⟩
    | cons k ks => obtain ⟨_, _, h, _⟩ := list_cons h'; cases h
  | .ExprPair a b :: es, ks, vs, h, h' => by
    rw [unpair] at h
    obtain ⟨v, ws, rfl, ha, h⟩ := list_cons h
    obtain ⟨w, us, rfl, hb, h⟩ := list_cons h
    cases ks with
    | nil => rw [eval_list] at h'; cases h'
    | cons k ks =>
      obtain ⟨_, _, he, hk, h'⟩ := list_cons h'
      cases he
      cases ks with
      | nil => rw [eval_list] at h'; cases h'
      | cons l ks =>
        obtain ⟨_, _, he, hl, h'⟩ := list_cons h'
        cases he
        obtain ⟨i1, i2⟩ := entries_eval h h'
        constructor <;> intro acc
        · rw [repair, eval_bag_entries, eval_bag_entries]
          simp only [eval_int, ha, hb, hk, hl, i1]
        · rw [repair, eval_map_entries, eval_map_entries]
          simp only [ha, hb, hk, hl, i2]

set_option maxHeartbeats 1000000 in
/-- An operation has the same value on operands of the same values. -/
theorem parts_eval {e : Expr} {es ks : List Expr} {mk : List Expr → Expr} {vs : List Value}
    (h : parts e = some (es, mk)) (h1 : eval_list O P true n env es = .Ok vs)
    (h2 : eval_list O P true n env' ks = .Ok vs) (ht : env_types env = env_types env') :
    eval O P true n env e = eval O P true n env' (mk ks) := by
  cases e <;> simp only [parts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
  case And | Or =>
    obtain ⟨rfl, rfl⟩ := h
    rw [eval, eval]
    first
    | exact (andor_eval h1 h2).1
    | exact (andor_eval h1 h2).2
  case Tuple =>
    obtain ⟨rfl, rfl⟩ := h
    rw [eval, eval]
    simp only [h1, h2]
  case ADT =>
    obtain ⟨rfl, rfl⟩ := h
    rw [eval, eval]
    simp only [h1, h2]
    unfold construct
    simp only [ht]
  case Implies a b | Equals a b | Plus a b | Minus a b | Times a b | LessThan a b | LessEquals a b
      | GreaterThan a b | GreaterEquals a b | StringConcat a b =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, w, k, l, rfl, ha, hb, hk, hl⟩ := lists_two h1 h2
    simp only [op2]
    rw [eval, eval]
    simp only [eval_bool, eval_string, ha, hb, hk, hl]
  case Not a | UMinus a | StringLength a | TupleSelect a i | IsConstructor a c | ADTSelector a f =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, k, rfl, ha, hk⟩ := lists_one h1 h2
    simp only [op1]
    rw [eval, eval]
    simp only [eval_bool, eval_string, ha, hk]
  case Division a b | Remainder a b | Modulo a b =>
    split at h
    · next hb =>
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, k, rfl, ha, hk⟩ := lists_one h1 h2
      simp only [op1]
      rw [eval, eval, lits_eval hb (env' := env')]
      simp only [ha, hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨v, w, k, l, rfl, ha, hb, hk, hl⟩ := lists_two h1 h2
      simp only [op2]
      rw [eval, eval]
      simp only [ha, hb, hk, hl]
  case IfExpr c a b | FPAdd c a b | FPSub c a b | FPMul c a b | FPDiv c a b | SubString c a b | MapUpdated c a b | MapMerge c a b =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨u, v, w, j, k, l, rfl, ha, hb, hc, hj, hk, hl⟩ := lists_three h1 h2
    simp only [op3]
    rw [eval, eval]
    simp only [eval_bool, eval_rm, eval_set, eval_string, eval_int, ha, hb, hc, hj, hk, hl]
  case FPFMA r a b c =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, vs', rfl, hr, h1⟩ := list_cons h1
    cases ks with
    | nil => rw [eval_list] at h2; cases h2
    | cons i ks =>
      obtain ⟨_, _, he, hi, h2⟩ := list_cons h2
      cases he
      obtain ⟨u, v, w, j, k, l, rfl, ha, hb, hc, hj, hk, hl⟩ := lists_three h1 h2
      simp only [op4]
      rw [eval, eval]
      simp only [eval_rm, hr, hi, ha, hb, hc, hj, hk, hl]
  case BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b | BVLShiftRight a b | FPMax a b | FPMin a b | FPEquals a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b | FPGreaterEquals a b | SetAdd a b | ElementOfSet a b | SubsetOf a b | SetIntersection a b | SetUnion a b | SetDifference a b | BagAdd a b | MultiplicityInBag a b | BagIntersection a b | BagUnion a b | BagDifference a b | MapApply a b | FPRound a b | Sqrt a b | FPCast _ _ a b =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, w, k, l, rfl, ha, hb, hk, hl⟩ := lists_two h1 h2
    simp only [op2]
    rw [eval, eval]
    simp only [eval_rm, eval_set, eval_bag, ha, hb, hk, hl]
  case BVNot a | BVUnsignedToSigned a | BVSignedToUnsigned a | BVToInt a | FPUMinus a | FPAbs a | FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a | FPIsSubnormal a | BVNarrowingCast a _ | BVWideningCast a _ | IntToBV _ _ a =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, k, rfl, ha, hk⟩ := lists_one h1 h2
    simp only [op1]
    rw [eval, eval]
    simp only [eval_int, ha, hk]
  case FiniteSet =>
    obtain ⟨rfl, rfl⟩ := h
    rw [eval, eval]
    simp only [h1, h2, ht]
  case FiniteBag =>
    obtain ⟨rfl, rfl⟩ := h
    rw [eval, eval]
    simp only [(entries_eval h1 h2).1, ht]
  case FiniteMap =>
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v, vs', rfl, hd, h1⟩ := list_cons h1
    cases ks with
    | nil => rw [eval_list] at h2; cases h2
    | cons k ks =>
      obtain ⟨_, _, he, hk, h2⟩ := list_cons h2
      cases he
      rw [opMap, eval, eval]
      simp only [(entries_eval h1 h2).2, hd, hk, ht]

end

/-! ## The types of the values -/

/-- The variables of `Γ` have values of their types. -/
def EnvT (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → ∃ v, lookup_var vs x = .Ok v ∧ TCV O P (erase T) v

/-- `f` of each member, where it has a value for all. -/
def tyAll (f : Expr → Option Ty) : List Expr → Option (List Ty)
  | [] => some []
  | e :: es => match f e, tyAll f es with
    | some T, some Ts => some (T :: Ts)
    | _, _ => none

/-- The type of `e`, whose variables are of the types `Γ` and whose type parameters stand for the types
`σ`, where `valued` finds that it has a
value and the semantics admits the closures that it makes (`lamsPure`). -/
def typeV (R : InputRead) (σ Γ : List (Id × Ty)) (e : Expr) : Option Ty :=
  let GT := R.stepGt e
  if (fvE e).all (fun x => (ibVarTy Γ x).isSome) && valued R.funs R.ctors R.sorts GT 200 σ {} Γ e &&
      lamsPure R.ctors R.sorts GT σ Γ e then
    tcE R.ctors R.sorts GT σ Γ e
  else none

/-- An expression that calls the functions of the input without type parameters, those that its query calls, and those
that the predicates of the types of its variables and functions call. -/
def plainCalls (R : InputRead) : Expr :=
  .And ((R.funs.filterMap fun
    | .FunDef f [] _ _ _ _ => some (.FunctionInvocation f [] [])
    | _ => none) ++ R.query ++ (R.funTys.map (·.2) ++ R.vars.map (·.2) ++ R.unintTys.map (·.2.2) ++
      R.funs.flatMap fun | .FunDef _ [] _ Ts U _ => U :: Ts | _ => []).flatMap tyPreds)

/-- The instances of the functions that the input calls (`plainCalls`), and of those that these call. -/
def recInsts (R : InputRead) : List (Callee × List Ty × List Ty × Ty) := R.stepGt (plainCalls R)

/-- The functions of `recInsts` whose recursion ends (`recCallees`). The checker reads them once
(`Inox/ReadOnce.lean`), for all predicates that call no other instances. -/
def recValues (R : InputRead) : List (Callee × List Ty × List Ty) :=
  recCallees R.funs R.ctors R.sorts (recInsts R) 100 []

/-- Whether the calls of `p` are of instances of `GT`. -/
def callsPlain (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) (p : Expr) : Bool :=
  (tcCallsE R.ctors R.sorts [] p).all fun c => GT.any fun q => q.1 == .DefinedFun c.1 && ebeqs q.2.1 c.2

/-- The expression `p` has a Boolean value (`boolRec`), given the instances `GT` of functions, of which those of `W` have
values at all arguments. -/
def boolRecOn (R : InputRead) (GT : List (Callee × List Ty × List Ty × Ty)) (W : List (Callee × List Ty × List Ty))
    (σ Γ : List (Id × Ty)) (p : Expr) : Bool :=
  (fvE p).all (fun x => (ibVarTy Γ x).isSome) && isTy .BooleanType (tcE R.ctors R.sorts GT σ Γ p) &&
    lamsPure R.ctors R.sorts GT σ Γ p &&
    valuedIn (if σ.isEmpty then W else W.filter (·.2.1.isEmpty)) R.funs R.ctors R.sorts GT noRich 200 false σ {} Γ p

/-- The expression `p` has a Boolean value, where the variables have values of the types `Γ` and the type parameters
stand for the types `σ`, whether functions are total or not: the functions of the program that it calls have bodies that
have one, or are ones whose recursion ends (`recCallees`). -/
def boolRec (R : InputRead) (σ Γ : List (Id × Ty)) (p : Expr) : Bool :=
  if callsPlain R (recInsts R) p then boolRecOn R (recInsts R) (recValues R) σ Γ p
  else boolRecOn R (R.stepGt p) (recCallees R.funs R.ctors R.sorts (R.stepGt p) 100 []) σ Γ p

/-- `f` of the members of the two lists, which are as many. -/
def closedAll (f : Ty → Expr → Bool) : List Ty → List Expr → Bool
  | [], [] => true
  | T :: Ts, e :: es => f T e && closedAll f Ts es
  | _, _ => false

/-- The sort of the constructor `c` has no invariant. -/
def ctorNoInv (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false
  | _ => false

/-- The expression `e`, of literals, tuples and constructors, has a value of the type `T`, with the refinements of the
latter: it satisfies their predicates, which have values. -/
def closedOf (R : InputRead) (bo : Expr → Bool) : Nat → Ty → Expr → Bool
  | 0, _, _ => false
  | n + 1, T, e => match T with
    | .RefinementType x U p => closedOf R bo n U e && Inox.ClosedEval.evalsTo R.funs R.ctors true (.Let x e p) &&
        bo (.Let x e p)
    | .TupleType Ts => match e with
      | .Tuple es => closedAll (closedOf R bo n) Ts es
      | _ => false
    | .ADTType s As => match e with
      | .ADT c Bs es => tysBeq As Bs && match ctorArgTys R.ctors R.sorts c As with
        | some (s', Ts) => decide (s' = s) && closedAll (closedOf R bo n) Ts es &&
          (ctorNoInv R.ctors R.sorts c || ctorInvB R.funs R.ctors R.sorts c es)
        | none => false
      | _ => false
    | .IntegerType | .BooleanType | .UnitType | .CharType | .StringType | .BVType _ _ =>
      (litV e).any (Inox.Semantics.prim_has_type · T)
    | _ => false

/-- The expression `a` has a value of the type `T`: one that `g` gives this type, or one of `closedOf`. -/
def argOfTy (R : InputRead) (bo : Expr → Bool) (g : Expr → Option Ty) (a : Expr) (T : Ty) : Bool :=
  (g a).any (tyBeq T) || sameClosed [] T T && closedOf R bo 32 T a

/-- The arguments `as` are of the types of the parameters `ps`, where `gU` gives the types of their values and `gH`
tells those that Inox gives them: the types are the same, and hold no function values or are ones that Inox
gives. -/
def argTysOk {α : Type} (R : InputRead) (gU : α → Option Ty) (gH : α → Ty → Bool) : List Param → List α → Bool
  | [], [] => true
  | .Param _ T :: ps, a :: as =>
    (totalTy R.ctors R.sorts T && ebeq (erase T) T && (gU a).any (ebeq T) || gH a T) &&
      argTysOk R gU gH ps as
  | _, _ => false

/-- The type of the values of the applications of a function value of the type `T` at the arguments `as`
(`argTysOk`), where the functions of the input are total. -/
def appResTy {α : Type} (R : InputRead) (T : Ty) (gU : α → Option Ty) (gH : α → Ty → Bool) (as : List α) : Option Ty :=
  match fnParts T with
  | some (ps, U, _) => if R.total && argTysOk R gU gH ps as then some U else none
  | none => none

/-- The type `U` without its refinements, where the values that Inox gives the type `U` are type-checked. -/
def resTy (R : InputRead) (U : Ty) : Option Ty :=
  if hasTyFieldsB R.program && HasTyOk R.sorts U && eqCovB R.program (erase U) then some (erase U) else none

/-- The type `U`, where it mentions no variables. -/
def closedRes (U : Ty) : Option Ty := if sameClosed [] U U then some U else none

/-- The type of the uninterpreted function `f` of the input, if it has no type parameters. -/
def unintFn (R : InputRead) (f : Id) : Option Ty :=
  (R.unintTys.find? fun p => decide (p.1 = f) && p.2.1.isEmpty).map (·.2.2)

/-- The type of the values of the calls of the uninterpreted function `f` of the input at the arguments `as`
(`argTysOk`), where the functions of the input are total. -/
def unintAt {α : Type} (R : InputRead) (f : Id) (gU : α → Option Ty) (gH : α → Ty → Bool) (as : List α) : Option Ty :=
  (unintFn R f).bind (appResTy R · gU gH as)

/-- The type of the values of the calls of the uninterpreted function `f` of the input at arguments
of the types `As`, where the functions of the input are total. -/
def unintTy (R : InputRead) (f : Id) (As : List Ty) : Option Ty :=
  (unintAt R f some (fun _ _ => false) As).bind (resTy R)

/-- What `g` gives the members `es`, of the types `As`, that may hold function values. -/
def heldTys (R : InputRead) (g : Expr → Option Ty) : List Ty → List Expr → List (Option Ty)
  | A :: As, e :: es => (if totalTy R.ctors R.sorts A then none else g e) :: heldTys R g As es
  | _, _ => []

/-- Names of variables. -/
def tvars (n : Nat) : List Id := (List.range n).map fun i => toString i

/-- The lambda of the parameters `ps`, of the types `Ts`, and of the body `b`, of the type `U`, is one whose closures
Inox types where their applications have values of `U`: evaluation tells the values of the parameters and of the
results apart, and the oracle admits the closures (`lamAdm`). -/
def lamBodySide (R : InputRead) (σ Γ : List (Id × Ty)) (H : List (Id × Option Ty)) (ps : List Param) (b : Expr)
    (Ts : List Ty) (U : Ty) : Bool :=
  (param_ids ps).length == Ts.length && tcvTys R.sorts (tcvSorts R.ctors R.sorts) Ts &&
    congTys R.ctors R.sorts Ts && congTy R.ctors R.sorts U && lamAdm R.admits R.ctors R.sorts (R.stepGt (.Lambda ps b)) σ Γ H ps b U

/-- The types of the variables of the body of the lambda of the parameters `ps`, of the types `Ts`, and the body `b`. -/
def lamInnerCtx (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) (Ts : List Ty) : List (Id × Ty) :=
  (param_ids ps).zip Ts ++ Γ.filter fun p => occurs_free p.1 (.Lambda ps b)

/-- The types that Inox gives the variables of the body of this lambda, those that it captures. -/
def lamBodyHeld (H : List (Id × Option Ty)) (ps : List Param) (b : Expr) : List (Id × Option Ty) :=
  (param_ids ps).map (fun x => (x, none)) ++ H.filter fun p => occurs_free p.1 (.Lambda ps b)

mutual
/-- The type of the value of `e`, where the variables have values of the types `Γ`, which Inox types at those
of `H`, and the type
parameters stand for the types `σ`: it has one, in
the program of the input `R`, whose uninterpreted functions have values where the functions are
total. -/
def typeU (R : InputRead) (bo : Expr → Bool) : Nat → List (Id × Ty) → List (Id × Ty) → List (Id × Option Ty) → Expr → Option Ty
  | 0, _, _, _, _ => none
  | n + 1, σ, Γ, H, e =>
    match typeV R σ Γ e with
    | some T => some T
    | none => match e with
      | .Let x v b => match typeU R bo n σ Γ H v with
        | some T => typeU R bo n σ ((x, T) :: Γ) ((x, if totalTy R.ctors R.sorts T then none else typeH R bo n σ Γ H v) :: H) b
        | none => none
      | .UninterpretedCall f [] args => (unintAt R f (typeU R bo n σ Γ H) (argOfTy R bo (typeH R bo n σ Γ H)) args).bind (resTy R)
      | .FunctionInvocation f tps args => match lookup_fun R.funs f, tyAll (typeU R bo n σ Γ H) args with
        | .Ok (.FunDef _ tparams xs _ _ b), some As =>
          let θ := erase_all (tps.map (esubst fun y => σ.lookup y))
          if xs.length = As.length ∧ tparams.length = θ.length ∧ declared_types R.sorts θ = true then
            typeU R bo n (tparams.zip θ) (xs.zip As) (xs.zip (heldTys R (typeH R bo n σ Γ H) As args)) b
          else none
        | _, _ => none
      | .Application g args => match typeH R bo n σ Γ H g with
        | some T => (appResTy R T (typeU R bo n σ Γ H) (argOfTy R bo (typeH R bo n σ Γ H)) args).bind (resTy R)
        | none => none
      | _ => match parts e with
        | some (es, mk) => match tyAll (typeU R bo n σ Γ H) es with
          | some As =>
            let xs := tvars As.length
            if xs.length = As.length ∧ xs.Nodup then
              typeV R σ (xs.zip As) (mk (xs.map .Variable))
            else none
          | none => none
        | none => none

/-- A type, with its refinements, that Inox gives the value of `e`: that of a variable of `H`, of a call of
an uninterpreted function, of an application of a function value that has one, of a lambda whose body has a
value of its type at any values of its parameters, or of an expression that gives one of these. -/
def typeH (R : InputRead) (bo : Expr → Bool) : Nat → List (Id × Ty) → List (Id × Ty) → List (Id × Option Ty) → Expr → Option Ty
  | 0, _, _, _, _ => none
  | n + 1, σ, Γ, H, e => match e with
    | .Variable x => (H.lookup x).join
    | .Let x v b => match typeU R bo n σ Γ H v with
      | some T => typeH R bo n σ ((x, T) :: Γ) ((x, if totalTy R.ctors R.sorts T then none else typeH R bo n σ Γ H v) :: H) b
      | none => none
    | .IfExpr c t f => match typeU R bo n σ Γ H c, typeH R bo n σ Γ H t, typeH R bo n σ Γ H f with
      | some .BooleanType, some T, some U => if tyBeq T U then some T else none
      | _, _, _ => none
    | .UninterpretedCall f [] args => (unintAt R f (typeU R bo n σ Γ H) (argOfTy R bo (typeH R bo n σ Γ H)) args).bind closedRes
    | .FunctionInvocation f tps args => match lookup_fun R.funs f, tyAll (typeU R bo n σ Γ H) args with
      | .Ok (.FunDef _ tparams xs _ _ b), some As =>
        let θ := erase_all (tps.map (esubst fun y => σ.lookup y))
        if xs.length = As.length ∧ tparams.length = θ.length ∧ declared_types R.sorts θ = true then
          typeH R bo n (tparams.zip θ) (xs.zip As) (xs.zip (heldTys R (typeH R bo n σ Γ H) As args)) b
        else none
      | _, _ => none
    | .Application g args => match typeH R bo n σ Γ H g with
      | some T => (appResTy R T (typeU R bo n σ Γ H) (argOfTy R bo (typeH R bo n σ Γ H)) args).bind closedRes
      | none => none
    | .Lambda ps b => match typeV R σ Γ e with
      | some (.FunctionType Ts U) =>
        if lamBodySide R σ Γ H ps b Ts U &&
            (totalTy R.ctors R.sorts U && (typeU R bo n σ (lamInnerCtx Γ ps b Ts) (lamBodyHeld H ps b) b).any (tyBeq · U) ||
              (typeH R bo n σ (lamInnerCtx Γ ps b Ts) (lamBodyHeld H ps b) b).any (tyBeq · U)) then
          some (.FunctionType Ts U)
        else none
      | _ => none
    | _ => none
end

section
variable {O : Oracle}

theorem envT_nil {P : Program} {vs : List Binding} : EnvT O P [] vs := fun _ _ h => by
  simp [ibVarTy] at h

theorem envT_cons {P : Program} {Γ : List (Id × Ty)} {vs : List Binding} (h : EnvT O P Γ vs) (y : Id)
    {T : Ty} {a : Value} (ha : TCV O P (erase T) a) : EnvT O P ((y, T) :: Γ) (.Binding y a :: vs) := by
  intro x U hx
  by_cases hxy : x = y
  · subst hxy
    simp only [ibVarTy, ite_true, Option.some.injEq] at hx
    subst hx
    exact ⟨a, by simp [lookup_var], ha⟩
  · simp only [ibVarTy, hxy, ite_false] at hx
    simpa [lookup_var, hxy] using h x U hx

theorem envT_bind {P : Program} : ∀ {ids : List Id} {Ts : List Ty} {xs : List Value}
    {bs : List Binding}, TCVL O P (erase_all Ts) xs → bind_all ids xs = .Ok bs →
      EnvT O P (ids.zip Ts) bs
  | [], _, _, _, _, _ => by rw [List.zip_nil_left]; exact envT_nil
  | y :: ids, [], _, _, _, _ => by rw [List.zip_nil_right]; exact envT_nil
  | y :: ids, T :: Ts, xs, bs, hx, hb => by
    rw [erase_all_cons] at hx
    cases hx with
    | cons ha t =>
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' => cases hb; exact envT_cons (envT_bind t hb') y ha
      all_goals cases hb

theorem tcvl_erased {P : Program} : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    (∀ T ∈ Ts, erase T = T) → TCVL O P (erase_all Ts) xs
  | [], _, h, _ => by cases h; exact .nil
  | T :: Ts, _, h, hT => by
    cases h with
    | cons h hs =>
      rw [erase_all_cons]
      exact .cons (by rw [hT T (.head _)]; exact h) (tcvl_erased hs fun U hU => hT U (.tail _ hU))

/-- An expression of `typeV` has a value, of its type. -/
theorem typeV_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    {tys : List TypeBinding} (hag : TyAgree σ tys) (hTys : TysOk R.program σ tys) {vs : List Binding}
    (h : typeV R σ Γ e = some T) (hE : EnvT O R.program Γ vs) :
    ∃ v, (∃ m, eval O R.program true m (.Env tys vs) e = .Ok v) ∧ TCV O R.program T v ∧
      erase T = T := by
  unfold typeV at h
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨v, hv, hT⟩ := valued_sound (A := .admitted O R.program) (evalOk_of_sound hO) (stepGt_sub hO hTW e) 200 hag (.inr hTys) {} Γ e vs hc.1.2
    (KeepsAdmitted.lamsOk_sub hO (stepGt_sub hO hTW e) hc.2)
    (fun x U a hx ha => by
      obtain ⟨b, hb, ht⟩ := hE x U hx
      rw [ha] at hb; cases hb; exact ht)
    (fun x hx => by
      have hs := hc.1.1 x (fvE_sound _ hx)
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨b, hb, -⟩ := hE x U hU
      exact ⟨fun _ => ⟨b, hb⟩, fun _ => hs⟩)
    knownV_nil
  exact ⟨v, hv, hT T h, tcE_erased' h⟩

theorem boolRecOn_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    {σ Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding} (hσ : σ = [] → tys = []) (hag : TyAgree σ tys)
    (hTys : TysOk R.program σ tys) {vs : List Binding} 
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTSub R.program GT)
    (h : boolRecOn R GT (recCallees R.funs R.ctors R.sorts GT 100 []) σ Γ p = true) (hE : EnvT O R.program Γ vs) :
    ∃ b m, eval O R.program true m (.Env tys vs) p = .Ok (.BoolV b) := by
  simp only [boolRecOn, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hfv, hT⟩, hL⟩, hv⟩ := h
  have hW := recCallees_ok (evalOk_of_sound hO) hGT 100 (W := []) fun _ h => by cases h
  obtain ⟨v, ⟨m, hm⟩, ht⟩ := valuedIn_sound (evalOk_of_sound hO)
    (W := if σ.isEmpty then recCallees (pFs R.program) (pCs R.program) (pSs R.program) GT 100 []
      else (recCallees (pFs R.program) (pCs R.program) (pSs R.program) GT 100 []).filter (·.2.1.isEmpty))
    (by
      split
      · exact hW
      · exact fun q hq => hW q (List.mem_filter.mp hq).1)
    hGT rich_none 200 false (tys := tys)
    ⟨by
      split
      · next h => exact .inr (hσ (List.isEmpty_iff.mp h))
      · exact .inl ⟨fun w hw => List.isEmpty_iff.mp (List.mem_filter.mp hw).2, fun h => by cases h⟩, hσ⟩
    hag {} Γ p vs hv
    ((KeepsAdmitted.lamsOk_sub hO hGT hL).root (Γ0 := []) (vs0 := vs) (.inr hTys)) rooted_self
    (fun x U a hx ha => by
      obtain ⟨b, hb, ht⟩ := hE x U hx
      rw [ha] at hb; cases hb; exact ht)
    (fun x hx => by
      have hs := hfv x (fvE_sound _ hx)
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨b, hb, -⟩ := hE x U hU
      exact ⟨fun _ => ⟨b, hb⟩, fun _ => hs⟩)
    knownV_nil (fun h => by cases h)
  have hT' : tcE R.ctors R.sorts GT σ Γ p = some .BooleanType := by
    cases ho : tcE R.ctors R.sorts GT σ Γ p with
    | none => rw [ho] at hT; cases hT
    | some T => rw [ho] at hT; exact congrArg some (ebeq_sound hT)
  have hv := ht _ hT'
  cases hv; rename_i hb
  cases v <;> simp [baseV] at hb
  exact ⟨_, m, hm⟩

theorem boolRec_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {σ Γ : List (Id × Ty)} {p : Expr} {tys : List TypeBinding} (hσ : σ = [] → tys = []) (hag : TyAgree σ tys)
    (hTys : TysOk R.program σ tys) {vs : List Binding} (h : boolRec R σ Γ p = true) (hE : EnvT O R.program Γ vs) :
    ∃ b m, eval O R.program true m (.Env tys vs) p = .Ok (.BoolV b) := by
  unfold boolRec at h
  split at h
  · exact boolRecOn_ok hO hσ hag hTys (stepGt_sub hO hTW _) h hE
  · exact boolRecOn_ok hO hσ hag hTys (stepGt_sub hO hTW _) h hE

/-- The value of a constructor at values of the types of `ctorArgTys` is of its sort, where the invariant of the latter
holds of it. -/
theorem ctorArgTys_ok (hO : O.Sound) (hRsp : O.Respects) {P : Program} (hTW : O.TypingWF P) {c s : Id} {As Ts : List Ty} {es : List Expr}
    (h : ctorArgTys (pCs P) (pSs P) c As = some (s, Ts))
    (hi : ctorNoInv (pCs P) (pSs P) c = true ∨ ctorInvB (pFs P) (pCs P) (pSs P) c es = true)
    {vs : List Value} (hv : ∀ env, ∃ m, eval_list O P true m env es = .Ok vs)
    (ht : List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) vs Ts) :
    ∃ v, (∀ env, ∃ m, eval O P true m env (.ADT c As es) = .Ok v) ∧
      O.has_type P (.Env [] []) v (.ADTType s As) = true := by
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  simp only [pFs, pCs, pSs, ctorArgTys] at h hi
  split at h
  swap
  · cases h
  next k s' fs hk =>
  split at h
  swap
  · cases h
  next s0 tps inv e hs =>
  split at h
  swap
  · cases h
  next hb =>
  cases h
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨.ADTV c (erase_all As) vs, fun env => ?_, (Inox.Lowered.has_type_adt hO hTW.toAnswered).mpr
    ⟨c, erase_all As, vs, k, fs, s0, tps, inv, e, rfl, hk, hs, by rw [Inox.Local.resolve_all_ground hO _ h1],
      paramsTyped_dsubst hTW.toAnswered (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tps As fun U hU =>
        pair_closedIn (List.all_eq_true.mp h2 U hU)) fs [] h3 ht, ?_⟩⟩
  · obtain ⟨m, hm⟩ := hv env
    refine ⟨max m 1, ?_⟩
    rw [eval, up_list (evalOk_of_sound hO) (le_max_left m 1) es hm]
    rcases hi with hi | hi
    · simp only [ctorNoInv, hk, hs] at hi
      split at hi
      · next hn => cases hn; simp only [construct, hk, hs, Inox.Local.resolve_all_ground hO _ h1]
      · cases hi
    · have := construct_inv rfl hi hm As (show (0 : Int) < max m 1 by omega) env
      rw [Inox.Local.resolve_all_ground hO _ h1] at this
      exact this
  · rintro f rfl
    rcases hi with hi | hi
    · simp [ctorNoInv, hk, hs] at hi
    · unfold ctorInvB at hi
      simp only [hk, hs] at hi
      split at hi
      swap
      · cases hi
      next _ ftps y _ _ b hg =>
      have hb := beq_iff_eq.mp hi
      obtain ⟨m, hm⟩ := hv (.Env [] [])
      have he := invBool_ok (P := .Program fns cs ss is eqs ft)
        (env' := .Env (bind_types ftps As (env_types (.Env [] []))) [.Binding y (.ADTV c (erase_all As) vs)])
        (ts := erase_all As) (by simp [env_vars, lookup_var]) hk hm m b hb
      have hc : eval O (.Program fns cs ss is eqs ft) true (max m 0 + 1)
          (.Env [] [.Binding "x" (.ADTV c (erase_all As) vs)]) (Inox.Encoded.invCall f As "x") = .Ok (.BoolV true) := by
        have hn : ¬ max m 0 + 1 ≤ 0 := by omega
        simp only [Inox.Encoded.invCall, eval, eval_list, env_vars, env_types, lookup_var, dite_true, call, hn, dite_false, hg, bind_all,
          Int.add_sub_cancel]
        exact eval_up (evalOk_of_sound hO) (le_max_left m 0) he
      have hh := holds_of_feval hO hTW.toAnswered (Inox.Complete.feval_of_eval hO hRsp hTW.toAnswered hc)
      exact hTW.toAnswered.detC _ _ ((hTW.toAnswered.true_detC (.holds _ (.Env [] [.Binding "x" _]) (Inox.Encoded.invCall f As "x"))
        (by simp [Question.IsExt]) hh).of_rhs fun qa => Inox.Encoded.rhs_inv _ f As [] _ "x" qa)

/-- The expressions of `bo` have Boolean values, where no variable has one. -/
def ClosedBools (O : Oracle) (P : Program) (bo : Expr → Bool) : Prop :=
  ∀ p, bo p = true → ∃ b m, eval O P true m (.Env [] []) p = .Ok (.BoolV b)

theorem boolRec_closed (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) : ClosedBools O R.program (boolRec R [] []) := fun _ h =>
  boolRec_ok hO hTW (fun _ => rfl) tyAgree_nil tysOk_nil h fun _ _ h => by simp [ibVarTy] at h

/-- An expression of `closedOf` has one value in all environments, of the type. -/
theorem closedOf_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {bo : Expr → Bool}
    (hbo : ClosedBools O R.program bo) : ∀ (n : Nat) {T : Ty} {e : Expr}, closedOf R bo n T e = true →
      ∃ v, (∀ env, ∃ m, eval O R.program true m env e = .Ok v) ∧ O.has_type R.program (.Env [] []) v T = true
  | 0, _, _, h => by simp [closedOf] at h
  | n + 1, T, e, h => by
    have all : ∀ {Ts : List Ty} {es : List Expr}, closedAll (closedOf R bo n) Ts es = true →
        ∃ vs, (∀ env, ∃ m, eval_list O R.program true m env es = .Ok vs) ∧
          List.Forall₂ (fun v U => O.has_type R.program (.Env [] []) v U = true) vs Ts := by
      intro Ts es
      induction Ts generalizing es with
      | nil =>
        cases es with
        | nil => exact fun _ => ⟨[], fun _ => ⟨0, by rw [eval_list]⟩, .nil⟩
        | cons => intro h; simp [closedAll] at h
      | cons T Ts ih =>
        cases es with
        | nil => intro h; simp [closedAll] at h
        | cons e es =>
          intro h
          simp only [closedAll, Bool.and_eq_true] at h
          obtain ⟨v, hv, ht⟩ := closedOf_ok hO hRsp hTW hbo n h.1
          obtain ⟨vs, hvs, hts⟩ := ih h.2
          refine ⟨v :: vs, fun env => ?_, .cons ht hts⟩
          obtain ⟨m, hm⟩ := hv env
          obtain ⟨k, hk⟩ := hvs env
          refine ⟨max m k, ?_⟩
          rw [eval_list, eval_up (evalOk_of_sound hO) (le_max_left m k) hm]
          simp only [up_list (evalOk_of_sound hO) (le_max_right m k) es hk]
    have prim : ∀ {U : Ty}, (U = .IntegerType ∨ U = .BooleanType ∨ U = .UnitType ∨ U = .CharType ∨ U = .RealType ∨
        U = .StringType ∨ (∃ s w, U = .BVType s w) ∨ (∃ e s, U = .FPType e s) ∨ U = .RoundingModeType) →
        (litV e).any (Inox.Semantics.prim_has_type · U) = true →
        ∃ v, (∀ env, ∃ m, eval O R.program true m env e = .Ok v) ∧ O.has_type R.program (.Env [] []) v U = true := by
      intro U hU h
      obtain ⟨v, hv, ht⟩ := (Option.any_eq_true _ _).mp h
      refine ⟨v, fun env => ⟨0, ?_⟩, (has_type_prim hO hTW.toAnswered hU).mpr ht⟩
      cases e <;> simp only [litV, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;> rw [eval]
    unfold closedOf at h
    split at h
    · next x U p =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h3⟩, h2⟩ := h
      obtain ⟨v, hv, ht⟩ := closedOf_ok hO hRsp hTW hbo n h1
      refine ⟨v, hv, (has_type_ref hO hTW.toAnswered).mpr ⟨ht, ?_⟩⟩
      obtain ⟨b, m, hm⟩ := hbo _ h2
      have hf := Inox.Complete.feval_of_eval hO hRsp hTW.toAnswered hm
      have hb : b = true := by
        cases b
        · exact absurd (Inox.FMono.ftruth_of_bool hf) (Inox.ClosedEval.evalsTo_never (b := false) hO h3 m _)
        · rfl
      subst hb
      rw [eval] at hm
      split at hm
      · next u hu =>
        obtain ⟨k, hk⟩ := hv (.Env [] [])
        have h1 := eval_up (evalOk_of_sound hO) (le_max_left m k) hu
        rw [eval_up (evalOk_of_sound hO) (le_max_right m k) hk] at h1
        cases h1
        exact holds_of_feval hO hTW.toAnswered (Inox.Complete.feval_of_eval hO hRsp hTW.toAnswered hm)
      all_goals cases hm
    · next Ts =>
      split at h
      · next es =>
        obtain ⟨vs, hvs, ht⟩ := all h
        refine ⟨.TupleV vs, fun env => ?_, (has_type_tuple hO hTW.toAnswered).mpr ⟨vs, rfl, ht⟩⟩
        obtain ⟨m, hm⟩ := hvs env
        exact ⟨m, by rw [eval, hm]⟩
      · cases h
    · next s As =>
      split at h
      · next c Bs es =>
        rw [Bool.and_eq_true] at h
        obtain ⟨hB, h⟩ := h
        obtain rfl := tysBeq_eq _ _ hB
        split at h
        · next s' Ts hc =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, h⟩, hi⟩ := h
          obtain ⟨vs, hvs, ht⟩ := all h
          exact ctorArgTys_ok (P := R.program) hO hRsp hTW hc hi hvs ht
        · cases h
      · cases h
    all_goals first
      | exact prim (by simp) h
      | cases h

/-- An expression of `argOfTy` has a value that Inox gives the type. -/
theorem argOfTy_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {bo : Expr → Bool}
    (hbo : ClosedBools O R.program bo) {g : Expr → Option Ty} {env : Env}
    (hg : ∀ a T, g a = some T → ∃ v, (∃ m, eval O R.program true m env a = .Ok v) ∧
      ∀ E, O.has_type R.program (.Env [] E) v T = true) {a : Expr} {T : Ty} (h : argOfTy R bo g a T = true) :
    ∃ v, (∃ m, eval O R.program true m env a = .Ok v) ∧ ∀ E, O.has_type R.program (.Env [] E) v T = true := by
  simp only [argOfTy, Bool.or_eq_true, Option.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨U, hU, he⟩ | ⟨hc, h⟩
  · obtain rfl := tyBeq_eq _ _ he
    exact hg a _ hU
  · obtain ⟨v, hv, ht⟩ := closedOf_ok hO hRsp hTW hbo 32 h
    exact ⟨v, hv env, fun E => by rw [has_type_sameClosed hTW.toAnswered hc E []]; exact ht⟩

theorem paramsTyped_of_tcv (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) :
    ∀ {ps : List Param} {vs : List Value} {env : Env}, (∃ bs, env = .Env [] bs) →
      TCVL O P (param_types ps) vs → (∀ T ∈ param_types ps, erase T = T) →
      (param_types ps).all (fun T => totalTy (pCs P) (pSs P) T) = true → ParamsTyped O P env vs ps
  | [], _, _, _, h, _, _ => by rw [param_types] at h; cases h; trivial
  | .Param x T :: ps, _, env, he, h, hr, ha => by
    simp only [param_types] at h hr ha
    simp only [List.all_cons, Bool.and_eq_true] at ha
    cases h with
    | cons h hs =>
      obtain ⟨bs, rfl⟩ := he
      refine ⟨?_, paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hs (fun U hU => hr U (.tail _ hU)) ha.2⟩
      exact hTW.detC _ _ (typed_of_tcv hO hTW T (.inr ha.1) (hr T (.head _)) bs h)

/-- The value `v` of `a` is of the types that `gU` and `gH` give `a`: a type-checked one of the first, and one that
Inox gives the second. -/
def ArgV {α : Type} (O : Oracle) (P : Program) (gU : α → Option Ty) (gH : α → Ty → Bool) (a : α) (v : Value) : Prop :=
  (∀ T, gU a = some T → TCV O P T v) ∧ ∀ T, gH a T = true → ∀ E, O.has_type P (.Env [] E) v T = true

theorem argV_of_tcvl {P : Program} : ∀ {As : List Ty} {vs : List Value}, TCVL O P As vs →
    List.Forall₂ (ArgV O P some fun _ _ => false) As vs
  | [], _, h => by cases h; exact .nil
  | A :: As, _, h => by
    cases h with
    | cons h hs => exact .cons ⟨fun T hT => by cases hT; exact h, fun T hT => by cases hT⟩ (argV_of_tcvl hs)

/-- Arguments of `argTysOk` are of the types of the parameters. -/
theorem argTysOk_typed {α : Type} {gU : α → Option Ty} {gH : α → Ty → Bool} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) :
    ∀ {ps : List Param} {as : List α} {vs : List Value} {bs : List Binding},
      argTysOk R gU gH ps as = true → List.Forall₂ (ArgV O R.program gU gH) as vs →
      ParamsTyped O R.program (.Env [] bs) vs ps
  | [], [], _, _, _, h => by cases h; trivial
  | [], _ :: _, _, _, h, _ => by simp [argTysOk] at h
  | .Param _ _ :: _, [], _, _, h, _ => by simp [argTysOk] at h
  | .Param x T :: ps, a :: as, _, bs, h, hv => by
    cases hv with
    | cons hv hvs =>
      simp only [argTysOk, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at h
      refine ⟨?_, argTysOk_typed hO hTW h.2 hvs⟩
      rcases h.1 with ⟨⟨ht, hr⟩, A, hA, he⟩ | hA
      · obtain rfl := ebeq_sound he
        exact hTW.detC _ _ (typed_of_tcv hO hTW T (.inr ht) (ebeq_sound hr) bs (hv.1 T hA))
      · exact hv.2 T hA bs

/-- A function value that Inox types has a value at arguments of the types of its parameters, of the type of
`appResTy`. -/
theorem appResTy_ok {α : Type} {gU : α → Option Ty} {gH : α → Ty → Bool} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {T U : Ty} {as : List α} (h : appResTy R T gU gH as = some U) {w : Value}
    (hw : O.has_type R.program (.Env [] []) w T = true) {vs : List Value}
    (hvs : List.Forall₂ (ArgV O R.program gU gH) as vs) :
    ∃ n v E, apply O R.program true n w vs = .Ok v ∧ O.has_type R.program (.Env [] E) v U = true := by
  unfold appResTy at h
  split at h
  swap
  · cases h
  next ps U' dep hparts =>
  split at h
  swap
  · cases h
  next hks =>
  cases h
  rw [Bool.and_eq_true] at hks
  obtain ⟨htot, hok⟩ := hks
  have hpt : ParamsTyped O R.program (.Env [] []) vs ps := argTysOk_typed hO hTW hok hvs
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by
    rw [InputRead.program, htot]; rfl⟩ hparts hw hpt
  exact ⟨n, a, _, ha, has_type_result hO hTW hparts hw hpt ha⟩

/-- Arguments of `argTysOk` have values of the types that are known of them. -/
theorem argTysOk_vals (hO : O.Sound) {R : InputRead} {env : Env} {gU : Expr → Option Ty} {gH : Expr → Ty → Bool}
    (hU : ∀ a T, gU a = some T → ∃ v, (∃ m, eval O R.program true m env a = .Ok v) ∧ TCV O R.program T v ∧ erase T = T)
    (hH : ∀ a T, gH a T = true → ∃ v, (∃ m, eval O R.program true m env a = .Ok v) ∧
      ∀ E, O.has_type R.program (.Env [] E) v T = true) :
    ∀ {ps : List Param} {es : List Expr}, argTysOk R gU gH ps es = true →
      ∃ m vs, eval_list O R.program true m env es = .Ok vs ∧
        List.Forall₂ (ArgV O R.program gU gH) es vs
  | _, [], _ => ⟨0, [], by rw [eval_list], .nil⟩
  | [], _ :: _, h => by simp [argTysOk] at h
  | .Param x T :: ps, a :: es, h => by
    simp only [argTysOk, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at h
    obtain ⟨k, vs, hk, hvs⟩ := argTysOk_vals hO hU hH h.2
    obtain ⟨v, m, hm⟩ : ∃ v m, eval O R.program true m env a = .Ok v := by
      rcases h.1 with ⟨-, A, hA, -⟩ | hA
      · obtain ⟨v, ⟨m, hm⟩, -⟩ := hU a A hA; exact ⟨v, m, hm⟩
      · obtain ⟨v, ⟨m, hm⟩, -⟩ := hH a T hA; exact ⟨v, m, hm⟩
    have same : ∀ {w : Value} {l : Int}, eval O R.program true l env a = .Ok w → v = w := fun {_ l} hl => by
      have h1 := eval_up (evalOk_of_sound hO) (le_max_left m l) hm
      rw [eval_up (evalOk_of_sound hO) (le_max_right m l) hl] at h1
      cases h1; rfl
    refine ⟨max m k, v :: vs, ?_, .cons ⟨fun A hA => ?_, fun A hA => ?_⟩ hvs⟩
    · rw [eval_list, eval_up (evalOk_of_sound hO) (le_max_left m k) hm]
      simp only [up_list (evalOk_of_sound hO) (le_max_right m k) es hk]
    · obtain ⟨w, ⟨l, hl⟩, hw, -⟩ := hU a A hA
      exact same hl ▸ hw
    · obtain ⟨w, ⟨l, hl⟩, hw⟩ := hH a A hA
      exact same hl ▸ hw

theorem appResTy_args {α : Type} {gU : α → Option Ty} {gH : α → Ty → Bool} {R : InputRead} {T U : Ty} {as : List α}
    (h : appResTy R T gU gH as = some U) : ∃ ps, argTysOk R gU gH ps as = true := by
  unfold appResTy at h
  split at h
  swap
  · cases h
  split at h
  · next hc => exact ⟨_, (Bool.and_eq_true_iff.mp hc).2⟩
  · cases h

theorem resTy_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {T U : Ty} (h : resTy R U = some T) {v : Value} {E : List Binding}
    (hv : O.has_type R.program (.Env [] E) v U = true) : TCV O R.program T v ∧ erase T = T := by
  unfold resTy at h
  split at h
  swap
  · cases h
  next hk =>
  cases h
  simp only [Bool.and_eq_true] at hk
  exact ⟨tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hk.1.1) hk.1.2 (eqCovB_ok hk.2) hv, erase_erase U⟩

theorem closedRes_ok {P : Program} (hTW : O.TypingWF P) {T U : Ty} (h : closedRes U = some T) {v : Value}
    {E : List Binding} (hv : O.has_type P (.Env [] E) v U = true) (E' : List Binding) :
    O.has_type P (.Env [] E') v T = true := by
  unfold closedRes at h
  split at h
  · next hc => cases h; rwa [has_type_sameClosed hTW hc E' E]
  · cases h

/-- The interpretation of an uninterpreted function is a function value of its type. -/
theorem unintFn_ok {R : InputRead} (hit : R.InterpsTyped O) {f : Id} {T : Ty} (h : unintFn R f = some T) :
    ∃ w, O.has_type R.program (.Env [] []) w T = true ∧ ∀ n vs v, apply O R.program true n w vs = .Ok v →
      unintSem O R.program n f vs = .Ok v := by
  obtain ⟨⟨f', tps, F⟩, hfd, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := List.find?_some hfd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hmem := List.mem_of_find?_eq_some hfd
  obtain ⟨ps0, _, _, b0, hi0⟩ := hit.2.1 _ _ hmem
  let _ : ByResults := ⟨false, [], []⟩
  obtain ⟨i, hl⟩ := lookup_interpretation_some hi0
  obtain ⟨hi, ps', _, _, b, rfl⟩ := lookup_interpretation_mem hl
  have ht := (hit.2.2 _ _ _ hmem [] ps' _ _ b hi rfl).2.1
  simp only [List.zip_nil_left, tyAt_nil] at ht
  refine ⟨_, ht, fun n vs v ha => ?_⟩
  have hpos : ¬ n ≤ 0 := by
    intro h0
    simp only [interpClosure] at ha
    rw [apply] at ha
    simp [h0] at ha
  unfold unintSem
  simp only [hpos, ite_false, InputRead.program, hl]
  simp only [interpClosure] at ha
  rw [apply] at ha
  simp only [hpos, dite_false, param_ids_interpParams] at ha
  split at ha
  · next bs hbs => rw [hbs]; simpa only [append_env_nil, InputRead.program] using ha
  all_goals cases ha

/-- The calls of an uninterpreted function have values, of the type of `unintAt`. -/
theorem unint_res {α : Type} {gU : α → Option Ty} {gH : α → Ty → Bool} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f : Id} {as : List α} {U : Ty} (h : unintAt R f gU gH as = some U)
    {vs : List Value} (hvs : List.Forall₂ (ArgV O R.program gU gH) as vs) :
    ∃ n v E, unintSem O R.program n f vs = .Ok v ∧ O.has_type R.program (.Env [] E) v U = true := by
  obtain ⟨F, hF, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w, hw, hs⟩ := unintFn_ok hit hF
  obtain ⟨n, v, E, hv, ht⟩ := appResTy_ok hO hTW h hw hvs
  exact ⟨n, v, E, hs _ _ _ hv, ht⟩

/-- The calls of an uninterpreted function have values, of the type of `unintTy`. -/
theorem unint_tcv (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f : Id} {As : List Ty} {T : Ty} (h : unintTy R f As = some T)
    {vs : List Value} (hvs : TCVL O R.program As vs) :
    ∃ n v, unintSem O R.program n f vs = .Ok v ∧ TCV O R.program T v ∧ erase T = T := by
  obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n, v, E, hv, ht⟩ := unint_res hO hTW hit hU (argV_of_tcvl hvs)
  exact ⟨n, v, hv, resTy_ok hO hTW h ht⟩

theorem unintSem_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) {f : Id}
    {vs : List Value} {v : Value} (h : unintSem O P n f vs = .Ok v) : unintSem O P m f vs = .Ok v := by
  unfold unintSem at h ⊢
  split at h
  · cases h
  next hn =>
  rw [ite_eq_right (show ¬ m ≤ 0 by omega)]
  cases P with
  | Program fs cs ss is fe ft =>
    simp only at h ⊢
    split at h
    · split at h
      · exact eval_up (evalOk_of_sound hO) (by omega) h
      all_goals cases h
    all_goals cases h

theorem tyAll_ok (hO : O.Sound) {P : Program} {env : Env} {g : Expr → Option Ty}
    (hg : ∀ a T, g a = some T → ∃ v, (∃ m, eval O P true m env a = .Ok v) ∧ TCV O P T v ∧
      erase T = T) : ∀ {es : List Expr} {Ts : List Ty}, tyAll g es = some Ts →
      ∃ vs, (∃ m, eval_list O P true m env es = .Ok vs) ∧ TCVL O P Ts vs ∧ ∀ T ∈ Ts, erase T = T
  | [], Ts, h => by
    simp only [tyAll, Option.some.injEq] at h; subst h
    exact ⟨[], ⟨0, by rw [eval_list]⟩, .nil, fun _ h => by cases h⟩
  | a :: es, Ts, h => by
    unfold tyAll at h
    split at h
    · next T Ts' h1 h2 =>
      cases h
      obtain ⟨v, ⟨m, hm⟩, hv, he⟩ := hg a T h1
      obtain ⟨vs, ⟨k, hk⟩, hvs, hes⟩ := tyAll_ok hO hg h2
      refine ⟨v :: vs, ⟨max m k, ?_⟩, .cons hv hvs, fun U hU => ?_⟩
      · rw [eval_list, eval_up (evalOk_of_sound hO) (le_max_left m k) hm]
        simp only [up_list (evalOk_of_sound hO) (le_max_right m k) es hk]
      · rcases List.mem_cons.mp hU with rfl | hU
        · exact he
        · exact hes _ hU
    · cases h

/-- The variables of the types `H` have values that Inox gives these types. -/
def TypedEnv (O : Oracle) (P : Program) (H : List (Id × Option Ty)) (vs : List Binding) : Prop :=
  ∀ x T, H.lookup x = some (some T) → ∃ v, lookup_var vs x = .Ok v ∧ ∀ E, O.has_type P (.Env [] E) v T = true

theorem typedEnv_nil {P : Program} {vs : List Binding} : TypedEnv O P [] vs := fun _ _ h => by
  simp at h

theorem typedEnv_cons {P : Program} {H : List (Id × Option Ty)} {vs : List Binding} (h : TypedEnv O P H vs)
    (y : Id) {o : Option Ty} {a : Value} (ha : ∀ T, o = some T → ∀ E, O.has_type P (.Env [] E) a T = true) :
    TypedEnv O P ((y, o) :: H) (.Binding y a :: vs) := by
  intro x T hx
  by_cases hxy : x = y
  · subst hxy
    simp only [List.lookup_cons_self, Option.some.injEq] at hx
    exact ⟨a, by simp [lookup_var], ha T hx⟩
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hxy] at hx
    simpa [lookup_var, hxy] using h x T hx

theorem typedEnv_bind {P : Program} {R : InputRead} {g : Expr → Option Ty} : ∀ {ids : List Id} {As : List Ty}
    {es : List Expr} {xs : List Value} {bs : List Binding},
    List.Forall₂ (fun e a => ∀ T, g e = some T → ∀ E, O.has_type P (.Env [] E) a T = true) es xs →
      bind_all ids xs = .Ok bs → TypedEnv O P (ids.zip (heldTys R g As es)) bs
  | [], _, _, _, _, _, _ => by rw [List.zip_nil_left]; exact typedEnv_nil
  | y :: ids, [], _, _, _, _, _ => by rw [heldTys, List.zip_nil_right]; exact typedEnv_nil; simp
  | y :: ids, _ :: _, [], _, _, _, _ => by rw [heldTys, List.zip_nil_right]; exact typedEnv_nil; simp
  | y :: ids, A :: As, e :: es, xs, bs, hx, hb => by
    cases hx with
    | cons ha t =>
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' =>
        cases hb
        refine typedEnv_cons (typedEnv_bind t hb') y fun T hT => ?_
        split at hT
        · cases hT
        · exact ha T hT
      all_goals cases hb

/-- The values of the members `es` have the types that `g` gives them. -/
theorem typed_members (hO : O.Sound) {P : Program} {env : Env} {g : Expr → Option Ty}
    (hg : ∀ a T, g a = some T → ∃ v, (∃ m, eval O P true m env a = .Ok v) ∧
      ∀ E, O.has_type P (.Env [] E) v T = true) {m : Int} : ∀ {es : List Expr} {xs : List Value},
      eval_list O P true m env es = .Ok xs →
      List.Forall₂ (fun e a => ∀ T, g e = some T → ∀ E, O.has_type P (.Env [] E) a T = true) es xs
  | [], xs, h => by rw [eval_list] at h; cases h; exact .nil
  | e :: es, xs, h => by
    obtain ⟨x, xs, hx, hxs, rfl⟩ := evals_cons.1 h
    refine .cons (fun T hT => ?_) (typed_members hO hg hxs)
    obtain ⟨v, ⟨k, hk⟩, hv⟩ := hg e T hT
    have h1 := eval_up (evalOk_of_sound hO) (le_max_left m k) hx
    rw [eval_up (evalOk_of_sound hO) (le_max_right m k) hk] at h1
    cases h1
    exact hv

/-- The value of an expression that has one of the type `T` is of the type. -/
theorem typed_same (hO : O.Sound) {P : Program} {env : Env} {e : Expr} {T : Ty}
    (h : ∃ v, (∃ m, eval O P true m env e = .Ok v) ∧ ∀ E, O.has_type P (.Env [] E) v T = true) {m : Int}
    {w : Value} (hw : eval O P true m env e = .Ok w) (E : List Binding) :
    O.has_type P (.Env [] E) w T = true := by
  obtain ⟨v, ⟨k, hk⟩, hv⟩ := h
  have h1 := eval_up (evalOk_of_sound hO) (le_max_left m k) hw
  rw [eval_up (evalOk_of_sound hO) (le_max_right m k) hk] at h1
  cases h1
  exact hv E

theorem app_evals (hO : O.Sound) {P : Program} {env : Env} {g : Expr} {es : List Expr} {w v : Value}
    {xs : List Value} {m k l : Int} (hm : eval O P true m env g = .Ok w)
    (hk : eval_list O P true k env es = .Ok xs) (hl : apply O P true l w xs = .Ok v) :
    ∃ n, eval O P true n env (.Application g es) = .Ok v := by
  refine ⟨max m (max k l), ?_⟩
  rw [eval, eval_up (evalOk_of_sound hO) (le_max_left _ _) hm,
    up_list (evalOk_of_sound hO) (le_trans (le_max_left _ _) (le_max_right m _)) _ hk]
  exact (apply_mono_all hO (le_trans (le_max_right _ _) (le_max_right m _)) w xs).ok hl

/-- The variables that `e` reads keep their types in the environment that its closure captures. -/
theorem envT_trim {P : Program} {Γ : List (Id × Ty)} {vs : List Binding} (h : EnvT O P Γ vs) (e : Expr) :
    EnvT O P (Γ.filter fun p => occurs_free p.1 e) (sort_bindings (trim_vars e [] vs)) := by
  intro x T hx
  have hf : occurs_free x e = true ∧ ibVarTy Γ x = some T := by
    clear h
    induction Γ with
    | nil => simp [ibVarTy] at hx
    | cons p Γ ih =>
      obtain ⟨y, U⟩ := p
      rw [List.filter_cons] at hx
      split at hx
      · next hy =>
        simp only [ibVarTy] at hx ⊢
        split at hx
        · next hxy => subst hxy; exact ⟨hy, by simpa using hx⟩
        · next hxy => rw [ite_eq_right hxy]; exact ih hx
      · next hy =>
        obtain ⟨h1, h2⟩ := ih hx
        have hxy : x ≠ y := fun h => hy (h ▸ h1)
        exact ⟨h1, by rw [ibVarTy, ite_eq_right hxy]; exact h2⟩
  rw [Inox.Canon.lookup_sort_trim hf.1]
  exact h x T hf.2

theorem typedEnv_trim {P : Program} {H : List (Id × Option Ty)} {vs : List Binding} (h : TypedEnv O P H vs)
    (e : Expr) : TypedEnv O P (H.filter fun p => occurs_free p.1 e) (sort_bindings (trim_vars e [] vs)) := by
  intro x T hx
  have hf : occurs_free x e = true ∧ H.lookup x = some (some T) := by
    clear h
    induction H with
    | nil => simp at hx
    | cons p H ih =>
      obtain ⟨y, U⟩ := p
      rw [List.filter_cons] at hx
      by_cases hxy : x = y
      · subst hxy
        split at hx
        · next hy => exact ⟨hy, by simpa using hx⟩
        · next hy => exact absurd (ih hx).1 hy
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hxy]
        split at hx
        · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hxy] at hx; exact ih hx
        · exact ih hx
  rw [Inox.Canon.lookup_sort_trim hf.1]
  exact h x T hf.2

theorem envT_params {P : Program} {Γ : List (Id × Ty)} {vs : List Binding} (h : EnvT O P Γ vs) :
    ∀ {ids : List Id} {Ts : List Ty} {xs : List Value} {bs : List Binding}, ids.length = Ts.length →
      TCVL O P (erase_all Ts) xs → bind_all ids xs = .Ok bs → EnvT O P (ids.zip Ts ++ Γ) (append_env bs vs)
  | [], [], xs, bs, _, hx, hb => by
    cases hx; rw [bind_all] at hb; cases hb; simpa [append_env] using h
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by cases hl
  | y :: ids, T :: Ts, xs, bs, hl, hx, hb => by
    rw [erase_all_cons] at hx
    cases hx with
    | cons ha t =>
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' =>
        cases hb
        simp only [append_env, List.zip_cons_cons, List.cons_append]
        exact envT_cons (envT_params h (Nat.succ.inj hl) t hb') y ha
      all_goals cases hb

theorem typedEnv_params {P : Program} {H : List (Id × Option Ty)} {vs : List Binding} (h : TypedEnv O P H vs) :
    ∀ {ids : List Id} {xs : List Value} {bs : List Binding}, bind_all ids xs = .Ok bs →
      TypedEnv O P (ids.map (fun x => (x, none)) ++ H) (append_env bs vs)
  | [], xs, bs, hb => by
    cases xs with
    | nil => rw [bind_all] at hb; cases hb; simpa [append_env] using h
    | cons => simp [bind_all] at hb
  | y :: ids, xs, bs, hb => by
    cases xs with
    | nil => simp [bind_all] at hb
    | cons x xs =>
      simp only [bind_all] at hb
      split at hb
      · next bs' hb' =>
        cases hb
        simp only [append_env, List.map_cons, List.cons_append]
        exact typedEnv_cons (typedEnv_params h hb') y fun _ h => by cases h
      all_goals cases hb

/-- A lambda of `lamBodySide` has a closure that Inox types, where its body has a value that Inox types at any values
of its parameters. -/
theorem lam_typed (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) {Γ : List (Id × Ty)} {H : List (Id × Option Ty)} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U : Ty} {σ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    (hTys : TysOk R.program σ tys) {vs : List Binding} (hT : typeV R σ Γ (.Lambda ps b) = some (.FunctionType Ts U))
    (hE : EnvT O R.program Γ vs) (hH : TypedEnv O R.program H vs) (hs : lamBodySide R σ Γ H ps b Ts U = true)
    (hb : ∀ vars, EnvT O R.program (lamInnerCtx Γ ps b Ts) vars → TypedEnv O R.program (lamBodyHeld H ps b) vars →
      ∃ v, (∃ m, eval O R.program true m (.Env tys vars) b = .Ok v) ∧ TypedV O R.program U v) :
    ∃ v, (∃ m, eval O R.program true m (.Env tys vs) (.Lambda ps b) = .Ok v) ∧
      ∀ E, O.has_type R.program (.Env [] E) v (.FunctionType Ts U) = true := by
  obtain ⟨v, ⟨m, hm⟩, hv, he⟩ := typeV_ok hO hTW hag hTys hT hE
  refine ⟨v, ⟨m, hm⟩, fun E => ?_⟩
  simp only [erase, Ty.FunctionType.injEq] at he
  simp only [lamBodySide, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨hl, h1⟩, h2⟩, hU⟩, ha⟩ := hs
  rw [eval] at hm
  cases hm
  refine hTW.detC _ _ (typed_lam_res hO hTW hv (lamAdm_admitted hO hTW InterpsOk.admits
    (stepGt_sub hO hTW (.Lambda ps b)) hTys.1
    (fun x V hf hV => (hE x V hV).imp fun _ h => ⟨(Inox.Canon.lookup_sort_trim hf vs).trans h.1, h.2⟩)
    (fun x V hf hV => (hH x V hV).imp fun _ h => ⟨(Inox.Canon.lookup_sort_trim hf vs).trans h.1, h.2⟩)
    ha he.1 he.2 hv) h1 he.1 he.2 h2 hU (fun qa hqa _ xs hxs _ _ => ?_) E)
  · obtain ⟨bs, hbs⟩ := bind_all_ok' (hl.trans (tcvl_length hxs))
    obtain ⟨r, ⟨k, hk⟩, hr⟩ := hb (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs)))
      (envT_params (envT_trim hE _) hl (he.1.symm ▸ hxs) hbs) (typedEnv_params (typedEnv_trim hH _) hbs)
    have hk := Inox.Truth.feval_sound_guarded_with hO hTW hqa
      (Inox.Complete.feval_of_eval hO hRsp hTW (eval_up (evalOk_of_sound hO) (le_max_left k 0) hk))
    refine ⟨max k 0 + 1, r, ?_, hr⟩
    have hn : ¬ max k 0 + 1 ≤ 0 := by omega
    simp only [apply_with, capture, hn, hbs, dite_false, Int.add_sub_cancel]
    exact hk

mutual
/-- An expression has a value, of the type of `typeU`. -/
theorem typeU_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {bo : Expr → Bool}
    (hbo : ClosedBools O R.program bo) : ∀ (n : Nat) {σ Γ : List (Id × Ty)} {H : List (Id × Option Ty)} {e : Expr} {T : Ty}
    {tys : List TypeBinding} {vs : List Binding}, TyAgree σ tys → TysOk R.program σ tys → typeU R bo n σ Γ H e = some T →
      EnvT O R.program Γ vs → TypedEnv O R.program H vs →
      ∃ v, (∃ m, eval O R.program true m (.Env tys vs) e = .Ok v) ∧ TCV O R.program T v ∧
        erase T = T
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeU] at h
  | n + 1, σ, Γ, H, e, T, tys, vs, hag, hTys, h, hE, hH => by
    have ih := fun {σ Γ H e T tys vs} => typeU_ok hO hRsp hTW hit hbo n (σ := σ) (Γ := Γ) (H := H) (e := e) (T := T) (tys := tys) (vs := vs)
    have ihH := fun {σ Γ H e T tys vs} => typeH_ok hO hRsp hTW hit hbo n (σ := σ) (Γ := Γ) (H := H) (e := e) (T := T) (tys := tys) (vs := vs)
    have ihs := fun {es Ts} => tyAll_ok hO (es := es) (Ts := Ts) fun a T h => ih (e := a) (T := T) hag hTys h hE hH
    have iha := fun {ps es} => argTysOk_vals hO (ps := ps) (es := es) (fun a T h => ih (e := a) (T := T) hag hTys h hE hH)
      fun a T h => argOfTy_ok hO hRsp hTW hbo (fun a T h => ihH (e := a) (T := T) hag hTys h hE hH) h
    unfold typeU at h
    split at h
    · next hv => cases h; exact typeV_ok hO hTW hag hTys hv hE
    split at h
    · split at h
      · next U hU =>
        obtain ⟨v, ⟨m, hm⟩, hv, he⟩ := ih hag hTys hU hE hH
        obtain ⟨w, ⟨k, hk⟩, hw⟩ := ih hag hTys h (envT_cons hE _ (he.symm ▸ hv))
          (typedEnv_cons hH _ fun T hT => by
            split at hT
            · cases hT
            · exact typed_same hO (ihH hag hTys hT hE hH) hm)
        refine ⟨w, ⟨max m k, ?_⟩, hw⟩
        rw [eval, eval_up (evalOk_of_sound hO) (le_max_left m k) hm]
        exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
      · cases h
    · obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨F, -, hF⟩ := Option.bind_eq_some_iff.mp hU
      obtain ⟨m, xs, hm, hx⟩ := iha (appResTy_args hF).choose_spec
      obtain ⟨k, v, E, hv, ht⟩ := unint_res hO hTW hit hU hx
      refine ⟨v, ⟨max m k, ?_⟩, resTy_ok hO hTW h ht⟩
      rw [eval_unint_sem hO (up_list (evalOk_of_sound hO) (le_max_left m k) _ hm)]
      exact unintSem_mono hO (le_max_right m k) hv
    · next f tps args _ =>
      split at h
      · next f0 tparams ids ptys res b As hf hAs =>
        simp only at h
        split at h
        · next hc =>
          obtain ⟨hlen, hθ, hd⟩ := hc
          obtain ⟨xs, ⟨m, hm⟩, hx, he⟩ := ihs hAs
          obtain ⟨bs, hbs⟩ := bind_all_ok' (hlen.trans (tcvl_length hx))
          obtain ⟨w, ⟨k, hk⟩, hw⟩ := ih (tyAgree_bind hag tparams tps) (tysOk_bind hθ
            (by rw [erase_all_erase_all]; exact tyAgree_map hag tps) hd) h (envT_bind (tcvl_erased hx he) hbs)
            (typedEnv_bind (typed_members hO (fun a T hT => ihH hag hTys hT hE hH) hm) hbs)
          refine ⟨w, ⟨max m (max k 0 + 1), ?_⟩, hw⟩
          rw [eval, up_list (evalOk_of_sound hO) (le_max_left _ _) _ hm]
          have hn : ¬ (max m (max k 0 + 1) ≤ 0) := by omega
          simp only [call, InputRead.program, env_types, hn, hf, hbs, dite_false]
          exact eval_up (evalOk_of_sound hO) (by omega) hk
        · cases h
      · cases h
    · split at h
      · next F hF =>
        obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, ⟨m, hm⟩, hw⟩ := ihH hag hTys hF hE hH
        obtain ⟨k, xs, hk, hx⟩ := iha (appResTy_args hU).choose_spec
        obtain ⟨l, v, E, hv, ht⟩ := appResTy_ok hO hTW hU (hw []) hx
        exact ⟨v, app_evals hO hm hk hv, resTy_ok hO hTW h ht⟩
      · cases h
    · split at h
      · next es mk hp =>
        split at h
        · next As hAs =>
          simp only at h
          split at h
          · next hn =>
            obtain ⟨xs, ⟨m, hm⟩, hx, he⟩ := ihs hAs
            obtain ⟨bs, hbs⟩ := bind_all_ok' (hn.1.trans (tcvl_length hx))
            obtain ⟨w, ⟨k, hk⟩, hw⟩ := typeV_ok hO hTW hag hTys h (envT_bind (tcvl_erased hx he) hbs)
            refine ⟨w, ⟨max m k, ?_⟩, hw⟩
            have hl := lookup_bind_all [] hn.2 hbs
            rw [append_env_nil] at hl
            let _ : ByResults := ⟨false, [], []⟩
            rw [parts_eval hp (up_list (evalOk_of_sound hO) (le_max_left m k) _ hm) (eval_vars_sem hl)
              (env' := .Env tys bs) rfl]
            exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
          · cases h
        · cases h
      · cases h

/-- An expression has a value, which Inox gives the type of `typeH`. -/
theorem typeH_ok (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {bo : Expr → Bool}
    (hbo : ClosedBools O R.program bo) : ∀ (n : Nat) {σ Γ : List (Id × Ty)} {H : List (Id × Option Ty)} {e : Expr} {T : Ty}
    {tys : List TypeBinding} {vs : List Binding}, TyAgree σ tys → TysOk R.program σ tys → typeH R bo n σ Γ H e = some T →
      EnvT O R.program Γ vs → TypedEnv O R.program H vs →
      ∃ v, (∃ m, eval O R.program true m (.Env tys vs) e = .Ok v) ∧
        ∀ E, O.has_type R.program (.Env [] E) v T = true
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeH] at h
  | n + 1, σ, Γ, H, e, T, tys, vs, hag, hTys, h, hE, hH => by
    have ih := fun {σ Γ H e T tys vs} => typeU_ok hO hRsp hTW hit hbo n (σ := σ) (Γ := Γ) (H := H) (e := e) (T := T) (tys := tys) (vs := vs)
    have ihH := fun {σ Γ H e T tys vs} => typeH_ok hO hRsp hTW hit hbo n (σ := σ) (Γ := Γ) (H := H) (e := e) (T := T) (tys := tys) (vs := vs)
    have ihs := fun {es Ts} => tyAll_ok hO (es := es) (Ts := Ts) fun a T h => ih (e := a) (T := T) hag hTys h hE hH
    have iha := fun {ps es} => argTysOk_vals hO (ps := ps) (es := es) (fun a T h => ih (e := a) (T := T) hag hTys h hE hH)
      fun a T h => argOfTy_ok hO hRsp hTW hbo (fun a T h => ihH (e := a) (T := T) hag hTys h hE hH) h
    unfold typeH at h
    split at h
    · next x =>
      obtain ⟨v, hv, ht⟩ := hH x T (Option.join_eq_some_iff.mp h)
      exact ⟨v, ⟨0, by rw [eval]; exact hv⟩, ht⟩
    · split at h
      · next U hU =>
        obtain ⟨v, ⟨m, hm⟩, hv, he⟩ := ih hag hTys hU hE hH
        obtain ⟨w, ⟨k, hk⟩, hw⟩ := ihH hag hTys h (envT_cons hE _ (he.symm ▸ hv))
          (typedEnv_cons hH _ fun T hT => by
            split at hT
            · cases hT
            · exact typed_same hO (ihH hag hTys hT hE hH) hm)
        refine ⟨w, ⟨max m k, ?_⟩, hw⟩
        rw [eval, eval_up (evalOk_of_sound hO) (le_max_left m k) hm]
        exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
      · cases h
    · split at h
      · next T1 U hc h1 h2 =>
        split at h
        · next he =>
          cases h
          obtain rfl := tyBeq_eq _ _ he
          obtain ⟨b, ⟨m, hm⟩, hb, -⟩ := ih hag hTys hc hE hH
          cases hb; rename_i hb
          cases b <;> simp [baseV] at hb
          next b =>
          cases b
          · obtain ⟨w, ⟨k, hk⟩, hw⟩ := ihH hag hTys h2 hE hH
            refine ⟨w, ⟨max m k, ?_⟩, hw⟩
            rw [eval]
            simp only [eval_bool, eval_up (evalOk_of_sound hO) (le_max_left m k) hm, Bool.false_eq_true, dite_false]
            exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
          · obtain ⟨w, ⟨k, hk⟩, hw⟩ := ihH hag hTys h1 hE hH
            refine ⟨w, ⟨max m k, ?_⟩, hw⟩
            rw [eval]
            simp only [eval_bool, eval_up (evalOk_of_sound hO) (le_max_left m k) hm, dite_true]
            exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
        · cases h
      · cases h
    · obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨F, -, hF⟩ := Option.bind_eq_some_iff.mp hU
      obtain ⟨m, xs, hm, hx⟩ := iha (appResTy_args hF).choose_spec
      obtain ⟨k, v, E, hv, ht⟩ := unint_res hO hTW hit hU hx
      refine ⟨v, ⟨max m k, ?_⟩, closedRes_ok hTW h ht⟩
      rw [eval_unint_sem hO (up_list (evalOk_of_sound hO) (le_max_left m k) _ hm)]
      exact unintSem_mono hO (le_max_right m k) hv
    · next f tps args =>
      split at h
      · next f0 tparams ids ptys res b As hf hAs =>
        simp only at h
        split at h
        · next hc =>
          obtain ⟨hlen, hθ, hd⟩ := hc
          obtain ⟨xs, ⟨m, hm⟩, hx, he⟩ := ihs hAs
          obtain ⟨bs, hbs⟩ := bind_all_ok' (hlen.trans (tcvl_length hx))
          obtain ⟨w, ⟨k, hk⟩, hw⟩ := ihH (tyAgree_bind hag tparams tps) (tysOk_bind hθ
            (by rw [erase_all_erase_all]; exact tyAgree_map hag tps) hd) h (envT_bind (tcvl_erased hx he) hbs)
            (typedEnv_bind (typed_members hO (fun a T hT => ihH hag hTys hT hE hH) hm) hbs)
          refine ⟨w, ⟨max m (max k 0 + 1), ?_⟩, hw⟩
          rw [eval, up_list (evalOk_of_sound hO) (le_max_left _ _) _ hm]
          have hn : ¬ (max m (max k 0 + 1) ≤ 0) := by omega
          simp only [call, InputRead.program, env_types, hn, hf, hbs, dite_false]
          exact eval_up (evalOk_of_sound hO) (by omega) hk
        · cases h
      · cases h
    · split at h
      · next F hF =>
        obtain ⟨U, hU, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨w, ⟨m, hm⟩, hw⟩ := ihH hag hTys hF hE hH
        obtain ⟨k, xs, hk, hx⟩ := iha (appResTy_args hU).choose_spec
        obtain ⟨l, v, E, hv, ht⟩ := appResTy_ok hO hTW hU (hw []) hx
        exact ⟨v, app_evals hO hm hk hv, closedRes_ok hTW h ht⟩
      · cases h
    · next ps b =>
      split at h
      · next Ts U hT =>
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true] at hc
          obtain ⟨hs, hc⟩ := hc
          refine lam_typed hO hRsp hTW hag hTys hT hE hH hs fun vars hE' hH' => ?_
          rcases hc with ⟨ht, U', hb, he⟩ | ⟨U', hb, he⟩
          · obtain rfl := tyBeq_eq _ _ he
            obtain ⟨v, hv, hw, he⟩ := ih hag hTys hb hE' hH'
            exact ⟨v, hv, fun E => typed_of_tcv hO hTW _ (.inr ht) he E hw⟩
          · obtain rfl := tyBeq_eq _ _ he
            obtain ⟨v, hv, hw⟩ := ihH hag hTys hb hE' hH'
            exact ⟨v, hv, fun E => hTW.true_detC _ (by simp [Question.IsExt]) (hw E)⟩
        · cases h
      · cases h
    · cases h
end

/-! ## The variables of a context -/

/-- The types that the type parameters bound in `tenv` stand for. -/
def tenvT (tenv : List TypeBinding) : List (Id × Ty) :=
  tenv.map fun | .TypeBinding x U uenv => (x, erase (Intended.resolveT uenv U))

/-- `TysDecl`, as a check. -/
def tysDeclB (ss : List ADTSort) (tys : List TypeBinding) : Bool :=
  tys.all fun | .TypeBinding _ u uenv => declared_type ss (erase (Intended.resolveT uenv u))

theorem tysOk_tenvT {P : Program} {tenv : List TypeBinding} (h : tysDeclB (pSs P) tenv = true) :
    TysOk P (tenvT tenv) tenv :=
  ⟨fun he => List.map_eq_nil_iff.mp he, fun _ _ _ hm => List.all_eq_true.mp h _ hm⟩

/-- `HasTyEnv`, as a check `n` environments deep. -/
def tenvOk (ss : List ADTSort) : Nat → List TypeBinding → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, tenv => tenv.all fun | .TypeBinding _ U uenv => HasTyOk ss U && tenvOk ss n uenv

theorem tenvOk_sound {ss : List ADTSort} : ∀ (n : Nat) {tenv : List TypeBinding},
    tenvOk ss n tenv = true → HasTyEnv ss tenv
  | _, [], _ => .nil
  | 0, _ :: _, h => by simp [tenvOk] at h
  | n + 1, b :: tenv, h => by
    have : ∀ {l : List TypeBinding}, (l.all fun | .TypeBinding _ U uenv => HasTyOk ss U && tenvOk ss n uenv) =
        true → HasTyEnv ss l := by
      intro l
      induction l with
      | nil => exact fun _ => .nil
      | cons b l ih =>
        intro h
        cases b
        simp only [List.all_cons, Bool.and_eq_true] at h
        exact .cons h.1.1 (tenvOk_sound n h.1.2) (ih h.2)
    exact this (by simpa only [tenvOk] using h)

theorem tyAgree_tenvT : ∀ (tenv : List TypeBinding), TyAgree (tenvT tenv) tenv
  | [] => tyAgree_nil
  | .TypeBinding y U uenv :: tenv => fun x => by
    rw [esubst_tp]
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := U) (uenv := uenv) (by simp [lookup_type])]
      simp [tenvT, erase_erase]
    · have ih := tyAgree_tenvT tenv x
      have hb : (x == y) = false := by simpa using hx
      rw [esubst_tp] at ih
      simp only [tenvT, List.map_cons, List.lookup_cons, hb]
      rw [← tenvT, ← ih]
      cases hl : lookup_type tenv x with
      | none => rw [resolveT_tp_none hl, resolveT_tp_none (by simpa [lookup_type, hx] using hl)]
      | some b =>
        cases b
        rw [resolveT_tp_some hl, resolveT_tp_some (by simpa [lookup_type, hx] using hl)]

/-- The types of the variables of a context, of those that `HasTyOk` accepts and whose data types
have the typing of their equalities, where the type parameters stand for what `tenv` binds them
to. -/
def ctxT (P : Program) (tenv : List TypeBinding) : List CVar → List (Id × Ty)
  | [] => []
  | c :: cs =>
    if HasTyOk (pSs P) c.T && eqCovB P (erase (Intended.resolveT tenv c.T)) then
      (c.x, erase (Intended.resolveT tenv c.T)) :: ctxT P tenv cs
    else (ctxT P tenv cs).filter fun p => !decide (p.1 = c.x)

theorem ibVarTy_filter {x y : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)},
    ibVarTy (Γ.filter fun p => !decide (p.1 = y)) x = some T → x ≠ y ∧ ibVarTy Γ x = some T
  | [], h => by simp [ibVarTy] at h
  | (z, U) :: Γ, h => by
    rw [List.filter_cons] at h
    split at h
    · next hz =>
      have hzy : z ≠ y := by simpa using hz
      simp only [ibVarTy] at h ⊢
      split at h
      · next hxz => cases h; subst hxz; exact ⟨hzy, by simp⟩
      · next hxz => rw [ite_eq_right hxz]; exact ibVarTy_filter h
    · next hz =>
      have hz : z = y := by simpa using hz
      obtain ⟨h1, h2⟩ := ibVarTy_filter h
      exact ⟨h1, by rw [ibVarTy, ite_eq_right (hz ▸ h1)]; exact h2⟩

/-- The variables of a context have values of their types. -/
theorem ctxT_ok [FunTyping] {M : SmtModel} {C : Codes} {CT : DCodes} (hO : O.Sound) {P : Program}
    [KeepsAdmitted O P]
    (hTW : O.TypingWF P) (hF : HasTyFields P) {D : List Data} {K : CMap}
    {tenv : List TypeBinding} (hE : HasTyEnv (pSs P) tenv) :
    ∀ {ctx : List CVar} {bs : List Binding}, CtxOk D O P K C CT M tenv ctx bs →
      EnvT O P (ctxT P tenv ctx) bs
  | [], [], _ => envT_nil
  | [], _ :: _, h | _ :: _, [], h => by simp [CtxOk] at h
  | u :: ctx, .Binding x v :: bs, ⟨hx, ⟨_, _, _, hT, _⟩, hr⟩ => by
    subst hx
    have ih := ctxT_ok hO hTW hF hE hr
    unfold ctxT
    split
    · next hk =>
      simp only [Bool.and_eq_true] at hk
      exact envT_cons ih _ (by
        rw [erase_erase]; exact tcv_of_has_type hO hTW hF hE hk.1 (eqCovB_ok hk.2) hT.1)
    · intro y T hy
      obtain ⟨hne, hy⟩ := ibVarTy_filter hy
      simpa [lookup_var, hne] using ih y T hy

/-- The variables of a context with their types, of those that mention no variables, where the type
parameters stand for what `tenv` binds them to. -/
def ctxH (tenv : List TypeBinding) (ctx : List CVar) : List (Id × Option Ty) :=
  ctx.map fun c => (c.x, let T := Intended.resolveT tenv c.T; if sameClosed tenv c.T T then some T else none)

/-- Inox gives the values of the variables of a context their types. -/
theorem ctxH_ok [FunTyping] {M : SmtModel} {C : Codes} {CT : DCodes} {P : Program} (hTW : O.TypingWF P)
    {D : List Data} {K : CMap} {tenv : List TypeBinding} :
    ∀ {ctx : List CVar} {bs : List Binding}, CtxOk D O P K C CT M tenv ctx bs → TypedEnv O P (ctxH tenv ctx) bs
  | [], [], _ => typedEnv_nil
  | [], _ :: _, h | _ :: _, [], h => by simp [CtxOk] at h
  | u :: ctx, .Binding x v :: bs, ⟨hx, ⟨_, _, _, hT, _⟩, hr⟩ => by
    subst hx
    refine typedEnv_cons (ctxH_ok hTW hr) _ fun T h E => ?_
    dsimp only at h
    split at h
    · next hc => cases h; rw [← has_type_sameClosed hTW hc bs E]; exact hT.1
    · cases h

/-- The predicate `p` has a Boolean value, where the variables of `ctx` have values of their types. -/
def boolT (R : InputRead) (tenv : List TypeBinding) (ctx : List CVar) (p : Expr) : Bool :=
  tenvOk R.sorts 32 tenv && hasTyFieldsB R.program && tysDeclB R.sorts tenv &&
    ((match typeU R (boolRec R [] []) 32 (tenvT tenv) (ctxT R.program tenv ctx) (ctxH tenv ctx) p with
      | some .BooleanType => true
      | _ => false) || boolRec R (tenvT tenv) (ctxT R.program tenv ctx) p)

theorem boolT_ok [FunTyping] {M : SmtModel} {C : Codes} {CT : DCodes} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O)
    {D : List Data} {K : CMap} {tenv : List TypeBinding} {ctx : List CVar}
    {bs : List Binding} {p : Expr} (h : boolT R tenv ctx p = true)
    (hc : CtxOk D O R.program K C CT M tenv ctx bs) :
    ∃ b, Evs O R.program (.Env tenv bs) p (.BoolV b) := by
  simp only [boolT, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hE, hF⟩, hD⟩, h⟩ := h
  rcases Bool.or_eq_true_iff.mp h with h | h
  swap
  · obtain ⟨b, m, hm⟩ := boolRec_ok hO hTW (fun h => by simpa [tenvT] using h) (tyAgree_tenvT tenv) (tysOk_tenvT hD) h
      (ctxT_ok hO hTW (hasTyFieldsB_ok hF) (tenvOk_sound 32 hE) hc)
    exact ⟨_, m, Inox.Complete.feval_of_eval hO hRsp hTW hm⟩
  split at h
  · next hT =>
    obtain ⟨v, ⟨m, hm⟩, hv, -⟩ := typeU_ok hO hRsp hTW hit (boolRec_closed hO hTW) 32 (tyAgree_tenvT tenv) (tysOk_tenvT hD) hT
      (ctxT_ok hO hTW (hasTyFieldsB_ok hF) (tenvOk_sound 32 hE) hc) (ctxH_ok hTW hc)
    cases hv; rename_i hb
    cases v <;> simp [baseV] at hb
    exact ⟨_, m, Inox.Complete.feval_of_eval hO hRsp hTW hm⟩
  · cases h

end

theorem appResTy_interps {α : Type} (R : InputRead) (is : List Interpretation) (T : Ty) (gU : α → Option Ty) (gH : α → Ty → Bool)
    (as : List α) : appResTy { R with interps := is } T gU gH as = appResTy R T gU gH as := by
  have h : ∀ ps as, argTysOk { R with interps := is } gU gH ps as = argTysOk R gU gH ps as := by
    intro ps as
    fun_induction argTysOk R gU gH ps as <;> simp_all [argTysOk]
  simp only [appResTy, h]

theorem unintAt_interps {α : Type} (R : InputRead) (is : List Interpretation) (f : Id) (gU : α → Option Ty) (gH : α → Ty → Bool)
    (as : List α) : unintAt { R with interps := is } f gU gH as = unintAt R f gU gH as := by
  simp only [unintAt, appResTy_interps]
  rfl

theorem unintTy_interps (R : InputRead) (is : List Interpretation) :
    unintTy { R with interps := is } = unintTy R := by
  funext f As
  simp only [unintTy, unintAt_interps]
  rfl

/-- The checks don't read the interpretations. -/
theorem typeUH_interps (R : InputRead) (bo : Expr → Bool) (is : List Interpretation) (n : Nat) :
    typeU { R with interps := is } bo n = typeU R bo n ∧ typeH { R with interps := is } bo n = typeH R bo n := by
  have hV : typeV { R with interps := is } = typeV R := rfl
  have hc : closedOf { R with interps := is } bo = closedOf R bo := by
    funext n
    induction n with
    | zero => funext T e; simp only [closedOf]
    | succ n ih => funext T e; simp only [closedOf, ih]
  have ht : argOfTy { R with interps := is } bo = argOfTy R bo := by
    funext g a T; simp only [argOfTy, hc]
  have hl : ∀ g As es, heldTys { R with interps := is } g As es = heldTys R g As es := by
    intro g As es
    fun_induction heldTys R g As es <;> simp_all [heldTys]
  have hr : resTy { R with interps := is } = resTy R := rfl
  have hs : lamBodySide { R with interps := is } = lamBodySide R := rfl
  induction n with
  | zero => exact ⟨by funext σ Γ H e; simp only [typeU], by funext σ Γ H e; simp only [typeH]⟩
  | succ n ih =>
    exact ⟨by funext σ Γ H e; simp only [typeU, ih.1, ih.2, hV, unintAt_interps, appResTy_interps, hr, hl, ht],
      by funext σ Γ H e; simp only [typeH, ih.1, ih.2, hV, hs, unintAt_interps, appResTy_interps, hl, ht]⟩

theorem typeU_interps (R : InputRead) (bo : Expr → Bool) (is : List Interpretation) (n : Nat) :
    typeU { R with interps := is } bo n = typeU R bo n := (typeUH_interps R bo is n).1

/-- `ctxT` doesn't read the interpretations. -/
theorem ctxT_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} (tenv : List TypeBinding) :
    ∀ ctx : List CVar, ctxT (.Program fs cs ss is fe ft) tenv ctx = ctxT (.Program fs cs ss is' fe ft) tenv ctx
  | [] => rfl
  | c :: ctx => by
    rw [ctxT, ctxT, eqCovB_interps (is := is) (is' := is'), ctxT_interps (is := is) (is' := is') tenv ctx]
    rfl

theorem boolT_interps (R : InputRead) (is : List Interpretation) :
    boolT { R with interps := is } = boolT R := by
  funext tenv ctx p
  simp only [boolT, typeU_interps, InputRead.program, ctxT_interps (is := is) (is' := R.interps)]
  rfl

end Inox.Joined
