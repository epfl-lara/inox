/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.LamHasType
public import Inox.Joined.LamInstances
public import Inox.Joined.BodyVal
public import Inox.Joined.CallArgs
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
datatypes, sets, bags and maps. The arguments of the calls may be of any type of `typedTy` without
function values.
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

set_option maxHeartbeats 800000 in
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
value. -/
def typeV (R : InputRead) (σ Γ : List (Id × Ty)) (e : Expr) : Option Ty :=
  let GT := gtOf R.funs R.ctors R.sorts e
  if (fvE e).all (fun x => (ibVarTy Γ x).isSome) && valued R.funs R.ctors R.sorts GT noRich 200 false σ [] Γ e then
    tcE R.ctors R.sorts GT σ Γ e
  else none

/-- The type of the values of the calls of the uninterpreted function `f` of the input at arguments
of the types `As`, where the functions of the input are total. -/
def unintTy (R : InputRead) (f : Id) (As : List Ty) : Option Ty :=
  if R.total && hasTyFieldsB R.program then
    match R.unintTys.find? fun p => decide (p.1 = f) && p.2.1.isEmpty with
    | some (_, _, T) => match fnParts T with
      | some (ps, U, _) =>
        if ebeqs (param_types ps) As && ebeqs (erase_all As) As &&
            As.all (fun T => typedTy R.ctors R.sorts T && noFun T) && HasTyOk R.sorts U then some (erase U) else none
      | none => none
    | none => none
  else none

/-- Names of variables. -/
def tvars (n : Nat) : List Id := (List.range n).map fun i => toString i

/-- The type of the value of `e`, where the variables have values of the types `Γ` and the type
parameters stand for the types `σ`: it has one, in
the program of the input `R`, whose uninterpreted functions have values where the functions are
total. -/
def typeU (R : InputRead) : Nat → List (Id × Ty) → List (Id × Ty) → Expr → Option Ty
  | 0, _, _, _ => none
  | n + 1, σ, Γ, e =>
    match typeV R σ Γ e with
    | some T => some T
    | none => match e with
      | .Let x v b => match typeU R n σ Γ v with
        | some T => typeU R n σ ((x, T) :: Γ) b
        | none => none
      | .UninterpretedCall f [] args => match tyAll (typeU R n σ Γ) args with
        | some As => unintTy R f As
        | none => none
      | .FunctionInvocation f [] args => match lookup_fun R.funs f, tyAll (typeU R n σ Γ) args with
        | .Ok (.FunDef _ [] xs _ _ b), some As =>
          if xs.length = As.length then typeU R n [] (xs.zip As) b else none
        | _, _ => none
      | _ => match parts e with
        | some (es, mk) => match tyAll (typeU R n σ Γ) es with
          | some As =>
            let xs := tvars As.length
            if xs.length = As.length ∧ xs.Nodup then
              typeV R σ (xs.zip As) (mk (xs.map .Variable))
            else none
          | none => none
        | none => none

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
theorem typeV_ok (hO : O.Sound) {R : InputRead} {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs : List Binding} (h : typeV R σ Γ e = some T) (hE : EnvT O R.program Γ vs) :
    ∃ v, (∃ m, eval O R.program true m (.Env tys vs) e = .Ok v) ∧ TCV O R.program T v ∧
      erase T = T := by
  unfold typeV at h
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨v, hv, hT⟩ := valued_sound (evalOk_of_sound hO) (gtOf_ok R.program e) rich_none 200 _ hag [] Γ e vs hc.2
    (fun x U a hx ha => by
      obtain ⟨b, hb, ht⟩ := hE x U hx
      rw [ha] at hb; cases hb; exact ht)
    (fun x hx => by
      have hs := hc.1 x (fvE_sound _ hx)
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨b, hb, -⟩ := hE x U hU
      exact ⟨fun _ => ⟨b, hb⟩, fun _ => hs⟩)
    (fun _ _ _ hf => by simp at hf) (fun h => by cases h)
  exact ⟨v, hv, hT T h, tcE_erased' h⟩

theorem paramsTyped_of_tcv (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {ps : List Param} {vs : List Value} {env : Env}, (∃ bs, env = .Env [] bs) →
      TCVL O P (param_types ps) vs → (∀ T ∈ param_types ps, erase T = T) →
      (param_types ps).all (fun T => typedTy (pCs P) (pSs P) T && noFun T) = true → ParamsTyped O P env vs ps
  | [], _, _, _, h, _, _ => by rw [param_types] at h; cases h; trivial
  | .Param x T :: ps, _, env, he, h, hr, ha => by
    simp only [param_types] at h hr ha
    simp only [List.all_cons, Bool.and_eq_true] at ha
    cases h with
    | cons h hs =>
      obtain ⟨bs, rfl⟩ := he
      refine ⟨?_, paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hs (fun U hU => hr U (.tail _ hU)) ha.2⟩
      exact hTW.detC _ _ (typed_of_tcv hO hTW T (.inr ha.1.2) ha.1.1 (hr T (.head _)) bs h)

/-- The calls of an uninterpreted function have values, of the type of `unintTy`. -/
theorem unint_tcv (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f : Id} {As : List Ty} {T : Ty} (h : unintTy R f As = some T)
    {vs : List Value} (hvs : TCVL O R.program As vs) :
    ∃ n v, unintSem O R.program n f vs = .Ok v ∧ TCV O R.program T v ∧ erase T = T := by
  unfold unintTy at h
  split at h
  swap
  · cases h
  next htot =>
  simp only [Bool.and_eq_true] at htot
  obtain ⟨htot, hfields⟩ := htot
  split at h
  swap
  · cases h
  next f' tps F hfd =>
  split at h
  swap
  · cases h
  next ps U dep hparts =>
  split at h
  swap
  · cases h
  next hks =>
  cases h
  simp only [Bool.and_eq_true] at hks
  obtain ⟨⟨⟨hps, her⟩, hok⟩, hU⟩ := hks
  have her := fun T hT => erased_mem (ebeqs_sound her) (T := T) hT
  obtain rfl := ebeqs_sound hps
  have hc := List.find?_some hfd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hmem := List.mem_of_find?_eq_some hfd
  obtain ⟨ps0, b0, hi0⟩ := hit.2.1 _ _ hmem
  let _ : ByResults := ⟨false, []⟩
  obtain ⟨i, hl⟩ := lookup_interpretation_some hi0
  obtain ⟨hi, ps', b, rfl⟩ := lookup_interpretation_mem hl
  have ht := (hit.2.2 _ _ _ hmem [] ps' b hi rfl).2.1
  simp only [List.zip_nil_left, tyAt_nil] at ht
  have hpt : ParamsTyped O R.program (.Env [] []) vs ps :=
    paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hvs her hok
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by
    rw [InputRead.program, htot]; rfl⟩ hparts ht hpt
  refine ⟨n, a, ?_, tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hfields) hU
    (has_type_result hO hTW hparts ht hpt ha), erase_erase U⟩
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

/-- An expression has a value, of the type of `typeU`. -/
theorem typeU_ok (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) : ∀ (n : Nat) {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    {tys : List TypeBinding} {vs : List Binding}, TyAgree σ tys → typeU R n σ Γ e = some T → EnvT O R.program Γ vs →
      ∃ v, (∃ m, eval O R.program true m (.Env tys vs) e = .Ok v) ∧ TCV O R.program T v ∧
        erase T = T
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | n + 1, σ, Γ, e, T, tys, vs, hag, h, hE => by
    have ih := fun {σ Γ e T tys vs} => typeU_ok hO hTW hit n (σ := σ) (Γ := Γ) (e := e) (T := T) (tys := tys) (vs := vs)
    have ihl := fun {es Ts} => tyAll_ok hO (es := es) (Ts := Ts) fun a T h => ih (e := a) (T := T) hag h hE
    unfold typeU at h
    split at h
    · next hv => cases h; exact typeV_ok hO hag hv hE
    split at h
    · split at h
      · next U hU =>
        obtain ⟨v, ⟨m, hm⟩, hv, he⟩ := ih hag hU hE
        obtain ⟨w, ⟨k, hk⟩, hw⟩ := ih hag h (envT_cons hE _ (he.symm ▸ hv))
        refine ⟨w, ⟨max m k, ?_⟩, hw⟩
        rw [eval, eval_up (evalOk_of_sound hO) (le_max_left m k) hm]
        exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
      · cases h
    · split at h
      · next As hAs =>
        obtain ⟨xs, ⟨m, hm⟩, hx, -⟩ := ihl hAs
        obtain ⟨k, v, hv, ht⟩ := unint_tcv hO hTW hit h hx
        refine ⟨v, ⟨max m k, ?_⟩, ht⟩
        rw [eval_unint_sem hO (up_list (evalOk_of_sound hO) (le_max_left m k) _ hm)]
        exact unintSem_mono hO (le_max_right m k) hv
      · cases h
    · split at h
      · next f0 ids ptys res b As hf hAs =>
        split at h
        · next hlen =>
          obtain ⟨xs, ⟨m, hm⟩, hx, he⟩ := ihl hAs
          obtain ⟨bs, hbs⟩ := bind_all_ok' (hlen.trans (tcvl_length hx))
          obtain ⟨w, ⟨k, hk⟩, hw⟩ := ih tyAgree_nil h (envT_bind (tcvl_erased hx he) hbs)
          refine ⟨w, ⟨max m (max k 0 + 1), ?_⟩, hw⟩
          rw [eval, up_list (evalOk_of_sound hO) (le_max_left _ _) _ hm]
          have hn : ¬ (max m (max k 0 + 1) ≤ 0) := by omega
          simp only [call, InputRead.program, hn, hf, hbs, bind_types, dite_false]
          exact eval_up (evalOk_of_sound hO) (by omega) hk
        · cases h
      · cases h
    · split at h
      · next es mk hp =>
        split at h
        · next As hAs =>
          simp only at h
          split at h
          · next hn =>
            obtain ⟨xs, ⟨m, hm⟩, hx, he⟩ := ihl hAs
            obtain ⟨bs, hbs⟩ := bind_all_ok' (hn.1.trans (tcvl_length hx))
            obtain ⟨w, ⟨k, hk⟩, hw⟩ := typeV_ok hO hag h (envT_bind (tcvl_erased hx he) hbs)
            refine ⟨w, ⟨max m k, ?_⟩, hw⟩
            have hl := lookup_bind_all [] hn.2 hbs
            rw [append_env_nil] at hl
            let _ : ByResults := ⟨false, []⟩
            rw [parts_eval hp (up_list (evalOk_of_sound hO) (le_max_left m k) _ hm) (eval_vars_sem hl)
              (env' := .Env tys bs) rfl]
            exact eval_up (evalOk_of_sound hO) (le_max_right m k) hk
          · cases h
        · cases h
      · cases h

/-! ## The variables of a context -/

/-- The types that the type parameters bound in `tenv` stand for. -/
def tenvT (tenv : List TypeBinding) : List (Id × Ty) :=
  tenv.map fun | .TypeBinding x U uenv => (x, erase (Intended.resolveT uenv U))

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

/-- The types of the variables of a context, of those that `HasTyOk` accepts, where the type
parameters stand for what `tenv` binds them to. -/
def ctxT (ss : List ADTSort) (tenv : List TypeBinding) : List CVar → List (Id × Ty)
  | [] => []
  | c :: cs => if HasTyOk ss c.T then (c.x, erase (Intended.resolveT tenv c.T)) :: ctxT ss tenv cs
    else (ctxT ss tenv cs).filter fun p => !decide (p.1 = c.x)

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
    (hTW : O.TypingWF P) (hF : HasTyFields P) {D : List Data} {K : CMap}
    {tenv : List TypeBinding} (hE : HasTyEnv (pSs P) tenv) :
    ∀ {ctx : List CVar} {bs : List Binding}, CtxOk D O P K C CT M tenv ctx bs →
      EnvT O P (ctxT (pSs P) tenv ctx) bs
  | [], [], _ => envT_nil
  | [], _ :: _, h | _ :: _, [], h => by simp [CtxOk] at h
  | u :: ctx, .Binding x v :: bs, ⟨hx, ⟨_, _, _, hT, _⟩, hr⟩ => by
    subst hx
    have ih := ctxT_ok hO hTW hF hE hr
    unfold ctxT
    split
    · next hk =>
      exact envT_cons ih _ (by rw [erase_erase]; exact tcv_of_has_type hO hTW hF hE hk hT.1)
    · intro y T hy
      obtain ⟨hne, hy⟩ := ibVarTy_filter hy
      simpa [lookup_var, hne] using ih y T hy

/-- The predicate `p` has a Boolean value, where the variables of `ctx` have values of their types. -/
def boolT (R : InputRead) (tenv : List TypeBinding) (ctx : List CVar) (p : Expr) : Bool :=
  tenvOk R.sorts 32 tenv && hasTyFieldsB R.program &&
    match typeU R 32 (tenvT tenv) (ctxT R.sorts tenv ctx) p with
    | some .BooleanType => true
    | _ => false

theorem boolT_ok [FunTyping] {M : SmtModel} {C : Codes} {CT : DCodes} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O)
    {D : List Data} {K : CMap} {tenv : List TypeBinding} {ctx : List CVar}
    {bs : List Binding} {p : Expr} (h : boolT R tenv ctx p = true)
    (hc : CtxOk D O R.program K C CT M tenv ctx bs) :
    ∃ b, Evs O R.program (.Env tenv bs) p (.BoolV b) := by
  simp only [boolT, Bool.and_eq_true] at h
  obtain ⟨⟨hE, hF⟩, h⟩ := h
  split at h
  · next hT =>
    obtain ⟨v, ⟨m, hm⟩, hv, -⟩ := typeU_ok hO hTW hit 32 (tyAgree_tenvT tenv) hT
      (ctxT_ok hO hTW (hasTyFieldsB_ok hF) (tenvOk_sound 32 hE) hc)
    cases hv; rename_i hb
    cases v <;> simp [baseV] at hb
    exact ⟨_, m, Inox.Complete.feval_of_eval hO hRsp hTW hm⟩
  · cases h

end

/-- The checks don't read the interpretations. -/
theorem typeU_interps (R : InputRead) (is : List Interpretation) (n : Nat) :
    typeU { R with interps := is } n = typeU R n := by
  have hV : typeV { R with interps := is } = typeV R := rfl
  have hu : unintTy { R with interps := is } = unintTy R := rfl
  induction n with
  | zero => funext σ Γ e; rfl
  | succ n ih => funext σ Γ e; simp only [typeU, ih, hV, hu]

theorem boolT_interps (R : InputRead) (is : List Interpretation) :
    boolT { R with interps := is } = boolT R := by
  funext tenv ctx p
  simp only [boolT, typeU_interps]
  rfl

end Inox.Joined
