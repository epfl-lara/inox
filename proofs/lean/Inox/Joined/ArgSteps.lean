/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameUpto
public import Inox.Joined.TypedEval
public import Inox.Local
public import Inox.MonoAll
public import Inox.Quant
public import Inox.Scoped
public import Inox.EncodedBack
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
# Operations and their operands

What the proofs about steps at any position of a term (`SimStep.lean`) and about terms that always
have a value (`AlwaysValued.lean`) use of evaluation: that it is monotone in the fuel, also for
oracles with other answers (`EvalOk`), and the operations by the number of their operands (`Op1`,
`Op2`, `Op3`), as operations of a list of operands (`ofOp1`, ..., `ofApp`, `ofMap`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

section
variable {O : Oracle} {P : Program}

/-- What the steps ask of the oracle, which any answers to the questions of a sound one keep
(`evalOk_withAnswers`): the equality of values, and evaluation that is monotone in the fuel. -/
structure EvalOk (O : Oracle) (P : Program) : Prop where
  rest : O.SoundRest
  eval : ∀ {n m : Int}, n ≤ m → ∀ e env, Le (eval O P true n env e) (eval O P true m env e)
  apply : ∀ {n m : Int}, n ≤ m → ∀ f vs, Le (apply O P true n f vs) (apply O P true m f vs)
  call : CallMono O P

theorem evalOk_of_sound (hO : O.Sound) : EvalOk O P where
  rest := hO.toSoundRest
  eval h e env := eval_mono_all hO h e env
  apply h f vs := Inox.Bridge.apply_mono_all hO h f vs
  call := callMono_of_sound hO

theorem evalOk_withAnswers (hO : O.Sound) (qa : Question → Bool) : EvalOk (O.withAnswers qa) P where
  rest := Oracle.soundRest_withAnswers hO.toSoundRest qa
  eval h e env := by rw [← Inox.QEquiv.eval_with_eq]; exact Inox.BridgeWith.eval_mono_all hO h e env
  apply h f vs := by rw [← Inox.QEquiv.apply_with_eq]; exact Inox.BridgeWith.apply_mono_all hO h f vs
  call := callMono_withAnswers hO qa

theorem eval_le (hO : EvalOk O P) {m k : Int} {env : Env} {e : Expr} {v : Value} (hm : m ≤ k)
    (h : eval O P true m env e = .Ok v) : eval O P true k env e = .Ok v :=
  (hO.eval hm e env).ok h

theorem list_le (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {xs : List Value} (h : eval_list O P true m env es = .Ok xs) :
    eval_list O P true k env es = .Ok xs :=
  (le_list fun a _ => hO.eval hm a env).ok h

theorem param_ids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => by simp [param_ids]
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

theorem append_env_list : ∀ bs vars : List Binding, append_env bs vars = bs ++ vars
  | [], _ => by rw [append_env]; rfl
  | b :: bs, vars => by rw [append_env, append_env_list bs vars]; rfl

/-- The types that a closure asks Inox for of its arguments. -/
abbrev askedTys (O : Oracle) (tys : List TypeBinding) (ps : List Param) : List Ty :=
  erase_all (O.resolve_all tys (param_types ps))

end

/-! ## The operations that evaluate their operands first -/

/-- Operations of one operand. -/
inductive Op1 : (Expr → Expr) → Prop where
  | UMinus : Op1 .UMinus
  | BVNot : Op1 .BVNot
  | BVUnsignedToSigned : Op1 .BVUnsignedToSigned
  | BVSignedToUnsigned : Op1 .BVSignedToUnsigned
  | BVToInt : Op1 .BVToInt
  | FPUMinus : Op1 .FPUMinus
  | FPAbs : Op1 .FPAbs
  | FPToReal : Op1 .FPToReal
  | FPIsZero : Op1 .FPIsZero
  | FPIsInfinite : Op1 .FPIsInfinite
  | FPIsNaN : Op1 .FPIsNaN
  | FPIsNegative : Op1 .FPIsNegative
  | FPIsPositive : Op1 .FPIsPositive
  | FPIsNormal : Op1 .FPIsNormal
  | FPIsSubnormal : Op1 .FPIsSubnormal
  | StringLength : Op1 .StringLength
  | Not : Op1 .Not
  | IsConstructor (c : Id) : Op1 (.IsConstructor · c)
  | ADTSelector (f : Id) : Op1 (.ADTSelector · f)
  | TupleSelect (i : Int) : Op1 (.TupleSelect · i)
  | BVNarrowingCast (w : Int) : Op1 (.BVNarrowingCast · w)
  | BVWideningCast (w : Int) : Op1 (.BVWideningCast · w)
  | IntToBV (w : Int) (s : Bool) : Op1 (.IntToBV w s)
  | FPFromBinary (e s : Int) : Op1 (.FPFromBinary e s)

/-- Operations of two operands. -/
inductive Op2 : (Expr → Expr → Expr) → Prop where
  | Equals : Op2 .Equals
  | StringConcat : Op2 .StringConcat
  | Plus : Op2 .Plus
  | Minus : Op2 .Minus
  | Times : Op2 .Times
  | Division : Op2 .Division
  | Remainder : Op2 .Remainder
  | Modulo : Op2 .Modulo
  | LessThan : Op2 .LessThan
  | GreaterThan : Op2 .GreaterThan
  | LessEquals : Op2 .LessEquals
  | GreaterEquals : Op2 .GreaterEquals
  | BVAnd : Op2 .BVAnd
  | BVOr : Op2 .BVOr
  | BVXor : Op2 .BVXor
  | BVShiftLeft : Op2 .BVShiftLeft
  | BVAShiftRight : Op2 .BVAShiftRight
  | BVLShiftRight : Op2 .BVLShiftRight
  | FPEquals : Op2 .FPEquals
  | FPMax : Op2 .FPMax
  | FPMin : Op2 .FPMin
  | FPRound : Op2 .FPRound
  | Sqrt : Op2 .Sqrt
  | FPLessThan : Op2 .FPLessThan
  | FPGreaterThan : Op2 .FPGreaterThan
  | FPLessEquals : Op2 .FPLessEquals
  | FPGreaterEquals : Op2 .FPGreaterEquals
  | SetAdd : Op2 .SetAdd
  | ElementOfSet : Op2 .ElementOfSet
  | SubsetOf : Op2 .SubsetOf
  | SetIntersection : Op2 .SetIntersection
  | SetUnion : Op2 .SetUnion
  | SetDifference : Op2 .SetDifference
  | BagAdd : Op2 .BagAdd
  | MultiplicityInBag : Op2 .MultiplicityInBag
  | BagIntersection : Op2 .BagIntersection
  | BagUnion : Op2 .BagUnion
  | BagDifference : Op2 .BagDifference
  | MapApply : Op2 .MapApply
  | FPCast (e s : Int) : Op2 (.FPCast e s)
  | FPToBV (w : Int) (s : Bool) : Op2 (.FPToBV w s)

/-- Operations of three operands. -/
inductive Op3 : (Expr → Expr → Expr → Expr) → Prop where
  | SubString : Op3 .SubString
  | FPAdd : Op3 .FPAdd
  | FPSub : Op3 .FPSub
  | FPMul : Op3 .FPMul
  | FPDiv : Op3 .FPDiv
  | MapUpdated : Op3 .MapUpdated
  | MapMerge : Op3 .MapMerge

/-- An operation of one operand, of a list. -/
def ofOp1 (c : Expr → Expr) : List Expr → Expr
  | [a] => c a
  | _ => .Error

/-- An operation of two operands, of a list. -/
def ofOp2 (c : Expr → Expr → Expr) : List Expr → Expr
  | [a, b] => c a b
  | _ => .Error

/-- An operation of three operands, of a list. -/
def ofOp3 (c : Expr → Expr → Expr → Expr) : List Expr → Expr
  | [a, b, d] => c a b d
  | _ => .Error

/-- An operation of four operands, of a list. -/
def ofOp4 (c : Expr → Expr → Expr → Expr → Expr) : List Expr → Expr
  | [a, b, d, e] => c a b d e
  | _ => .Error

/-- An application, of its function and its arguments. -/
def ofApp : List Expr → Expr
  | f :: es => .Application f es
  | _ => .Error

section
variable {O : Oracle} {P : Program}

theorem evals_cons {n : Int} {E : Env} {e : Expr} {es : List Expr} {vs : List Value} :
    eval_list O P true n E (e :: es) = .Ok vs ↔
      ∃ x xs, eval O P true n E e = .Ok x ∧ eval_list O P true n E es = .Ok xs ∧ vs = x :: xs := by
  rw [eval_list]
  cases eval O P true n E e <;> simp
  cases eval_list O P true n E es <;> simp [eq_comm]

end

/-- The entries of a bag or a map, of a list of their parts. -/
def pairsOf : List Expr → List ExprPair
  | a :: b :: es => .ExprPair a b :: pairsOf es
  | _ => []

/-- A map, of its default and the parts of its entries. -/
def ofMap (K V : Ty) : List Expr → Expr
  | d :: es => .FiniteMap (pairsOf es) d K V
  | _ => .Error

theorem length_pairs {k : Nat} {es : List Expr} (h : es.length = 2 * (k + 1)) :
    ∃ a b l, es = a :: b :: l ∧ l.length = 2 * k := by
  match es, h with
  | a :: b :: l, h => exact ⟨a, b, l, rfl, by simp only [List.length_cons] at h; omega⟩
  | [_], h => simp only [List.length_cons, List.length_nil] at h; omega
  | [], h => simp only [List.length_nil] at h; omega

end Inox.Joined
