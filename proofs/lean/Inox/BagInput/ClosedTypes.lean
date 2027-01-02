/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypeOfSubst
public import Inox.BagInput.GenericCopies
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Types of expressions without type parameters

An expression whose annotations have no type parameters and that assumes no proposition (`noTPE`), typed in a context
of types without type parameters, has a type without type parameters (`type_of_noTP_closed`), in a program whose
functions and constructors mention only their own type parameters (`TypeOfSubst.closedCheck`) and whose
interpretations mention none (`InterpsNoTPs`): the substitution of any type parameter keeps its type
(`TypeOfSubst.type_of_rel_gen`), which then mentions none (`noTP_of_fix`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded

/-! ## Erasures -/

theorem noTPs_append_of : ∀ {ts us : List Ty}, noTPs ts = true → noTPs us = true → noTPs (append_types ts us) = true
  | [], _, _, h => h
  | t :: ts, us, h1, h2 => by
    simp only [noTPs, Bool.and_eq_true] at h1
    simp only [append_types, noTPs, Bool.and_eq_true]
    exact ⟨h1.1, noTPs_append_of h1.2 h2⟩

mutual
theorem noTP_erase_of : ∀ {t : Ty}, noTP t = true → noTP (erase t) = true
  | .TupleType ts, h | .ADTType _ ts, h => by simp only [noTP] at h; simp only [erase, noTP]; exact noTPs_erase_of h
  | .SetType t, h | .BagType t, h => by simp only [noTP] at h; simp only [erase, noTP]; exact noTP_erase_of h
  | .RefinementType _ t _, h => by simp only [noTP] at h; simp only [erase]; exact noTP_erase_of h
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTP_erase_of h.1, noTP_erase_of h.2, Bool.and_self]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTPs_erase_of h.1, noTP_erase_of h.2, Bool.and_self]
  | .PiType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP, noTPs_eraseP_of h.1, noTP_erase_of h.2, Bool.and_self]
  | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [erase, noTP]
    exact noTPs_append_of (noTPs_eraseP_of h.1) (by simp [noTPs, noTP_erase_of h.2])
  | .TypeParameter _, h => by simp [noTP] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem noTPs_erase_of : ∀ {ts : List Ty}, noTPs ts = true → noTPs (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [erase_all, noTPs, noTP_erase_of h.1, noTPs_erase_of h.2, Bool.and_self]
theorem noTPs_eraseP_of : ∀ {ps : List Param}, noTPPs ps = true → noTPs (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [erase_params, noTPs, noTP_erase_of h.1, noTPs_eraseP_of h.2, Bool.and_self]
end

mutual
theorem freeTP_of_noTP : ∀ {t : Ty}, noTP t = true → freeTP t = false
  | .TypeParameter _, h => by simp [noTP] at h
  | .TupleType ts, h | .ADTType _ ts, h => by simp only [noTP] at h; simp only [freeTP]; exact freeTPs_of_noTPs h
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [noTP] at h; simp only [freeTP]; exact freeTP_of_noTP h
  | .MapType k v, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [freeTP, freeTP_of_noTP h.1, freeTP_of_noTP h.2, Bool.or_self]
  | .FunctionType ts t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [freeTP, freeTPs_of_noTPs h.1, freeTP_of_noTP h.2, Bool.or_self]
  | .PiType ps t, h | .SigmaType ps t, h => by
    simp only [noTP, Bool.and_eq_true] at h
    simp only [freeTP, freeTPP_of_noTPPs h.1, freeTP_of_noTP h.2, Bool.or_self]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem freeTPs_of_noTPs : ∀ {ts : List Ty}, noTPs ts = true → freeTPs ts = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true] at h
    simp only [freeTPs, freeTP_of_noTP h.1, freeTPs_of_noTPs h.2, Bool.or_self]
theorem freeTPP_of_noTPPs : ∀ {ps : List Param}, noTPPs ps = true → freeTPP ps = false
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [noTPPs, Bool.and_eq_true] at h
    simp only [freeTPP, freeTP_of_noTP h.1, freeTPP_of_noTPPs h.2, Bool.or_self]
end

/-! ## Monotonicity of `anyE` -/

theorem bf {α : Type} {f f' : α → Bool} (h : ∀ x, f' x = true → f x = true) (x : α) :
    f x = false → f' x = false := by
  intro hx
  cases h' : f' x
  · rfl
  · rw [h x h'] at hx; cases hx

section Imp
variable {p p' : Expr → Bool} {q q' : Ty → Bool}

mutual
/-- `anyE` is monotone in both of its predicates. -/
theorem anyE_imp (hp : ∀ e, p' e = true → p e = true) (hq : ∀ t, q' t = true → q t = true) :
    ∀ e : Expr, anyE p q e = false → anyE p' q' e = false
  | .Assume a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Assume a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Variable x0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Variable x0)
    simp_all
  | .Let x0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Let x0 a1 a2)
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .Application a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Application a0 a1)
    have := anyE_imp hp hq a0
    have := anyL_imp hp hq a1
    simp_all
  | .Lambda a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Lambda a0 a1)
    have := anyE_imp hp hq a1
    have := TypeOfSubst.any_mono hq (param_types a0)
    simp_all
  | .Forall a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Forall a0 a1)
    have := anyE_imp hp hq a1
    have := TypeOfSubst.any_mono hq (param_types a0)
    simp_all
  | .UninterpretedCall x0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.UninterpretedCall x0 a1 a2)
    have := anyL_imp hp hq a2
    have := TypeOfSubst.any_mono hq a1
    simp_all
  | .Error, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Error)
    simp_all
  | .FunctionInvocation x0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FunctionInvocation x0 a1 a2)
    have := anyL_imp hp hq a2
    have := TypeOfSubst.any_mono hq a1
    simp_all
  | .IfExpr a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.IfExpr a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .CharLiteral x0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.CharLiteral x0)
    simp_all
  | .BVLiteral x0 x1 x2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVLiteral x0 x1 x2)
    simp_all
  | .IntegerLiteral x0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.IntegerLiteral x0)
    simp_all
  | .FractionLiteral x0 x1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FractionLiteral x0 x1)
    simp_all
  | .FPLiteral x0 x1 x2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPLiteral x0 x1 x2)
    simp_all
  | .BooleanLiteral x0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BooleanLiteral x0)
    simp_all
  | .StringLiteral x0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.StringLiteral x0)
    simp_all
  | .UnitLiteral, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.UnitLiteral)
    simp_all
  | .RoundNearestTiesToEven, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.RoundNearestTiesToEven)
    simp_all
  | .RoundNearestTiesToAway, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.RoundNearestTiesToAway)
    simp_all
  | .RoundTowardPositive, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.RoundTowardPositive)
    simp_all
  | .RoundTowardNegative, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.RoundTowardNegative)
    simp_all
  | .RoundTowardZero, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.RoundTowardZero)
    simp_all
  | .ADT x0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.ADT x0 a1 a2)
    have := anyL_imp hp hq a2
    have := TypeOfSubst.any_mono hq a1
    simp_all
  | .IsConstructor a0 x1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.IsConstructor a0 x1)
    have := anyE_imp hp hq a0
    simp_all
  | .ADTSelector a0 x1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.ADTSelector a0 x1)
    have := anyE_imp hp hq a0
    simp_all
  | .Equals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Equals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .And a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.And a0)
    have := anyL_imp hp hq a0
    simp_all
  | .Or a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Or a0)
    have := anyL_imp hp hq a0
    simp_all
  | .Implies a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Implies a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Not a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Not a0)
    have := anyE_imp hp hq a0
    simp_all
  | .StringConcat a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.StringConcat a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .SubString a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.SubString a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .StringLength a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.StringLength a0)
    have := anyE_imp hp hq a0
    simp_all
  | .Plus a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Plus a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Minus a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Minus a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .UMinus a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.UMinus a0)
    have := anyE_imp hp hq a0
    simp_all
  | .Times a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Times a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Division a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Division a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Remainder a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Remainder a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Modulo a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Modulo a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .LessThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.LessThan a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .GreaterThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.GreaterThan a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .LessEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.LessEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .GreaterEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.GreaterEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVNot a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVNot a0)
    have := anyE_imp hp hq a0
    simp_all
  | .BVAnd a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVAnd a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVOr a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVOr a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVXor a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVXor a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVShiftLeft a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVShiftLeft a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVAShiftRight a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVAShiftRight a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVLShiftRight a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVLShiftRight a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BVNarrowingCast a0 x1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVNarrowingCast a0 x1)
    have := anyE_imp hp hq a0
    simp_all
  | .BVWideningCast a0 x1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVWideningCast a0 x1)
    have := anyE_imp hp hq a0
    simp_all
  | .BVUnsignedToSigned a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVUnsignedToSigned a0)
    have := anyE_imp hp hq a0
    simp_all
  | .BVSignedToUnsigned a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVSignedToUnsigned a0)
    have := anyE_imp hp hq a0
    simp_all
  | .BVToInt a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BVToInt a0)
    have := anyE_imp hp hq a0
    simp_all
  | .IntToBV x0 x1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.IntToBV x0 x1 a2)
    have := anyE_imp hp hq a2
    simp_all
  | .FPEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPAdd a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPAdd a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .FPSub a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPSub a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .FPUMinus a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPUMinus a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPFMA a0 a1 a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPFMA a0 a1 a2 a3)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    have := anyE_imp hp hq a3
    simp_all
  | .FPMul a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPMul a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .FPDiv a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPDiv a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .FPAbs a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPAbs a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPMax a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPMax a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPMin a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPMin a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPRound a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPRound a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .Sqrt a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Sqrt a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPCast x0 x1 a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPCast x0 x1 a2 a3)
    have := anyE_imp hp hq a2
    have := anyE_imp hp hq a3
    simp_all
  | .FPFromBinary x0 x1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPFromBinary x0 x1 a2)
    have := anyE_imp hp hq a2
    simp_all
  | .FPToBV x0 x1 a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPToBV x0 x1 a2 a3)
    have := anyE_imp hp hq a2
    have := anyE_imp hp hq a3
    simp_all
  | .FPToReal a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPToReal a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPLessThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPLessThan a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPGreaterThan a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPGreaterThan a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPLessEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPLessEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPGreaterEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPGreaterEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FPIsZero a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsZero a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPIsInfinite a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsInfinite a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPIsNaN a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsNaN a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPIsNegative a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsNegative a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPIsPositive a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsPositive a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPIsNormal a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsNormal a0)
    have := anyE_imp hp hq a0
    simp_all
  | .FPIsSubnormal a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FPIsSubnormal a0)
    have := anyE_imp hp hq a0
    simp_all
  | .Tuple a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.Tuple a0)
    have := anyL_imp hp hq a0
    simp_all
  | .TupleSelect a0 x1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.TupleSelect a0 x1)
    have := anyE_imp hp hq a0
    simp_all
  | .FiniteSet a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FiniteSet a0 a1)
    have := anyL_imp hp hq a0
    have := bf hq a1
    simp_all
  | .SetAdd a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.SetAdd a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .ElementOfSet a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.ElementOfSet a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .SubsetOf a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.SubsetOf a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .SetIntersection a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.SetIntersection a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .SetUnion a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.SetUnion a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .SetDifference a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.SetDifference a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FiniteBag a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FiniteBag a0 a1)
    have := anyPairs_imp hp hq a0
    have := bf hq a1
    simp_all
  | .BagAdd a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BagAdd a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .MultiplicityInBag a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.MultiplicityInBag a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BagIntersection a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BagIntersection a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BagUnion a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BagUnion a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .BagDifference a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.BagDifference a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .FiniteMap a0 a1 a2 a3, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.FiniteMap a0 a1 a2 a3)
    have := anyE_imp hp hq a1
    have := anyPairs_imp hp hq a0
    have := bf hq a2
    have := bf hq a3
    simp_all
  | .MapApply a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.MapApply a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .MapUpdated a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.MapUpdated a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .MapMerge a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.MapMerge a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .PropAnd a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropAnd a0)
    have := anyL_imp hp hq a0
    simp_all
  | .PropOr a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropOr a0)
    have := anyL_imp hp hq a0
    simp_all
  | .PropImplies a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropImplies a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .PropNot a0, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropNot a0)
    have := anyE_imp hp hq a0
    simp_all
  | .PropEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .PropIf a0 a1 a2, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropIf a0 a1 a2)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    have := anyE_imp hp hq a2
    simp_all
  | .PropAssume a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.PropAssume a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .ExtEquals a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.ExtEquals a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .ExtElementOfSet a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.ExtElementOfSet a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all
  | .ExtSubsetOf a0 a1, h => by
    simp only [anyE, Bool.or_eq_false_iff] at h ⊢
    have := bf hp (.ExtSubsetOf a0 a1)
    have := anyE_imp hp hq a0
    have := anyE_imp hp hq a1
    simp_all

theorem anyL_imp (hp : ∀ e, p' e = true → p e = true) (hq : ∀ t, q' t = true → q t = true) :
    ∀ es : List Expr, anyL p q es = false → anyL p' q' es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [anyL, Bool.or_eq_false_iff] at h ⊢
    exact ⟨anyE_imp hp hq e h.1, anyL_imp hp hq es h.2⟩
theorem anyPairs_imp (hp : ∀ e, p' e = true → p e = true) (hq : ∀ t, q' t = true → q t = true) :
    ∀ es : List ExprPair, anyPairs p q es = false → anyPairs p' q' es = false
  | [], _ => rfl
  | .ExprPair a b :: es, h => by
    simp only [anyPairs, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨anyE_imp hp hq a h.1.1, anyE_imp hp hq b h.1.2⟩, anyPairs_imp hp hq es h.2⟩
end

end Imp

/-! ## Types that every substitution of a type parameter keeps -/

theorem erase_ne_ref : ∀ (t : Ty) (x : Id) (u : Ty) (p : Expr), erase t ≠ .RefinementType x u p
  | .RefinementType _ v _, x, u, p => by rw [erase]; exact erase_ne_ref v x u p
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PropType, _, _, _ | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [erase]

/-- The substitution of the type parameter `a` by the integers. -/
abbrev intSub (a : Id) : List Param := [.Param a .IntegerType]

mutual
/-- **A type that the substitution of every type parameter keeps has no type parameters.** -/
theorem noTP_of_fix : ∀ t : Ty, (∀ a, TypeOfSubst.sty (intSub a) t = t) → noTP t = true
  | .TypeParameter b, h => by
    have := h b
    simp [TypeOfSubst.sty, subst_type, ctx_type] at this
  | .TupleType ts, h => by
    simp only [noTP]
    refine noTPs_of_fix ts fun a => ?_
    have := h a
    simp only [TypeOfSubst.sty, subst_type, erase, TypeOfSubst.erase_all_substs] at this
    exact Ty.TupleType.inj this
  | .ADTType s ts, h => by
    simp only [noTP]
    refine noTPs_of_fix ts fun a => ?_
    have := h a
    simp only [TypeOfSubst.sty, subst_type, erase, TypeOfSubst.erase_all_substs] at this
    exact (Ty.ADTType.inj this).2
  | .SetType u, h => by
    simp only [noTP]
    exact noTP_of_fix u fun a => Ty.SetType.inj (h a)
  | .BagType u, h => by
    simp only [noTP]
    exact noTP_of_fix u fun a => Ty.BagType.inj (h a)
  | .MapType u w, h => by
    simp only [noTP, Bool.and_eq_true]
    exact ⟨noTP_of_fix u fun a => (Ty.MapType.inj (h a)).1, noTP_of_fix w fun a => (Ty.MapType.inj (h a)).2⟩
  | .FunctionType ts u, h => by
    simp only [noTP, Bool.and_eq_true]
    have h' : ∀ a, (ts.map (TypeOfSubst.sty (intSub a))) = ts ∧ TypeOfSubst.sty (intSub a) u = u := fun a => by
      have := h a
      simp only [TypeOfSubst.sty, subst_type, erase, TypeOfSubst.erase_all_substs] at this
      exact Ty.FunctionType.inj this
    exact ⟨noTPs_of_fix ts fun a => (h' a).1, noTP_of_fix u fun a => (h' a).2⟩
  | .RefinementType x u p, h => by
    have := h x
    simp only [TypeOfSubst.sty, subst_type] at this
    exact absurd this (erase_ne_ref _ x u p)
  | .PiType ps u, h => by
    have := h default
    simp [TypeOfSubst.sty, subst_type, erase] at this
  | .SigmaType ps u, h => by
    have := h default
    simp [TypeOfSubst.sty, subst_type, erase] at this
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem noTPs_of_fix : ∀ ts : List Ty, (∀ a, ts.map (TypeOfSubst.sty (intSub a)) = ts) → noTPs ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noTPs, Bool.and_eq_true]
    exact ⟨noTP_of_fix t fun a => (List.cons.inj (h a)).1, noTPs_of_fix ts fun a => (List.cons.inj (h a)).2⟩
end

/-! ## Interpretations without type parameters -/

/-- The interpretations mention no type parameters: neither in their keys, nor in the types of their parameters and
results. -/
def InterpsNoTPs (is : List Interpretation) : Prop :=
  ∀ f us qs pts r b, Interpretation.Interpretation f us qs pts r b ∈ is →
    noTPs us = true ∧ noTPs pts = true ∧ noTP r = true

/-- Instances of uninterpreted functions at interpretations without type parameters relate at any substitution: their
keys have no type parameters, so the substitution finds the same instance, whose types have none. -/
theorem interpRel_of_ground {P : Program} {gt : List Inst} (σ : List Param) (hi : TypeOfSubst.InterpOk P gt)
    (hg : InterpsNoTPs (TypeOfSubst.progIs P)) : TypeOfSubst.InterpRel σ gt gt := by
  intro f K g0 g1 us ts us0 ts0 u u0 hf hf0
  obtain ⟨us', ts', u', he, hm, hk⟩ := TypeOfSubst.find_interp_spec hf
  cases he
  obtain ⟨g, us2, ps, pts, r, body, hl, e1, e2⟩ := hi _ _ _ _ hm
  obtain ⟨-, hkey, hmem⟩ := Inox.Bags.lookup_interpretation_ok hl
  obtain ⟨hus, hpts, hr⟩ := hg _ _ _ _ _ _ hmem
  have hK : K.map (TypeOfSubst.sty σ) = K := by
    rw [TypeOfSubst.map_sty_ground (fun t ht => ?_), ← hk, erase_all_erase_all]
    rw [← hk, hkey] at ht
    exact noTPs_mem hus t ht
  rw [hK, hf] at hf0
  simp only [Option.some.injEq, Inst.Interp.injEq] at hf0
  obtain ⟨-, -, rfl, rfl⟩ := hf0
  constructor
  · rw [← TypeOfSubst.map_sty_erase_all σ ts, e1, TypeOfSubst.map_sty_erase_all σ pts,
      TypeOfSubst.map_sty_ground (noTPs_mem hpts)]
  · rw [← TypeOfSubst.sty_erase σ u, e2, TypeOfSubst.sty_erase, TypeOfSubst.sty_noTP hr]

/-! ## Types without type parameters -/

theorem annQ_of_noTP {σ s : List Param} {t : Ty} (h : noTP t = true) : TypeOfSubst.annQ σ s s t = false := by
  simp only [TypeOfSubst.annQ, Bool.not_eq_false', decide_eq_true_eq]
  show erase (subst_type s t) = TypeOfSubst.sty σ (subst_type s t)
  rw [subst_type_noTP s [] t h, TypeOfSubst.sty_nil, TypeOfSubst.sty_noTP h]
  exact TypeOfSubst.sty_noTP (σ := []) h

/-- **The type of an expression without type parameters**, in a context without type parameters, in a closed program
whose interpretations have no type parameters, has no type parameters. -/
theorem type_of_noTP_closed {P : Program} {gt : List Inst} {s ctx : List Param} {e : Expr} {T : Ty}
    (hcl : TypeOfSubst.closedCheck P = true) (hok : instances_ok P gt gt = true)
    (hg : InterpsNoTPs (TypeOfSubst.progIs P)) (he : noTPE e = true)
    (hctx : ∀ x t, ctx_type ctx x = some t → noTP t = true) (h : type_of P gt s ctx e = some T) :
    noTP T = true := by
  have he' : anyE isAsmE (fun t => !noTP t) e = false := by simpa only [noTPE, Bool.not_eq_true'] using he
  refine noTP_of_fix T fun a => ?_
  have hann : anyE (fun _ => false) (TypeOfSubst.annQ (intSub a) s s) e = false :=
    anyE_imp (fun _ h => by cases h) (fun t ht => by
      cases hn : noTP t
      · rfl
      · rw [annQ_of_noTP hn] at ht; cases ht) e he'
  have hctx' : TypeOfSubst.CtxRel (intSub a) ctx ctx := fun x => by
    cases hx : ctx_type ctx x with
    | none => rfl
    | some t => simp only [Option.map_some, TypeOfSubst.sty_noTP (hctx x t hx)]
  exact ((TypeOfSubst.type_of_rel_gen (TypeOfSubst.sigOk_of hok) (TypeOfSubst.arity_of_ok hok)
    (TypeOfSubst.sigOk_of hok) hcl (interpRel_of_ground _ (TypeOfSubst.interpOk_of hok) hg) hann hctx' h h).1).symm

end Inox.BagInput
