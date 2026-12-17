/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BehCases

/-!
# Evaluation keeps Howe's closure, at every fuel

The cases of `BehCases` and `BehManual`, put together by induction on the size of the expression
(`hv_step`), then on the fuel (`hv_eval`).
-/

namespace Inox.Joined
open Inox.Semantics

set_option hygiene false in
macro "hv_fill" : tactic => `(tactic| first
  | assumption
  | exact IH _ (by omega)
  | exact fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact fun k c hm => ⟨IH k (by have := Inox.Equivalent.pair_size_left hm; omega),
      IH c (by have := Inox.Equivalent.pair_size_left hm; omega)⟩
  | exact fun vs' ws' h => ih _ (by omega) tys vs' ws' h)

variable {O : Oracle} {P : Program}

theorem hv_step_s {gd : Bool} (hO : O.Sound) {n : Int} (hR : HRespN O P n)
    (hpred : 0 < n → HvEval O P gd (n - 1)) :
    ∀ s, ∀ e : Expr, sizeOf e < s → ∀ tys vs ws, HE O P vs ws →
      EvH O P gd n (.Env tys vs) (.Env tys ws) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs tys vs ws hE
    have IH : ∀ a, sizeOf a < s → EvH O P gd n (.Env tys vs) (.Env tys ws) a :=
      fun a ha => ih a ha tys vs ws hE
    cases e <;> (try simp at hs)
    case Assume => apply hv_case_Assume <;> hv_fill
    case Variable => apply hv_case_Variable <;> hv_fill
    case Let => apply hv_case_Let <;> hv_fill
    case Application => apply hv_case_Application <;> hv_fill
    case Lambda => apply hv_case_Lambda <;> hv_fill
    case Forall => apply hv_case_Forall <;> hv_fill
    case UninterpretedCall => apply hv_case_UninterpretedCall <;> hv_fill
    case Error => apply hv_case_Error <;> hv_fill
    case FunctionInvocation => apply hv_case_FunctionInvocation <;> hv_fill
    case IfExpr => apply hv_case_IfExpr <;> hv_fill
    case CharLiteral => apply hv_case_CharLiteral <;> hv_fill
    case BVLiteral => apply hv_case_BVLiteral <;> hv_fill
    case IntegerLiteral => apply hv_case_IntegerLiteral <;> hv_fill
    case FractionLiteral => apply hv_case_FractionLiteral <;> hv_fill
    case FPLiteral => apply hv_case_FPLiteral <;> hv_fill
    case BooleanLiteral => apply hv_case_BooleanLiteral <;> hv_fill
    case StringLiteral => apply hv_case_StringLiteral <;> hv_fill
    case UnitLiteral => apply hv_case_UnitLiteral <;> hv_fill
    case RoundNearestTiesToEven => apply hv_case_RoundNearestTiesToEven <;> hv_fill
    case RoundNearestTiesToAway => apply hv_case_RoundNearestTiesToAway <;> hv_fill
    case RoundTowardPositive => apply hv_case_RoundTowardPositive <;> hv_fill
    case RoundTowardNegative => apply hv_case_RoundTowardNegative <;> hv_fill
    case RoundTowardZero => apply hv_case_RoundTowardZero <;> hv_fill
    case ADT => apply hv_case_ADT <;> hv_fill
    case IsConstructor => apply hv_case_IsConstructor <;> hv_fill
    case ADTSelector => apply hv_case_ADTSelector <;> hv_fill
    case Equals => apply hv_case_Equals <;> hv_fill
    case And => apply hv_case_And <;> hv_fill
    case Or => apply hv_case_Or <;> hv_fill
    case Implies => apply hv_case_Implies <;> hv_fill
    case Not => apply hv_case_Not <;> hv_fill
    case StringConcat => apply hv_case_StringConcat <;> hv_fill
    case SubString => apply hv_case_SubString <;> hv_fill
    case StringLength => apply hv_case_StringLength <;> hv_fill
    case Plus => apply hv_case_Plus <;> hv_fill
    case Minus => apply hv_case_Minus <;> hv_fill
    case UMinus => apply hv_case_UMinus <;> hv_fill
    case Times => apply hv_case_Times <;> hv_fill
    case Division => apply hv_case_Division <;> hv_fill
    case Remainder => apply hv_case_Remainder <;> hv_fill
    case Modulo => apply hv_case_Modulo <;> hv_fill
    case LessThan => apply hv_case_LessThan <;> hv_fill
    case GreaterThan => apply hv_case_GreaterThan <;> hv_fill
    case LessEquals => apply hv_case_LessEquals <;> hv_fill
    case GreaterEquals => apply hv_case_GreaterEquals <;> hv_fill
    case BVNot => apply hv_case_BVNot <;> hv_fill
    case BVAnd => apply hv_case_BVAnd <;> hv_fill
    case BVOr => apply hv_case_BVOr <;> hv_fill
    case BVXor => apply hv_case_BVXor <;> hv_fill
    case BVShiftLeft => apply hv_case_BVShiftLeft <;> hv_fill
    case BVAShiftRight => apply hv_case_BVAShiftRight <;> hv_fill
    case BVLShiftRight => apply hv_case_BVLShiftRight <;> hv_fill
    case BVNarrowingCast => apply hv_case_BVNarrowingCast <;> hv_fill
    case BVWideningCast => apply hv_case_BVWideningCast <;> hv_fill
    case BVUnsignedToSigned => apply hv_case_BVUnsignedToSigned <;> hv_fill
    case BVSignedToUnsigned => apply hv_case_BVSignedToUnsigned <;> hv_fill
    case BVToInt => apply hv_case_BVToInt <;> hv_fill
    case IntToBV => apply hv_case_IntToBV <;> hv_fill
    case FPEquals => apply hv_case_FPEquals <;> hv_fill
    case FPAdd => apply hv_case_FPAdd <;> hv_fill
    case FPSub => apply hv_case_FPSub <;> hv_fill
    case FPUMinus => apply hv_case_FPUMinus <;> hv_fill
    case FPFMA => apply hv_case_FPFMA <;> hv_fill
    case FPMul => apply hv_case_FPMul <;> hv_fill
    case FPDiv => apply hv_case_FPDiv <;> hv_fill
    case FPAbs => apply hv_case_FPAbs <;> hv_fill
    case FPMax => apply hv_case_FPMax <;> hv_fill
    case FPMin => apply hv_case_FPMin <;> hv_fill
    case FPRound => apply hv_case_FPRound <;> hv_fill
    case Sqrt => apply hv_case_Sqrt <;> hv_fill
    case FPCast => apply hv_case_FPCast <;> hv_fill
    case FPFromBinary => apply hv_case_FPFromBinary <;> hv_fill
    case FPToBV => apply hv_case_FPToBV <;> hv_fill
    case FPToReal => apply hv_case_FPToReal <;> hv_fill
    case FPLessThan => apply hv_case_FPLessThan <;> hv_fill
    case FPGreaterThan => apply hv_case_FPGreaterThan <;> hv_fill
    case FPLessEquals => apply hv_case_FPLessEquals <;> hv_fill
    case FPGreaterEquals => apply hv_case_FPGreaterEquals <;> hv_fill
    case FPIsZero => apply hv_case_FPIsZero <;> hv_fill
    case FPIsInfinite => apply hv_case_FPIsInfinite <;> hv_fill
    case FPIsNaN => apply hv_case_FPIsNaN <;> hv_fill
    case FPIsNegative => apply hv_case_FPIsNegative <;> hv_fill
    case FPIsPositive => apply hv_case_FPIsPositive <;> hv_fill
    case FPIsNormal => apply hv_case_FPIsNormal <;> hv_fill
    case FPIsSubnormal => apply hv_case_FPIsSubnormal <;> hv_fill
    case Tuple => apply hv_case_Tuple <;> hv_fill
    case TupleSelect => apply hv_case_TupleSelect <;> hv_fill
    case FiniteSet => apply hv_case_FiniteSet <;> hv_fill
    case SetAdd => apply hv_case_SetAdd <;> hv_fill
    case ElementOfSet => apply hv_case_ElementOfSet <;> hv_fill
    case SubsetOf => apply hv_case_SubsetOf <;> hv_fill
    case SetIntersection => apply hv_case_SetIntersection <;> hv_fill
    case SetUnion => apply hv_case_SetUnion <;> hv_fill
    case SetDifference => apply hv_case_SetDifference <;> hv_fill
    case FiniteBag => apply hv_case_FiniteBag <;> hv_fill
    case BagAdd => apply hv_case_BagAdd <;> hv_fill
    case MultiplicityInBag => apply hv_case_MultiplicityInBag <;> hv_fill
    case BagIntersection => apply hv_case_BagIntersection <;> hv_fill
    case BagUnion => apply hv_case_BagUnion <;> hv_fill
    case BagDifference => apply hv_case_BagDifference <;> hv_fill
    case FiniteMap => apply hv_case_FiniteMap <;> hv_fill
    case MapApply => apply hv_case_MapApply <;> hv_fill
    case MapUpdated => apply hv_case_MapUpdated <;> hv_fill
    case MapMerge => apply hv_case_MapMerge <;> hv_fill
    case PropAnd => apply hv_case_PropAnd <;> hv_fill
    case PropOr => apply hv_case_PropOr <;> hv_fill
    case PropImplies => apply hv_case_PropImplies <;> hv_fill
    case PropNot => apply hv_case_PropNot <;> hv_fill
    case PropEquals => apply hv_case_PropEquals <;> hv_fill
    case PropIf => apply hv_case_PropIf <;> hv_fill
    case PropAssume => apply hv_case_PropAssume <;> hv_fill
    case ExtEquals => apply hv_case_ExtEquals <;> hv_fill
    case ExtElementOfSet => apply hv_case_ExtElementOfSet <;> hv_fill
    case ExtSubsetOf => apply hv_case_ExtSubsetOf <;> hv_fill

theorem hv_step {gd : Bool} (hO : O.Sound) {n : Int} (hR : HRespN O P n)
    (hpred : 0 < n → HvEval O P gd (n - 1)) : HvEval O P gd n :=
  fun tys vs ws e hE => hv_step_s hO hR hpred _ e (Nat.lt_succ_self _) tys vs ws hE

/-- The oracle answers alike on related values at every fuel at which unguarded evaluation one step
lower keeps Howe's closure (custom equalities of sorts run unguarded). -/
def HResp (O : Oracle) (P : Program) : Prop :=
  ∀ n, (0 < n → HvEval O P false (n - 1)) → HRespN O P n

theorem hv_eval_k (hO : O.Sound) (hR : HResp O P) :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ gd, HvEval O P gd n
  | 0, n, _, _ => hv_step hO (hR n fun h => absurd h (by omega)) fun h => absurd h (by omega)
  | k + 1, n, _, _ =>
    hv_step hO (hR n fun _ => hv_eval_k hO hR k (n - 1) (by omega) false)
      fun _ => hv_eval_k hO hR k (n - 1) (by omega) _

/-- Evaluation keeps Howe's closure: environments related by it give eventually related results,
where the oracle answers alike on related values (`HResp`). -/
theorem hv_eval {gd : Bool} (hO : O.Sound) (hR : HResp O P) (n : Int) : HvEval O P gd n :=
  hv_eval_k hO hR _ n (Nat.le_refl _) gd

/-- Related closures, applied to related arguments, give eventually related results. -/
theorem hv_apply_all {gd : Bool} (hO : O.Sound) (hR : HResp O P) (n : Int) {f g : Value}
    {xs ys : List Value} (hf : HV O P f g) (hl : HL O P xs ys) :
    ER2 (HV O P) (apply O P gd n f xs) (fun m => apply O P gd m g ys) :=
  hv_apply hO (fun _ => hv_eval hO hR (n - 1)) hf hl

end Inox.Joined
