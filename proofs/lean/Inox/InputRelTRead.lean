/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTTr
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelTr
import all Inox.InputRelEval
import all Inox.InputRelTruth
import all Inox.InputRelTTr
import all Inox.InputNormEval
import all Inox.InputNormTruth
import all Inox.InputEval
import all Inox.InputPrint

@[expose] public section

/-!
# The truth of the read-back form of a proposition, up to the relation of values

`InputNormTruth` for `TTrR`: a proposition that meets the conditions (`TruthOk4`) is translated
into its read-back form, where the quantifiers whose bodies meet them relate to their read-back
forms (`hQ`).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval Inox.InputPrint

section
variable {R : Expr → Expr → Prop} {As As' : Asm} {O : Oracle} {P P' : Program}
  {Gq : List Param → Prop}
open Inox.InputPrint

/-- The conditions of the truth of an expression that isn't a proposition of its own are those of
its value. -/
theorem truthOk4_eval {N : Names} {c : Inox.Input.Ctx} {e : Expr} (h : TruthOk4 As' O P P' Gq N c e)
    (he : truthForm e = false) : EvalOk4 As' O P P' Gq N c e := by
  cases e <;> simp only [truthForm, Bool.true_eq_false] at he <;> exact h

theorem notTruth4_readBack (N : Names) (c : Inox.Input.Ctx) (e : Expr) (h : EvalOk4 As' O P P' Gq N c e)
    (he : truthForm e = false) : truthForm (readBack N c e) = false := by
  cases e <;> simp only [truthForm, Bool.true_eq_false] at he
  all_goals try first
    | (simp only [EvalOk4] at h; simp only [readBack, h.1]; rfl)
    | (simp only [readBack]; rfl)
    | (simp only [readBack]; split <;> rfl)
  case IfExpr i a b =>
    simp only [EvalOk4] at h
    have e : readBack N c (.IfExpr i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    rfl
  case BagUnion a b =>
    simp only [EvalOk4] at h
    have e : readBack N c (.BagUnion a b) = .BagUnion (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e]
    rfl
  case Plus a b =>
    simp only [readBack]
    split
    · exact plusNest_truth (spine_ne plusSpine_ne_nil _ _) (spine_ne plusSpine_ne_nil _ _)
    · rfl
  case Times a b =>
    simp only [readBack]
    split
    · exact timesNest_truth (spine_ne timesSpine_ne_nil _ _) (spine_ne timesSpine_ne_nil _ _)
    · rfl
  case FiniteSet es t => simp only [readBack]; exact foldl_setAdd_truth _ _ rfl
  case FiniteMap ps d k v => simp only [readBack]; exact foldl_mapUpdated_truth _ _ rfl

mutual
/-- A proposition that meets the conditions is translated, as a proposition, into its read-back
form. -/
theorem ttrR_readBack (N : Names) (c : Inox.Input.Ctx) (hN : RespR R O P P') (hP : ProgR R P P')
    (hRB : ∀ b, EvalOk4 As' O P P' Gq N c b → R b (readBack N c b))
    (hQa : ∀ p, TruthOk4 As' O P P' Gq N c p → BagTysOk N c p → AsHoldsR R As As' p (readBack N c p))
    (hQ : ∀ ps b, BagTysOk N c b → TruthOk4 As' O P P' Gq N c b → Gq ps → FaR R As As' ps b (readBack N c b)) :
    ∀ (e : Expr), TruthOk4 As' O P P' Gq N c e → TTrR R As As' O P P' e (readBack N c e)
  | .Forall ps b, h => by
    simp only [TruthOk4] at h
    simp only [readBack]
    exact TTrR.forall_ (hQ ps b h.1 h.2.1 h.2.2)
  | .PropAnd es, h => by
    simp only [TruthOk4] at h
    simp only [readBack, h.1]
    exact ttcongR_PropAnd (ttrRs_readBacks N c hN hP hRB hQa hQ es h.2)
  | .PropOr es, h => by
    simp only [TruthOk4] at h
    simp only [readBack, h.1]
    exact ttcongR_PropOr (ttrRs_readBacks N c hN hP hRB hQa hQ es h.2)
  | .PropImplies a b, h => by
    simp only [TruthOk4] at h
    simp only [readBack, h.1]
    exact TTrR.implies (ttrR_readBack N c hN hP hRB hQa hQ a h.2.1) (ttrR_readBack N c hN hP hRB hQa hQ b h.2.2)
  | .PropNot a, h => by
    simp only [TruthOk4] at h
    simp only [readBack, h.1]
    exact TTrR.not_ (ttrR_readBack N c hN hP hRB hQa hQ a h.2)
  | .PropEquals a b, h => by
    simp only [TruthOk4] at h
    simp only [readBack, h.1]
    exact TTrR.equals (ttrR_readBack N c hN hP hRB hQa hQ a h.2.1) (ttrR_readBack N c hN hP hRB hQa hQ b h.2.2)
  | .PropIf i a b, h => by
    simp only [TruthOk4] at h
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ h.1
    rw [e, h.2.1]
    exact TTrR.if_ (ttrR_readBack N c hN hP hRB hQa hQ i h.2.2.1) (ttrR_readBack N c hN hP hRB hQa hQ a h.2.2.2.1)
      (ttrR_readBack N c hN hP hRB hQa hQ b h.2.2.2.2)
  | .ExtEquals a b, h => by
    simp only [TruthOk4] at h
    obtain ⟨hm, ha, hb, hag⟩ := h
    simp only [readBack, hm]
    exact TTrR.extEquals hN (trR_readBack N c hN hP hRB hQa a ha) (trR_readBack N c hN hP hRB hQa b hb) (hag As)
  | .ExtElementOfSet e t, h => by
    simp only [TruthOk4] at h
    obtain ⟨he, ht, hag⟩ := h
    simp only [readBack]
    exact TTrR.extMember hN (trR_readBack N c hN hP hRB hQa e he) (trR_readBack N c hN hP hRB hQa t ht) (hag As)
  | .ExtSubsetOf a b, h => by
    simp only [TruthOk4] at h
    obtain ⟨ha, hb, hag⟩ := h
    simp only [readBack]
    exact TTrR.extSubset hN (trR_readBack N c hN hP hRB hQa a ha) (trR_readBack N c hN hP hRB hQa b hb) (hag As)
  | .Assume _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Variable _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Let _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Application _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Lambda _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .UninterpretedCall _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Error , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FunctionInvocation _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .IfExpr _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .CharLiteral _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVLiteral _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .IntegerLiteral _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FractionLiteral _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPLiteral _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BooleanLiteral _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .StringLiteral _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .UnitLiteral , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .RoundNearestTiesToEven , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .RoundNearestTiesToAway , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .RoundTowardPositive , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .RoundTowardNegative , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .RoundTowardZero , h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .ADT _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .IsConstructor _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .ADTSelector _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Equals _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .And _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Or _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Implies _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Not _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .StringConcat _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .SubString _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .StringLength _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Plus _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Minus _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .UMinus _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Times _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Division _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Remainder _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Modulo _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .LessThan _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .GreaterThan _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .LessEquals _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .GreaterEquals _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVNot _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVAnd _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVOr _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVXor _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVShiftLeft _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVAShiftRight _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVLShiftRight _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVNarrowingCast _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVWideningCast _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVUnsignedToSigned _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVSignedToUnsigned _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BVToInt _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .IntToBV _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPEquals _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPAdd _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPSub _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPUMinus _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPFMA _ _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPMul _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPDiv _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPAbs _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPMax _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPMin _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPRound _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Sqrt _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPCast _ _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPFromBinary _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPToBV _ _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPToReal _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPLessThan _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPGreaterThan _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPLessEquals _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPGreaterEquals _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsZero _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsInfinite _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsNaN _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsNegative _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsPositive _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsNormal _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FPIsSubnormal _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .Tuple _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .TupleSelect _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FiniteSet _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .SetAdd _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .ElementOfSet _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .SubsetOf _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .SetIntersection _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .SetUnion _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .SetDifference _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FiniteBag _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BagAdd _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .MultiplicityInBag _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BagIntersection _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BagUnion _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .BagDifference _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .FiniteMap _ _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .MapApply _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .MapUpdated _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .MapMerge _ _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))
  | .PropAssume _ _, h => TTrR.leaf rfl (notTruth4_readBack N c _ (truthOk4_eval h rfl) rfl)
      (trR_readBack N c hN hP hRB hQa _ (truthOk4_eval h rfl))

theorem ttrRs_readBacks (N : Names) (c : Inox.Input.Ctx) (hN : RespR R O P P') (hP : ProgR R P P')
    (hRB : ∀ b, EvalOk4 As' O P P' Gq N c b → R b (readBack N c b))
    (hQa : ∀ p, TruthOk4 As' O P P' Gq N c p → BagTysOk N c p → AsHoldsR R As As' p (readBack N c p))
    (hQ : ∀ ps b, BagTysOk N c b → TruthOk4 As' O P P' Gq N c b → Gq ps → FaR R As As' ps b (readBack N c b)) :
    ∀ (es : List Expr), TruthOks4 As' O P P' Gq N c es → Trs (TTrR R As As' O P P') es (readBacks N c es)
  | [], _ => by simp only [readBacks]; exact .nil
  | e :: es, h => by
    simp only [TruthOks4] at h
    simp only [readBacks]
    exact .cons (ttrR_readBack N c hN hP hRB hQa hQ e h.1) (ttrRs_readBacks N c hN hP hRB hQa hQ es h.2)
end


/-- A proposition that a value holds and that meets the conditions reads back as a proposition,
into which it is translated. -/
theorem goodR_prop (N : Names) (c : Inox.Input.Ctx) (hN : RespR R O P P') (hP : ProgR R P P')
    (hRB : ∀ b, EvalOk4 As' O P P' Gq N c b → R b (readBack N c b))
    (hQa : ∀ p, TruthOk4 As' O P P' Gq N c p → BagTysOk N c p → AsHoldsR R As As' p (readBack N c p))
    (hQ : ∀ ps b, BagTysOk N c b → TruthOk4 As' O P P' Gq N c b → Gq ps → FaR R As As' ps b (readBack N c b)) (t : Expr) (h : EvalOk4 As' O P P' Gq N c t)
    (hp : Inox.FMono.propForm t = true) :
    Inox.FMono.propForm (readBack N c t) = true ∧ TTrR R As As' O P P' t (readBack N c t) := by
  cases t <;> simp only [Inox.FMono.propForm, Bool.false_eq_true] at hp
  case Forall ps b =>
    simp only [EvalOk4] at h
    exact ⟨by simp only [readBack, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact h)⟩
  case PropAnd es =>
    simp only [EvalOk4] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact h.2)⟩
  case PropOr es =>
    simp only [EvalOk4] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact h.2)⟩
  case PropImplies a b =>
    simp only [EvalOk4] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact h.2)⟩
  case PropNot a =>
    simp only [EvalOk4] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact h.2)⟩
  case PropEquals a b =>
    simp only [EvalOk4] at h
    exact ⟨by simp only [readBack, h.2.1, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact h.2)⟩
  case PropIf i a b =>
    simp only [EvalOk4] at h
    have hn : NoChain N (.PropIf i a b) := by
      have h1 := h.1
      simp only [BagTysOk] at h1
      exact h1.1
    have e : readBack N c (.PropIf i a b) =
        Inox.Input.mkIte (readBack N c i) (readBack N c a) (readBack N c b) :=
      flatBag_of_noChain _ hn
    exact ⟨by simp only [e, h.2.1, Inox.FMono.propForm],
      ttrR_readBack N c hN hP hRB hQa hQ _ (by simp only [TruthOk4]; exact ⟨hn, h.2⟩)⟩
  all_goals simp only [EvalOk4] at h

end

end Inox.InputNorm
