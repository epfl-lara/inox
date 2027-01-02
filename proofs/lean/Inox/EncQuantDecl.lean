/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypesFitCheck
public import Inox.EncodesSubst
import all Inox.Semantics

@[expose] public section


/-!
# The encodings of bodies with quantifiers have declared type arguments

A body that isn't pure because of quantifiers, such as that of an interpretation with a quantifier, is pure
under its quantifiers and the connectives of propositions above them (`qskel`). Its encoding has declared type
arguments (`TysDecl`, `tysDecl_enc_qskel`), which is what the typing of the encoded interpretations reads of the
encodings (`EncInterp`). A pure body is of `qskel` (`qskel_of_pure`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

mutual
/-- The expression is pure (`pure_expr`) under quantifiers of declared parameters and the connectives of
propositions above them. -/
def qskel (ss : List ADTSort) : Expr → Bool
  | .Forall ps b => declared_params ss ps && qskel ss b
  | .PropAnd es => qskelL ss es
  | .PropOr es => qskelL ss es
  | .PropImplies a b => qskel ss a && qskel ss b
  | .PropNot a => qskel ss a
  | .PropEquals a b => qskel ss a && qskel ss b
  | .PropIf a b c => qskel ss a && qskel ss b && qskel ss c
  | e => pure_expr ss e
/-- `qskel` of every expression of a list. -/
def qskelL (ss : List ADTSort) : List Expr → Bool
  | [] => true
  | e :: es => qskel ss e && qskelL ss es
end

theorem qskelL_of_pure {ss : List ADTSort} : ∀ {es : List Expr}, pure_exprs ss es = true → qskelL ss es = true
  | [], _ => rfl
  | e :: es, h => by
    simp only [pure_exprs, Bool.and_eq_true] at h
    simp only [qskelL, Bool.and_eq_true]
    exact ⟨by cases e <;> simp_all [qskel, pure_expr], qskelL_of_pure h.2⟩

/-- A pure expression is of `qskel`. -/
theorem qskel_of_pure {ss : List ADTSort} {e : Expr} (h : pure_expr ss e = true) : qskel ss e = true := by
  cases e <;> simp_all [qskel, pure_expr]

/-- The forms of an expression of `qskel`. -/
theorem qskel_cases {ss : List ADTSort} {e : Expr} (h : qskel ss e = true) :
    pure_expr ss e = true ∨
    (∃ ps b, e = .Forall ps b ∧ declared_params ss ps = true ∧ qskel ss b = true) ∨
    (∃ es, (e = .PropAnd es ∨ e = .PropOr es) ∧ qskelL ss es = true) ∨
    (∃ a b, (e = .PropImplies a b ∨ e = .PropEquals a b) ∧ qskel ss a = true ∧ qskel ss b = true) ∨
    (∃ a, e = .PropNot a ∧ qskel ss a = true) ∨
    (∃ a b c, e = .PropIf a b c ∧ qskel ss a = true ∧ qskel ss b = true ∧ qskel ss c = true) := by
  cases e <;> simp_all [qskel]

section Enc
variable {N : Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub : List Param}
  {ss ss' : List ADTSort}
  (hD : ∀ t, declared_type ss t = true → declared_type ss' (encTy N t) = true)
  (hKd : ∀ t, declared_type ss t = true → declared_type ss (K.elemTy t) = true)
  (hsub : ∀ x u, ctx_type sub x = some u → declared_type ss u = true)
  (hTy : ∀ ctx e T, CtxDeclared ss ctx → pure_expr ss e = true → type_of P gt sub ctx e = some T →
    declared_type ss T = true)
include hD hKd hsub hTy

set_option maxHeartbeats 1000000 in
/-- **The encoding of an expression of `qskel` has declared type arguments**, in a context of declared types:
the encoder keeps quantifiers and connectives of propositions as they are, and pure expressions pure
(`pure_enc`). -/
theorem tysDecl_enc_qskel : ∀ n,
    (∀ (e : Expr), sizeOf e < n → ∀ ctx, CtxDeclared ss ctx → qskel ss e = true →
      TysDecl ss' (enc N K P gt sub ctx e)) ∧
    (∀ (es : List Expr), sizeOf es < n → ∀ ctx, CtxDeclared ss ctx → qskelL ss es = true →
      ∀ A ∈ tysL (encL N K P gt sub ctx es), declared_type ss' A = true)
  | 0 => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | n + 1 => by
    obtain ⟨IH, IHL⟩ := tysDecl_enc_qskel n
    refine ⟨fun e hs ctx hc h => ?_, fun es hs ctx hc h => ?_⟩
    · rcases qskel_cases h with hp | ⟨ps, b, rfl, hps, hb⟩ | ⟨es, hes, hl⟩ | ⟨a, b, hab, ha, hb⟩ |
          ⟨a, rfl, ha⟩ | ⟨a, b, c, rfl, ha, hb, hc'⟩
      · exact tysDecl_of_pure (pure_enc hD hKd hsub hTy e ctx hc hp)
      · have hc2 : CtxDeclared ss (append_params (zip_params (param_ids ps)
            (erase_all (subst_types sub (param_types ps)))) ctx) :=
          ctxDeclared_append (ctxDeclared_zip (declared_erase_all ss _
            (declared_subst_types hsub _ (declared_param_types ss hps)))) hc
        have := IH b (by simp at hs; omega) _ hc2 hb
        intro A hA
        simp only [enc, tysE, argTys, List.nil_append] at hA
        exact this A hA
      · rcases hes with rfl | rfl <;>
        · have := IHL es (by simp at hs; omega) ctx hc hl
          intro A hA
          simp only [enc, tysE, argTys, List.nil_append] at hA
          exact this A hA
      · rcases hab with rfl | rfl <;>
        · have h1 := IH a (by simp at hs; omega) ctx hc ha
          have h2 := IH b (by simp at hs; omega) ctx hc hb
          intro A hA
          simp only [enc, tysE, argTys, List.nil_append, List.mem_append] at hA
          exact hA.elim (h1 A) (h2 A)
      · have h1 := IH a (by simp at hs; omega) ctx hc ha
        intro A hA
        simp only [enc, tysE, argTys, List.nil_append] at hA
        exact h1 A hA
      · have h1 := IH a (by simp at hs; omega) ctx hc ha
        have h2 := IH b (by simp at hs; omega) ctx hc hb
        have h3 := IH c (by simp at hs; omega) ctx hc hc'
        intro A hA
        simp only [enc, tysE, argTys, List.nil_append, List.mem_append] at hA
        exact (hA.elim (fun h => h.elim (h1 A) (h2 A)) (h3 A))
    · cases es with
      | nil => intro A hA; simp [encL, tysL] at hA
      | cons e es =>
        simp only [qskelL, Bool.and_eq_true] at h
        have h1 := IH e (by simp at hs; omega) ctx hc h.1
        have h2 := IHL es (by simp at hs; omega) ctx hc h.2
        intro A hA
        simp only [encL, tysL, List.mem_append] at hA
        exact hA.elim (h1 A) (h2 A)

end Enc

/-! ## The encoder introduces no lambdas -/

section NoLam
variable {N : Names} {K : EncCfg} {P : Program} {gt : List Inst} {sub : List Param}

/-- The predicate of `anyE` that reads no types. -/
abbrev noTy : Ty → Bool := fun _ => false

theorem nl_snocs {A : Ty} : ∀ (l : List ExprPair) {acc : Expr},
    anyE isLam noTy acc = false → anyPairs isLam noTy l = false → anyE isLam noTy (snocs N K A acc l) = false
  | [], _, ha, _ => ha
  | .ExprPair e' m' :: l, _, ha, hl => by
    simp only [anyPairs, Bool.or_eq_false_iff] at hl
    exact nl_snocs l (by simp [snocStep, setTree, anyE, anyL, isLam, ha, hl.1.1, hl.1.2]) hl.2

theorem nl_encSingle {A : Ty} {m e' m' : Expr} (he : anyE isLam noTy e' = false) (hm : anyE isLam noTy m' = false) :
    anyE isLam noTy (encSingle N K A m e' m') = false := by
  unfold encSingle
  split
  · split <;> simp [anyE, anyL, isLam, singleTree, he]
  · simp [anyE, anyL, isLam, singleTree, he, hm]

set_option hygiene false in
macro "nl_tac" : tactic => `(tactic| (
  intro h
  simp only [enc, encL, encPairs, anyE, anyL, anyPairs, isLam, treeOf, *, Bool.or_eq_false_iff, Bool.false_or,
    Bool.or_false, true_and, and_true, List.any_nil] at h ⊢
  (first | done | (simp_all; done) | grind)))

set_option linter.unusedSectionVars false

mutual
/-- **The encoder introduces no lambdas**: the encoding of an expression without lambdas has none. -/
theorem nl_enc : ∀ (e : Expr) (ctx : List Param),
    anyE isLam noTy e = false → anyE isLam noTy (enc N K P gt sub ctx e) = false
  | .Let y v b, ctx => by
    have h0 := nl_enc v ctx
    have h1 := nl_enc b (match type_of P gt sub ctx v with
      | some t => .Param y t :: ctx
      | none => ctx)
    nl_tac
  | .Lambda ps b, ctx => by intro h; simp [anyE, isLam] at h
  | .FiniteBag [] base, ctx => by intro _; simp [enc, anyE, anyL, isLam]
  | .FiniteBag [.ExprPair e m] base, ctx => by
    intro h
    simp only [anyE, anyPairs, isLam, Bool.false_or, Bool.or_eq_false_iff] at h
    exact nl_encSingle (nl_enc e ctx h.1.1.1) (nl_enc m ctx h.1.1.2)
  | .FiniteBag (.ExprPair e m :: q :: qs) base, ctx => by
    intro h
    simp only [anyE, anyPairs, isLam, Bool.false_or, Bool.or_eq_false_iff] at h
    exact nl_snocs _ (nl_encSingle (nl_enc e ctx h.1.1.1) (nl_enc m ctx h.1.1.2)) (nl_encPairs (q :: qs) ctx h.1.2)
  | .MapMerge a0 a1 a2, ctx => by
    have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx
    cases hm : K.merge <;> nl_tac
  | .BagAdd a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .MultiplicityInBag a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BagUnion a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BagIntersection a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BagDifference a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Assume a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Variable _, ctx => by nl_tac
  | .Application a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_encL a1 ctx; nl_tac
  | .Forall a0 a1, ctx => by
    have h1 := nl_enc a1 (append_params (zip_params (param_ids a0) (erase_all (subst_types sub (param_types a0)))) ctx)
    nl_tac
  | .UninterpretedCall _ a1 a2, ctx => by have h2 := nl_encL a2 ctx; nl_tac
  | .Error, ctx => by nl_tac
  | .FunctionInvocation _ a1 a2, ctx => by have h2 := nl_encL a2 ctx; nl_tac
  | .IfExpr a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .CharLiteral _, ctx => by nl_tac
  | .BVLiteral _ _ _, ctx => by nl_tac
  | .IntegerLiteral _, ctx => by nl_tac
  | .FractionLiteral _ _, ctx => by nl_tac
  | .FPLiteral _ _ _, ctx => by nl_tac
  | .BooleanLiteral _, ctx => by nl_tac
  | .StringLiteral _, ctx => by nl_tac
  | .UnitLiteral, ctx => by nl_tac
  | .RoundNearestTiesToEven, ctx => by nl_tac
  | .RoundNearestTiesToAway, ctx => by nl_tac
  | .RoundTowardPositive, ctx => by nl_tac
  | .RoundTowardNegative, ctx => by nl_tac
  | .RoundTowardZero, ctx => by nl_tac
  | .ADT _ a1 a2, ctx => by have h2 := nl_encL a2 ctx; nl_tac
  | .IsConstructor a0 _, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .ADTSelector a0 _, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .Equals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .And a0, ctx => by have h0 := nl_encL a0 ctx; nl_tac
  | .Or a0, ctx => by have h0 := nl_encL a0 ctx; nl_tac
  | .Implies a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Not a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .StringConcat a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .SubString a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .StringLength a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .Plus a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Minus a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .UMinus a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .Times a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Division a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Remainder a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Modulo a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .LessThan a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .GreaterThan a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .LessEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .GreaterEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVNot a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .BVAnd a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVOr a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVXor a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVShiftLeft a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVAShiftRight a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVLShiftRight a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .BVNarrowingCast a0 _, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .BVWideningCast a0 _, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .BVUnsignedToSigned a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .BVSignedToUnsigned a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .BVToInt a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .IntToBV _ _ a2, ctx => by have h2 := nl_enc a2 ctx; nl_tac
  | .FPEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPAdd a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .FPSub a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .FPUMinus a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPFMA a0 a1 a2 a3, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; have h3 := nl_enc a3 ctx; nl_tac
  | .FPMul a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .FPDiv a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .FPAbs a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPMax a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPMin a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPRound a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .Sqrt a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPCast _ _ a2 a3, ctx => by have h2 := nl_enc a2 ctx; have h3 := nl_enc a3 ctx; nl_tac
  | .FPFromBinary _ _ a2, ctx => by have h2 := nl_enc a2 ctx; nl_tac
  | .FPToBV _ _ a2 a3, ctx => by have h2 := nl_enc a2 ctx; have h3 := nl_enc a3 ctx; nl_tac
  | .FPToReal a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPLessThan a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPGreaterThan a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPLessEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPGreaterEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FPIsZero a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPIsInfinite a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPIsNaN a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPIsNegative a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPIsPositive a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPIsNormal a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FPIsSubnormal a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .Tuple a0, ctx => by have h0 := nl_encL a0 ctx; nl_tac
  | .TupleSelect a0 _, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .FiniteSet a0 a1, ctx => by have h0 := nl_encL a0 ctx; nl_tac
  | .SetAdd a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .ElementOfSet a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .SubsetOf a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .SetIntersection a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .SetUnion a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .SetDifference a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .FiniteMap a0 a1 a2 a3, ctx => by have h0 := nl_encPairs a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .MapApply a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .MapUpdated a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .PropAnd a0, ctx => by have h0 := nl_encL a0 ctx; nl_tac
  | .PropOr a0, ctx => by have h0 := nl_encL a0 ctx; nl_tac
  | .PropImplies a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .PropNot a0, ctx => by have h0 := nl_enc a0 ctx; nl_tac
  | .PropEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .PropIf a0 a1 a2, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; have h2 := nl_enc a2 ctx; nl_tac
  | .PropAssume a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .ExtEquals a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .ExtElementOfSet a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
  | .ExtSubsetOf a0 a1, ctx => by have h0 := nl_enc a0 ctx; have h1 := nl_enc a1 ctx; nl_tac
theorem nl_encL : ∀ (es : List Expr) (ctx : List Param),
    anyL isLam noTy es = false → anyL isLam noTy (encL N K P gt sub ctx es) = false
  | [], _ => by simp [encL, anyL]
  | e :: es, ctx => by have h0 := nl_enc e ctx; have h1 := nl_encL es ctx; nl_tac
theorem nl_encPairs : ∀ (es : List ExprPair) (ctx : List Param),
    anyPairs isLam noTy es = false → anyPairs isLam noTy (encPairs N K P gt sub ctx es) = false
  | [], _ => by simp [encPairs, anyPairs]
  | .ExprPair a b :: es, ctx => by
    have h0 := nl_enc a ctx; have h1 := nl_enc b ctx; have h2 := nl_encPairs es ctx
    nl_tac
end

/-- The body of a closure, as the encoder gives it, has no lambdas where the expression has none. -/
theorem nl_encLamBody {ctx : List Param} {b : Expr} (h : anyE isLam noTy b = false) :
    anyE isLam noTy (encLamBody N K P gt sub ctx b) = false := by
  rcases encLamBody_cases N K P gt sub ctx b with e | ⟨t, d, -, -, -, e⟩ | ⟨us, d, -, -, -, e⟩ <;> rw [e]
  · exact nl_enc b ctx h
  · simp [anyE, anyL, isLam, nl_enc b ctx h]
  · exact anyE_tupleBody (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (nl_enc b ctx h)

end NoLam

end Inox.Encoded
