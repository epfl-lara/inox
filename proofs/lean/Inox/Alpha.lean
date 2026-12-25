/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Equivalent
public import Inox.Canon
import all Inox.Semantics

@[expose] public section


/-!
# Lambdas that are the same up to the names of bound variables

`lamAlpha` checks that two lambdas match as the semantics matches the lambdas of equivalent closures
(`Inox.Semantics.pair_expr`), whatever the names of the variables that they bind, their parameters
and those that their bodies bind, and that they capture the same variables. Their closures over the
same values of these variables are equivalent (`lamAlpha_ev`).
-/

namespace Inox.Alpha

open Inox.Semantics Inox.Equivalent

-- the matches of `pairE` have a case for each pair of expressions of one constructor
set_option maxHeartbeats 1000000

/-- The pairs of the free variables of two lists that match position by position. -/
def pairL {α : Type} (g : α → α → Option (List IdPair)) :
    List α → List α → Option (List IdPair)
  | [], [] => some []
  | a :: as, b :: bs => join_pairs (g a b) (pairL g as bs)
  | _, _ => none

/-- `pairL` for entries. -/
def pairEntry (g : Expr → Expr → Option (List IdPair)) :
    ExprPair → ExprPair → Option (List IdPair)
  | .ExprPair a b, .ExprPair a' b' => join_pairs (g a a') (g b b')

/-- `pair_params` of the types that `g` matches. -/
def pairPs (g : List IdPair → Ty → Ty → Option (List IdPair)) :
    List IdPair → List Param → List Param → Option (List IdPair)
  | _, [], [] => some []
  | rho, .Param x t :: ps, .Param y u :: qs =>
    join_pairs (g rho t u) (pairPs g (.IdPair x y :: rho) ps qs)
  | _, _, _ => none

mutual
/-- `Inox.Semantics.pair_expr` where no type parameter has a type, `n` deep: the pairs of the free
variables of two expressions that match up to the names of the variables that they bind. -/
def pairE : Nat → List IdPair → Expr → Expr → Option (List IdPair)
  | 0, _, _, _ => none
  | n + 1, rho, e, f =>
    let g := pairE n rho
    match e, f with
    | .Variable x, .Variable y => pair_var rho x y
    | .Let x a b, .Let y a' b' => join_pairs (g a a') (pairE n (.IdPair x y :: rho) b b')
    | .Lambda ps b, .Lambda qs b' | .Forall ps b, .Forall qs b' =>
      join_pairs (pairPs (pairT n) rho ps qs) (pairE n (bind_pairs ps qs rho) b b')
    | .Application a es, .Application a' es' => join_pairs (g a a') (pairL g es es')
    | .FunctionInvocation c Ts es, .FunctionInvocation d Us es'
    | .UninterpretedCall c Ts es, .UninterpretedCall d Us es' | .ADT c Ts es, .ADT d Us es' =>
      join_pairs (pairs_if (decide (c = d)))
        (join_pairs (pairL (pairT n rho) Ts Us) (pairL g es es'))
    | .Error, .Error | .UnitLiteral, .UnitLiteral
    | .RoundNearestTiesToEven, .RoundNearestTiesToEven
    | .RoundNearestTiesToAway, .RoundNearestTiesToAway
    | .RoundTowardPositive, .RoundTowardPositive | .RoundTowardNegative, .RoundTowardNegative
    | .RoundTowardZero, .RoundTowardZero => some []
    | .CharLiteral i, .CharLiteral j | .IntegerLiteral i, .IntegerLiteral j =>
      pairs_if (decide (i = j))
    | .BooleanLiteral i, .BooleanLiteral j => pairs_if (decide (i = j))
    | .StringLiteral i, .StringLiteral j => pairs_if (decide (i = j))
    | .FractionLiteral i j, .FractionLiteral i' j' =>
      join_pairs (pairs_if (decide (i = i'))) (pairs_if (decide (j = j')))
    | .BVLiteral s w i, .BVLiteral s' w' i' =>
      join_pairs (pairs_if (decide (s = s')))
        (join_pairs (pairs_if (decide (w = w'))) (pairs_if (decide (i = i'))))
    | .FPLiteral s w i, .FPLiteral s' w' i' =>
      join_pairs (pairs_if (decide (s = s')))
        (join_pairs (pairs_if (decide (w = w'))) (pairs_if (decide (i = i'))))
    | .And es, .And es' | .Or es, .Or es' | .Tuple es, .Tuple es' | .PropAnd es, .PropAnd es'
    | .PropOr es, .PropOr es' => pairL g es es'
    | .IsConstructor a c, .IsConstructor a' d | .ADTSelector a c, .ADTSelector a' d =>
      join_pairs (g a a') (pairs_if (decide (c = d)))
    | .BVNarrowingCast a c, .BVNarrowingCast a' d | .BVWideningCast a c, .BVWideningCast a' d
    | .TupleSelect a c, .TupleSelect a' d => join_pairs (g a a') (pairs_if (decide (c = d)))
    | .IntToBV w s a, .IntToBV w' s' a' =>
      join_pairs (pairs_if (decide (w = w'))) (join_pairs (pairs_if (decide (s = s'))) (g a a'))
    | .FPFromBinary w s a, .FPFromBinary w' s' a' =>
      join_pairs (pairs_if (decide (w = w'))) (join_pairs (pairs_if (decide (s = s'))) (g a a'))
    | .FPCast w s r a, .FPCast w' s' r' a' =>
      join_pairs (pairs_if (decide (w = w')))
        (join_pairs (pairs_if (decide (s = s'))) (join_pairs (g r r') (g a a')))
    | .FPToBV w s r a, .FPToBV w' s' r' a' =>
      join_pairs (pairs_if (decide (w = w')))
        (join_pairs (pairs_if (decide (s = s'))) (join_pairs (g r r') (g a a')))
    | .FiniteSet es T, .FiniteSet es' U => join_pairs (pairL g es es') (pairT n rho T U)
    | .FiniteBag es T, .FiniteBag es' U => join_pairs (pairL (pairEntry g) es es') (pairT n rho T U)
    | .FiniteMap es d K V, .FiniteMap es' d' K' V' =>
      join_pairs (pairL (pairEntry g) es es')
        (join_pairs (g d d') (join_pairs (pairT n rho K K') (pairT n rho V V')))
    | .Not a, .Not a' | .UMinus a, .UMinus a' | .StringLength a, .StringLength a'
    | .BVNot a, .BVNot a' | .BVUnsignedToSigned a, .BVUnsignedToSigned a'
    | .BVSignedToUnsigned a, .BVSignedToUnsigned a' | .BVToInt a, .BVToInt a'
    | .FPUMinus a, .FPUMinus a' | .FPAbs a, .FPAbs a' | .FPToReal a, .FPToReal a'
    | .FPIsZero a, .FPIsZero a' | .FPIsInfinite a, .FPIsInfinite a' | .FPIsNaN a, .FPIsNaN a'
    | .FPIsNegative a, .FPIsNegative a' | .FPIsPositive a, .FPIsPositive a'
    | .FPIsNormal a, .FPIsNormal a' | .FPIsSubnormal a, .FPIsSubnormal a'
    | .PropNot a, .PropNot a' => g a a'
    | .Assume a b, .Assume a' b' | .Equals a b, .Equals a' b' | .Implies a b, .Implies a' b'
    | .StringConcat a b, .StringConcat a' b' | .Plus a b, .Plus a' b' | .Minus a b, .Minus a' b'
    | .Times a b, .Times a' b' | .Division a b, .Division a' b'
    | .Remainder a b, .Remainder a' b' | .Modulo a b, .Modulo a' b'
    | .LessThan a b, .LessThan a' b' | .GreaterThan a b, .GreaterThan a' b'
    | .LessEquals a b, .LessEquals a' b' | .GreaterEquals a b, .GreaterEquals a' b'
    | .BVAnd a b, .BVAnd a' b' | .BVOr a b, .BVOr a' b' | .BVXor a b, .BVXor a' b'
    | .BVShiftLeft a b, .BVShiftLeft a' b' | .BVAShiftRight a b, .BVAShiftRight a' b'
    | .BVLShiftRight a b, .BVLShiftRight a' b' | .FPEquals a b, .FPEquals a' b'
    | .FPMax a b, .FPMax a' b' | .FPMin a b, .FPMin a' b' | .FPRound a b, .FPRound a' b'
    | .Sqrt a b, .Sqrt a' b' | .FPLessThan a b, .FPLessThan a' b'
    | .FPGreaterThan a b, .FPGreaterThan a' b' | .FPLessEquals a b, .FPLessEquals a' b'
    | .FPGreaterEquals a b, .FPGreaterEquals a' b' | .SetAdd a b, .SetAdd a' b'
    | .ElementOfSet a b, .ElementOfSet a' b' | .SubsetOf a b, .SubsetOf a' b'
    | .SetIntersection a b, .SetIntersection a' b' | .SetUnion a b, .SetUnion a' b'
    | .SetDifference a b, .SetDifference a' b' | .BagAdd a b, .BagAdd a' b'
    | .MultiplicityInBag a b, .MultiplicityInBag a' b'
    | .BagIntersection a b, .BagIntersection a' b' | .BagUnion a b, .BagUnion a' b'
    | .BagDifference a b, .BagDifference a' b' | .MapApply a b, .MapApply a' b'
    | .PropImplies a b, .PropImplies a' b' | .PropEquals a b, .PropEquals a' b'
    | .PropAssume a b, .PropAssume a' b' | .ExtEquals a b, .ExtEquals a' b'
    | .ExtElementOfSet a b, .ExtElementOfSet a' b' | .ExtSubsetOf a b, .ExtSubsetOf a' b' =>
      join_pairs (g a a') (g b b')
    | .IfExpr a b c, .IfExpr a' b' c' | .SubString a b c, .SubString a' b' c'
    | .FPAdd a b c, .FPAdd a' b' c' | .FPSub a b c, .FPSub a' b' c' | .FPMul a b c, .FPMul a' b' c'
    | .FPDiv a b c, .FPDiv a' b' c' | .MapUpdated a b c, .MapUpdated a' b' c'
    | .MapMerge a b c, .MapMerge a' b' c' | .PropIf a b c, .PropIf a' b' c' =>
      join_pairs (g a a') (join_pairs (g b b') (g c c'))
    | .FPFMA r a b c, .FPFMA r' a' b' c' =>
      join_pairs (g r r') (join_pairs (g a a') (join_pairs (g b b') (g c c')))
    | _, _ => none

/-- `pairE` for types: `Inox.Semantics.pair_type` where no type parameter has a type. -/
def pairT : Nat → List IdPair → Ty → Ty → Option (List IdPair)
  | 0, _, _, _ => none
  | n + 1, rho, t, u =>
    let g := pairT n rho
    match t, u with
    | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .UnitType, .UnitType
    | .CharType, .CharType | .RealType, .RealType | .StringType, .StringType
    | .RoundingModeType, .RoundingModeType | .PropType, .PropType => some []
    | .BVType s w, .BVType s' w' =>
      join_pairs (pairs_if (decide (s = s'))) (pairs_if (decide (w = w')))
    | .FPType s w, .FPType s' w' =>
      join_pairs (pairs_if (decide (s = s'))) (pairs_if (decide (w = w')))
    | .TypeParameter x, .TypeParameter y => pairs_if (decide (x = y))
    | .TupleType Ts, .TupleType Us => pairL g Ts Us
    | .SetType T, .SetType U | .BagType T, .BagType U => g T U
    | .MapType K V, .MapType K' V' => join_pairs (g K K') (g V V')
    | .FunctionType Ts T, .FunctionType Us U => join_pairs (pairL g Ts Us) (g T U)
    | .ADTType c Ts, .ADTType d Us => join_pairs (pairs_if (decide (c = d))) (pairL g Ts Us)
    | .RefinementType x T p, .RefinementType y U q =>
      join_pairs (g T U) (pairE n (.IdPair x y :: rho) p q)
    | .PiType ps T, .PiType qs U =>
      join_pairs (pairPs (pairT n) rho ps qs) (pairT n (bind_pairs ps qs rho) T U)
    | .SigmaType ps T, .SigmaType qs U =>
      join_pairs (pairPs (pairT n) rho ps qs) (pairT n (bind_pairs_seq ps qs rho) T U)
    | _, _ => none
end

theorem join_ok {a b a' b' : Option (List IdPair)} {ps : List IdPair}
    (h : join_pairs a b = some ps) (ha : ∀ xs, a = some xs → a' = some xs)
    (hb : ∀ xs, b = some xs → b' = some xs) : join_pairs a' b' = some ps := by
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  rw [ha _ rfl, hb _ rfl]
  simp [join_pairs]

variable {tys : List TypeBinding}

/-- What `g` pairs, the semantics does, in the type environment `tys` on both sides. -/
abbrev OkE (tys : List TypeBinding) (g : Expr → Expr → Option (List IdPair)) (rho : List IdPair) : Prop :=
  ∀ e f ps, g e f = some ps → pair_expr tys tys rho e f = some ps

theorem pairL_expr {g : Expr → Expr → Option (List IdPair)} {rho : List IdPair}
    (hg : OkE tys g rho) :
    ∀ es fs ps, pairL g es fs = some ps → pair_exprs tys tys rho es fs = some ps
  | [], [], ps, h => by unfold pair_exprs; exact h
  | e :: es, f :: fs, ps, h => by
    unfold pair_exprs
    exact join_ok h (hg e f) (pairL_expr hg es fs)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem pairL_entries {g : Expr → Expr → Option (List IdPair)} {rho : List IdPair}
    (hg : OkE tys g rho) :
    ∀ es fs ps, pairL (pairEntry g) es fs = some ps → pair_entries tys tys rho es fs = some ps
  | [], [], ps, h => by unfold pair_entries; exact h
  | .ExprPair a b :: es, .ExprPair c d :: fs, ps, h => by
    unfold pair_entries
    exact join_ok h (fun _ h => join_ok h (hg a c) (hg b d)) (pairL_entries hg es fs)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem pairL_types {g : Ty → Ty → Option (List IdPair)} {rho : List IdPair}
    (hg : ∀ t u ps, g t u = some ps → pair_type tys tys rho t u = some ps) :
    ∀ ts us ps, pairL g ts us = some ps → pair_types tys tys rho ts us = some ps
  | [], [], ps, h => by unfold pair_types; exact h
  | t :: ts, u :: us, ps, h => by
    unfold pair_types
    exact join_ok h (hg t u) (pairL_types hg ts us)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem pairPs_params {g : List IdPair → Ty → Ty → Option (List IdPair)}
    (hg : ∀ rho t u ps, g rho t u = some ps → pair_type tys tys rho t u = some ps) :
    ∀ rho ps qs xs, pairPs g rho ps qs = some xs → pair_params tys tys rho ps qs = some xs
  | _, [], [], xs, h => by unfold pair_params; exact h
  | rho, .Param x t :: ps, .Param y u :: qs, xs, h => by
    unfold pair_params
    exact join_ok h (hg rho t u) (pairPs_params hg _ ps qs)
  | _, [], _ :: _, _, h | _, .Param _ _ :: _, [], _, h => by simp [pairPs] at h

/-- What `pairT` pairs, the semantics does. -/
abbrev OkT (tys : List TypeBinding) (g : List IdPair → Ty → Ty → Option (List IdPair)) : Prop :=
  ∀ rho t u ps, g rho t u = some ps → pair_type tys tys rho t u = some ps

theorem pairE_step {n : Nat} (hE : ∀ rho, OkE tys (pairE n rho) rho) (hT : OkT tys (pairT n))
    (rho : List IdPair) : OkE tys (pairE (n + 1) rho) rho := by
  intro e f ps h
  unfold pairE at h
  dsimp only at h
  split at h <;> first
    | (cases h; done)
    | (unfold pair_expr
       repeat' first
        | exact h
        | exact hE _ _ _ _ h
        | exact pairL_expr (hE _) _ _ _ h
        | exact pairL_entries (hE _) _ _ _ h
        | exact pairL_types (hT _) _ _ _ h
        | exact pairPs_params hT _ _ _ _ h
        | exact hT _ _ _ _ h
        | (refine join_ok h ?_ ?_ <;> clear h <;> intro _ h))

theorem pairT_step {n : Nat} (hE : ∀ rho, OkE tys (pairE n rho) rho) (hT : OkT tys (pairT n)) :
    OkT tys (pairT (n + 1)) := by
  intro rho t u ps h
  by_cases ht : ∃ x, t = .TypeParameter x
  · obtain ⟨x, rfl⟩ := ht
    unfold pairT at h
    cases u <;> simp only [reduceCtorEq] at h
    rename_i y
    by_cases hxy : x = y
    · subst hxy
      simp only [decide_true, pairs_if_true, Option.some.injEq] at h
      subst h
      rw [pair_type_tp_left _ _ rho [], TEq.self tys x]
    · simp [hxy, pairs_if] at h
  unfold pairT at h
  dsimp only at h
  rw [pair_type_unfold]
  split at h <;> first
    | (cases h; done)
    | exact absurd ⟨_, rfl⟩ ht
    | (simp only [bound]
       unfold pair_shape
       repeat' first
        | exact h
        | exact hE _ _ _ _ h
        | exact pairL_types (hT _) _ _ _ h
        | exact pairPs_params hT _ _ _ _ h
        | exact hT _ _ _ _ h
        | (refine join_ok h ?_ ?_ <;> clear h <;> intro _ h))

/-- What `pairE` and `pairT` pair, the semantics does. -/
theorem pair_ok (n : Nat) : (∀ rho, OkE tys (pairE n rho) rho) ∧ OkT tys (pairT n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ h => by simp [pairE] at h, fun _ _ _ _ h => by simp [pairT] at h⟩
  | succ n ih => exact ⟨pairE_step ih.1 ih.2, pairT_step ih.1 ih.2⟩

/-- The lambda of the parameters `ps` and the body `b` is that of `ps0` and `b0` up to the names of
the variables that they bind, and both capture the same variables. -/
def lamAlpha (ps : List Param) (b : Expr) (ps0 : List Param) (b0 : Expr) : Bool :=
  match pairE 1000 [] (.Lambda ps b) (.Lambda ps0 b0) with
  | some pairs => pairs.all fun | .IdPair x y => decide (x = y)
  | none => false

/-- The closures of lambdas that are the same up to the names of the variables that they bind,
over the same values of the variables that they capture and the same types, are equivalent. -/
theorem lamAlpha_ev {ps ps0 : List Param} {b b0 : Expr} (h : lamAlpha ps b ps0 b0 = true)
    {vs vs0 : List Binding} (hv : ∀ x, occurs_free x (.Lambda ps b) = true →
      occurs_free x (.Lambda ps0 b0) = true → lookup_var vs x = lookup_var vs0 x) :
    EV (.ClosureV ps b (.Env tys vs)) (.ClosureV ps0 b0 (.Env tys vs0)) := by
  unfold lamAlpha at h
  split at h
  · next pairs hp =>
    have hp := (pair_ok (tys := tys) 1000).1 _ _ _ _ hp
    have hc : equiv_captures pairs vs vs0 = true := by
      rw [captures_iff]
      intro x y hm
      obtain rfl : x = y := by simpa using List.all_eq_true.mp h _ hm
      obtain ⟨h1, h2⟩ := fr_expr hp hm
      rw [lookup_eq, ← hv x h1 h2, ← lookup_eq]
      exact lookup_refl vs x fun v _ => eqv_refl v
    unfold pair_expr at hp
    exact ev_closure hp hc
  · cases h

end Inox.Alpha
