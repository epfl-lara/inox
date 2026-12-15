import Inox.Joined.LamExtEnv
import Inox.MonoAll

/-!
# Evaluation respects the values of captured functions that are only called

A lambda body may do anything with integers, Booleans and the other values it builds, as long as
the function variables of its context (`Γ`), the captured functions, are only called, on
arguments of the integer and Boolean types of their parameters, and occur in no lambda,
quantifier or proposition (`fcOk`). Then two environments that give the other variables the
same values, and the function variables values with eventually the same results at integers and
Booleans (`FRel`), give the body eventually the same values (`fc_congr`): the two evaluations
compute the same values everywhere but at the calls of the captured functions, whose results are
integers and Booleans.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- `x` is a function variable of `Γ`. -/
def isFnVar (Γ : List (Id × Ty)) (x : Id) : Bool :=
  match ibVarTy Γ x with
  | some (.FunctionType _ _) => true
  | _ => false

/-- No function variable of `Γ` occurs free in `e`. -/
def noFnFree (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  Γ.all fun p => !isFnVar Γ p.1 || !occurs_free p.1 e

/-- The arguments are of the integer and Boolean types `Ts` (`ibTy`). -/
def ibArgs (Γ : List (Id × Ty)) : List Expr → List Ty → Bool
  | [], [] => true
  | a :: as, T :: Ts => ibSame (ibTy Γ a) T && ibArgs Γ as Ts
  | _, _ => false

/-- The type that a `Let` gives its variable: that of `ibTy`, or none of the integer, Boolean
and function types. -/
def letTy (Γ : List (Id × Ty)) (v : Expr) : Ty := (ibTy Γ v).getD .UnitType

mutual
/-- The function variables of `Γ` are only called in `e`, on arguments of `ibArgs` of the types
of their parameters, with integer or Boolean results, and occur in no lambda, quantifier or
proposition. -/
def fcOk (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  match e with
  | .Variable x => !isFnVar Γ x
  | .Let y v b => fcOk Γ v && fcOk ((y, letTy Γ v) :: Γ) b
  | .Application c args =>
    (match c with
      | .Variable f => (match ibVarTy Γ f with
        | some (.FunctionType Ts U) => intOrBool U && ibArgs Γ args Ts
        | _ => true)
      | c => fcOk Γ c) && fcOkL Γ args
  | .Assume a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Lambda _ _ => noFnFree Γ e
  | .Forall _ _ => noFnFree Γ e
  | .UninterpretedCall _ _ a2 => fcOkL Γ a2
  | .Error => true
  | .FunctionInvocation _ _ a2 => fcOkL Γ a2
  | .IfExpr a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT _ _ a2 => fcOkL Γ a2
  | .IsConstructor a0 _ => fcOk Γ a0
  | .ADTSelector a0 _ => fcOk Γ a0
  | .Equals a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .And a0 => fcOkL Γ a0
  | .Or a0 => fcOkL Γ a0
  | .Implies a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Not a0 => fcOk Γ a0
  | .StringConcat a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .SubString a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .StringLength a0 => fcOk Γ a0
  | .Plus a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Minus a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .UMinus a0 => fcOk Γ a0
  | .Times a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Division a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Remainder a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Modulo a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .LessThan a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .GreaterThan a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .LessEquals a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .GreaterEquals a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVNot a0 => fcOk Γ a0
  | .BVAnd a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVOr a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVXor a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVShiftLeft a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVAShiftRight a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVLShiftRight a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BVNarrowingCast a0 _ => fcOk Γ a0
  | .BVWideningCast a0 _ => fcOk Γ a0
  | .BVUnsignedToSigned a0 => fcOk Γ a0
  | .BVSignedToUnsigned a0 => fcOk Γ a0
  | .BVToInt a0 => fcOk Γ a0
  | .IntToBV _ _ a2 => fcOk Γ a2
  | .FPEquals a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPAdd a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .FPSub a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .FPUMinus a0 => fcOk Γ a0
  | .FPFMA a0 a1 a2 a3 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2 && fcOk Γ a3
  | .FPMul a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .FPDiv a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .FPAbs a0 => fcOk Γ a0
  | .FPMax a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPMin a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPRound a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .Sqrt a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPCast _ _ a2 a3 => fcOk Γ a2 && fcOk Γ a3
  | .FPFromBinary _ _ a2 => fcOk Γ a2
  | .FPToBV _ _ a2 a3 => fcOk Γ a2 && fcOk Γ a3
  | .FPToReal a0 => fcOk Γ a0
  | .FPLessThan a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPGreaterThan a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPLessEquals a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPGreaterEquals a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FPIsZero a0 => fcOk Γ a0
  | .FPIsInfinite a0 => fcOk Γ a0
  | .FPIsNaN a0 => fcOk Γ a0
  | .FPIsNegative a0 => fcOk Γ a0
  | .FPIsPositive a0 => fcOk Γ a0
  | .FPIsNormal a0 => fcOk Γ a0
  | .FPIsSubnormal a0 => fcOk Γ a0
  | .Tuple a0 => fcOkL Γ a0
  | .TupleSelect a0 _ => fcOk Γ a0
  | .FiniteSet a0 _ => fcOkL Γ a0
  | .SetAdd a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .ElementOfSet a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .SubsetOf a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .SetIntersection a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .SetUnion a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .SetDifference a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FiniteBag a0 _ => fcOkP Γ a0
  | .BagAdd a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .MultiplicityInBag a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BagIntersection a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BagUnion a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .BagDifference a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .FiniteMap a0 a1 _ _ => fcOkP Γ a0 && fcOk Γ a1
  | .MapApply a0 a1 => fcOk Γ a0 && fcOk Γ a1
  | .MapUpdated a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .MapMerge a0 a1 a2 => fcOk Γ a0 && fcOk Γ a1 && fcOk Γ a2
  | .PropAnd _ => noFnFree Γ e
  | .PropOr _ => noFnFree Γ e
  | .PropImplies _ _ => noFnFree Γ e
  | .PropNot _ => noFnFree Γ e
  | .PropEquals _ _ => noFnFree Γ e
  | .PropIf _ _ _ => noFnFree Γ e
  | .PropAssume a0 a1 => noFnFree Γ a0 && fcOk Γ a1
  | .ExtEquals _ _ => noFnFree Γ e
  | .ExtElementOfSet _ _ => noFnFree Γ e
  | .ExtSubsetOf _ _ => noFnFree Γ e

/-- `fcOk` of each expression. -/
def fcOkL (Γ : List (Id × Ty)) (es : List Expr) : Bool :=
  match es with
  | [] => true
  | e :: rest => fcOk Γ e && fcOkL Γ rest

/-- `fcOk` of each expression of each pair. -/
def fcOkP (Γ : List (Id × Ty)) (es : List ExprPair) : Bool :=
  match es with
  | [] => true
  | .ExprPair a b :: rest => fcOk Γ a && fcOk Γ b && fcOkP Γ rest
end

/-- Environments that give the variables of `Γ` that aren't function variables the same values,
and its function variables of integer or Boolean results values with eventually the same
results at integers and Booleans of the types of their parameters. -/
def FRel (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  (∀ x, isFnVar Γ x = false → lookup_var vs1 x = lookup_var vs2 x) ∧
  ∀ x Ts U, ibVarTy Γ x = some (.FunctionType Ts U) → intOrBool U = true →
    ∀ w1, lookup_var vs1 x = .Ok w1 → ∃ w2, lookup_var vs2 x = .Ok w2 ∧
      ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n w1 xs = .Ok r →
        ∃ N, ∀ m, N ≤ m → apply O P true m w2 xs = .Ok r

/-- A result `r` that is a value is eventually the result of `g`. -/
def EvTo {α : Type} (r : Result α) (g : Int → Result α) : Prop :=
  ∀ v, r = .Ok v → ∃ N, ∀ m, N ≤ m → g m = .Ok v

theorem absorb {A G : Int → Prop} (h : ∃ N, ∀ m, N ≤ m → A m)
    (k : ∃ N, ∀ m, N ≤ m → A m → G m) : ∃ N, ∀ m, N ≤ m → G m := by
  obtain ⟨N1, h1⟩ := h
  obtain ⟨N2, h2⟩ := k
  exact ⟨max N1 N2, fun m hm => h2 m (by omega) (h1 m (by omega))⟩

theorem fcOkL_mem {Γ : List (Id × Ty)} : ∀ {es : List Expr}, fcOkL Γ es = true →
    ∀ a ∈ es, fcOk Γ a = true
  | [], _, _, ha => by cases ha
  | e :: rest, h, a, ha => by
    rw [fcOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact fcOkL_mem h.2 a ha

theorem fcOkP_mem {Γ : List (Id × Ty)} : ∀ {es : List ExprPair}, fcOkP Γ es = true →
    ∀ k c, ExprPair.ExprPair k c ∈ es → fcOk Γ k = true ∧ fcOk Γ c = true
  | [], _, _, _, ha => by cases ha
  | .ExprPair a b :: rest, h, k, c, ha => by
    rw [fcOkP, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with he | ha
    · cases he; exact ⟨h.1.1, h.1.2⟩
    · exact fcOkP_mem h.2 k c ha

section
variable {O : Oracle} {P : Program} {n : Int} {e1 e2 : Env}

theorem ev_int {a : Expr} (h : EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    EvTo (eval_int O P true n e1 a) (fun m => eval_int O P true m e2 a) := by
  intro v hv
  rw [eval_int] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, hN⟩ := h w hw
    exact ⟨N, fun m hm => by dsimp only at hN ⊢; rw [eval_int, hN m hm]; exact hv⟩
  all_goals cases hv

theorem ev_bool {a : Expr} (h : EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    EvTo (eval_bool O P true n e1 a) (fun m => eval_bool O P true m e2 a) := by
  intro v hv
  rw [eval_bool] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, hN⟩ := h w hw
    exact ⟨N, fun m hm => by dsimp only at hN ⊢; rw [eval_bool, hN m hm]; exact hv⟩
  all_goals cases hv

theorem ev_rm {a : Expr} (h : EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    EvTo (eval_rm O P true n e1 a) (fun m => eval_rm O P true m e2 a) := by
  intro v hv
  rw [eval_rm] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, hN⟩ := h w hw
    exact ⟨N, fun m hm => by dsimp only at hN ⊢; rw [eval_rm, hN m hm]; exact hv⟩
  all_goals cases hv

theorem ev_string {a : Expr} (h : EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    EvTo (eval_string O P true n e1 a) (fun m => eval_string O P true m e2 a) := by
  intro v hv
  rw [eval_string] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, hN⟩ := h w hw
    exact ⟨N, fun m hm => by dsimp only at hN ⊢; rw [eval_string, hN m hm]; exact hv⟩
  all_goals cases hv

theorem ev_set {a : Expr} (h : EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    EvTo (eval_set O P true n e1 a) (fun m => eval_set O P true m e2 a) := by
  intro v hv
  rw [eval_set] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, hN⟩ := h w hw
    exact ⟨N, fun m hm => by dsimp only at hN ⊢; rw [eval_set, hN m hm]; exact hv⟩
  all_goals cases hv

theorem ev_bag {a : Expr} (h : EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) :
    EvTo (eval_bag O P true n e1 a) (fun m => eval_bag O P true m e2 a) := by
  intro v hv
  rw [eval_bag] at hv
  split at hv
  · rename_i w hw
    obtain ⟨N, hN⟩ := h w hw
    exact ⟨N, fun m hm => by dsimp only at hN ⊢; rw [eval_bag, hN m hm]; exact hv⟩
  all_goals cases hv

theorem ev_list : ∀ {es : List Expr},
    (∀ a ∈ es, EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    EvTo (eval_list O P true n e1 es) (fun m => eval_list O P true m e2 es)
  | [], _, v, hv => ⟨0, fun m _ => by dsimp only; rw [eval_list] at hv ⊢; exact hv⟩
  | a :: rest, h, v, hv => by
    rw [eval_list] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i ws hws
        cases hv
        obtain ⟨N1, h1⟩ := h a (.head _) w hw
        obtain ⟨N2, h2⟩ := ev_list (fun b hb => h b (.tail _ hb)) ws hws
        refine ⟨max N1 N2, fun m hm => ?_⟩
        dsimp only at h1 h2 ⊢
        rw [eval_list, h1 m (by omega), h2 m (by omega)]
      all_goals cases hv
    all_goals cases hv

theorem ev_and : ∀ {es : List Expr},
    (∀ a ∈ es, EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    EvTo (eval_and O P true n e1 es) (fun m => eval_and O P true m e2 es)
  | [], _, v, hv => ⟨0, fun m _ => by dsimp only; rw [eval_and] at hv ⊢; exact hv⟩
  | a :: rest, h, v, hv => by
    rw [eval_and] at hv
    split at hv
    · rename_i b hb
      obtain ⟨N1, h1⟩ := ev_bool (h a (.head _)) b hb
      dsimp only at h1
      by_cases hbt : b = true
      · subst hbt
        simp only [dite_true] at hv
        obtain ⟨N2, h2⟩ := ev_and (fun c hc => h c (.tail _ hc)) v hv
        refine ⟨max N1 N2, fun m hm => ?_⟩
        dsimp only at h2 ⊢
        rw [eval_and, h1 m (by omega)]
        simp only [dite_true]
        exact h2 m (by omega)
      · refine ⟨N1, fun m hm => ?_⟩
        dsimp only
        rw [eval_and, h1 m hm]
        simp only [hbt, dite_false] at hv ⊢
        exact hv
    all_goals cases hv

theorem ev_or : ∀ {es : List Expr},
    (∀ a ∈ es, EvTo (eval O P true n e1 a) (fun m => eval O P true m e2 a)) →
    EvTo (eval_or O P true n e1 es) (fun m => eval_or O P true m e2 es)
  | [], _, v, hv => ⟨0, fun m _ => by dsimp only; rw [eval_or] at hv ⊢; exact hv⟩
  | a :: rest, h, v, hv => by
    rw [eval_or] at hv
    split at hv
    · rename_i b hb
      obtain ⟨N1, h1⟩ := ev_bool (h a (.head _)) b hb
      dsimp only at h1
      by_cases hbt : b = true
      · subst hbt
        refine ⟨N1, fun m hm => ?_⟩
        dsimp only
        rw [eval_or, h1 m hm]
        simp only [dite_true] at hv ⊢
        exact hv
      · simp only [hbt] at hv
        obtain ⟨N2, h2⟩ := ev_or (fun c hc => h c (.tail _ hc)) v hv
        refine ⟨max N1 N2, fun m hm => ?_⟩
        dsimp only at h2 ⊢
        rw [eval_or, h1 m (by omega)]
        simp only [hbt, dite_false]
        exact h2 m (by omega)
    all_goals cases hv

theorem ev_bag_entries (hO : O.Sound) : ∀ {es : List ExprPair} (acc : List BagEntry),
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      EvTo (eval O P true n e1 k) (fun m => eval O P true m e2 k) ∧
      EvTo (eval O P true n e1 c) (fun m => eval O P true m e2 c)) →
    EvTo (eval_bag_entries O P true n e1 acc es) (fun m => eval_bag_entries O P true m e2 acc es)
  | [], acc, _, v, hv => ⟨0, fun m _ => by dsimp only; rw [eval_bag_entries] at hv ⊢; exact hv⟩
  | .ExprPair k c :: rest, acc, h, v, hv => by
    rw [eval_bag_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i i hi
        split at hv
        · rename_i acc2 hacc
          have hkc := h k c (.head _)
          obtain ⟨N1, h1⟩ := hkc.1 w hw
          obtain ⟨N2, h2⟩ := ev_int hkc.2 i hi
          obtain ⟨N3, h3⟩ := ev_bag_entries hO acc2 (fun k' c' hm => h k' c' (.tail _ hm)) v hv
          refine ⟨max (max N1 N2) (max N3 n), fun m hm => ?_⟩
          dsimp only at h1 h2 h3 ⊢
          have hve : ∀ a b, VeLe O P n m a b := fun a b => value_eq_mono_all hO (by omega) a b
          rw [eval_bag_entries, h1 m (by omega), h2 m (by omega)]
          dsimp only
          rw [(le_bag_set hO hve).ok hacc]
          exact h3 m (by omega)
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

theorem ev_map_entries (hO : O.Sound) : ∀ {es : List ExprPair} (acc : List MapEntry),
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      EvTo (eval O P true n e1 k) (fun m => eval O P true m e2 k) ∧
      EvTo (eval O P true n e1 c) (fun m => eval O P true m e2 c)) →
    EvTo (eval_map_entries O P true n e1 acc es) (fun m => eval_map_entries O P true m e2 acc es)
  | [], acc, _, v, hv => ⟨0, fun m _ => by dsimp only; rw [eval_map_entries] at hv ⊢; exact hv⟩
  | .ExprPair k c :: rest, acc, h, v, hv => by
    rw [eval_map_entries] at hv
    split at hv
    · rename_i w hw
      split at hv
      · rename_i x hx
        split at hv
        · rename_i acc2 hacc
          have hkc := h k c (.head _)
          obtain ⟨N1, h1⟩ := hkc.1 w hw
          obtain ⟨N2, h2⟩ := hkc.2 x hx
          obtain ⟨N3, h3⟩ := ev_map_entries hO acc2 (fun k' c' hm => h k' c' (.tail _ hm)) v hv
          refine ⟨max (max N1 N2) (max N3 n), fun m hm => ?_⟩
          dsimp only at h1 h2 h3 ⊢
          have hve : ∀ a b, VeLe O P n m a b := fun a b => value_eq_mono_all hO (by omega) a b
          rw [eval_map_entries, h1 m (by omega), h2 m (by omega)]
          dsimp only
          rw [(le_map_put hO hve).ok hacc]
          exact h3 m (by omega)
        all_goals cases hv
      all_goals cases hv
    all_goals cases hv

/-- `construct` reads its environment only for its types. -/
theorem construct_env {tys : List TypeBinding} {vs1 vs2 : List Binding} {c : Id}
    {tps : List Ty} {xs : List Value} :
    construct O P true n (.Env tys vs1) c tps xs = construct O P true n (.Env tys vs2) c tps xs := by
  rw [construct, construct]; rfl

theorem le_construct (hO : O.Sound) {m : Int} (hnm : n ≤ m) {env : Env} {c : Id}
    {tps : List Ty} {xs : List Value} :
    Le (construct O P true n env c tps xs) (construct O P true m env c tps xs) := by
  rw [construct, construct]
  repeat' (first | exact Le.refl _ | le_step (call_mono_all hO hnm _ _ _ _) | split)

theorem construct_ok (hO : O.Sound) {tys : List TypeBinding} {vs1 vs2 : List Binding}
    {c : Id} {tps : List Ty} {xs : List Value} {w : Value}
    (h : construct O P true n (.Env tys vs1) c tps xs = .Ok w) :
    ∃ N, ∀ m, N ≤ m → construct O P true m (.Env tys vs2) c tps xs = .Ok w :=
  ⟨n, fun m hm => construct_env.trans ((le_construct hO hm).ok h)⟩
end

theorem ibVarTy_mem : ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty}, ibVarTy Γ x = some T →
    ∃ p ∈ Γ, p.1 = x
  | [], _, _, h => by simp [ibVarTy] at h
  | (y, U) :: Γ, x, T, h => by
    simp only [ibVarTy] at h
    split at h
    · next he => exact ⟨(y, U), .head _, he.symm⟩
    · obtain ⟨p, hp, hpx⟩ := ibVarTy_mem h
      exact ⟨p, .tail _ hp, hpx⟩

/-- `ibTy` gives no function types. -/
theorem ibTy_not_fn {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : ibTy Γ e = some T) :
    isFnVar ((y, T) :: Γ) y = false := by
  have hs := ibTy_ib h
  simp only [isFnVar, ibVarTy, if_true]
  cases T <;> simp_all [intOrBool]

theorem letTy_not_fn (Γ : List (Id × Ty)) (v : Expr) (y : Id) :
    isFnVar ((y, letTy Γ v) :: Γ) y = false := by
  unfold letTy
  cases h : ibTy Γ v with
  | none => simp [isFnVar, ibVarTy]
  | some T => exact ibTy_not_fn h

section
variable {O : Oracle} {P : Program}

/-- The environments that the terms whose free variables aren't function variables capture are
the same. -/
theorem capture_frel {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (hR : FRel O P Γ vs1 vs2)
    {e : Expr} (h : noFnFree Γ e = true) (tys : List TypeBinding) :
    capture (.Env tys vs1) e = capture (.Env tys vs2) e := by
  simp only [capture]
  congr 1
  refine Inox.Canon.sort_trim_eq fun z hz => hR.1 z ?_
  cases hf : isFnVar Γ z
  · rfl
  · exfalso
    have hz' : ∃ T, ibVarTy Γ z = some T := by
      unfold isFnVar at hf; split at hf <;> simp_all
    obtain ⟨T, hT⟩ := hz'
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
    have := List.all_eq_true.mp h p hp
    simp [hf, hz] at this

theorem frel_cons {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (hR : FRel O P Γ vs1 vs2)
    {y : Id} {T : Ty} (hT : isFnVar ((y, T) :: Γ) y = false) (v : Value) :
    FRel O P ((y, T) :: Γ) (.Binding y v :: vs1) (.Binding y v :: vs2) := by
  refine ⟨fun x hx => ?_, fun x Ts U hx hU w1 hw => ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp [lookup_var]
    · simp only [lookup_var, hxy, dite_false]
      refine hR.1 x ?_
      simpa [isFnVar, ibVarTy, hxy] using hx
  · by_cases hxy : x = y
    · subst hxy
      simp [isFnVar, ibVarTy] at hT hx
      rw [hx] at hT; simp at hT
    · simp only [ibVarTy, hxy, if_false] at hx
      simp only [lookup_var, hxy, dite_false] at hw ⊢
      exact hR.2 x Ts U hx hU w1 hw

/-- Arguments of `ibArgs` have values of their types. -/
theorem ibArgs_ibv {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding} {n : Int}
    (hE : IBEnv Γ vs) (hF : IBFEnv O O.answer P Γ vs) : ∀ {as : List Expr} {Ts : List Ty} {xs : List Value},
      ibArgs Γ as Ts = true → eval_list O P true n (.Env tys vs) as = .Ok xs → List.Forall₂ IBV Ts xs
  | [], [], xs, _, h => by rw [eval_list] at h; cases h; exact .nil
  | [], _ :: _, _, h, _ => by simp [ibArgs] at h
  | _ :: _, [], _, h, _ => by simp [ibArgs] at h
  | a :: as, T :: Ts, xs, h, hl => by
    simp only [ibArgs, Bool.and_eq_true] at h
    obtain ⟨hT, -⟩ := ibSame_spec h.1
    rw [eval_list] at hl
    split at hl
    · rename_i w hw
      split at hl
      · rename_i ws hws
        cases hl
        exact .cons (eval_primTy hT hE hF (by rw [eval_with_answer]; exact hw)) (ibArgs_ibv hE hF h.2 hws)
      all_goals cases hl
    all_goals cases hl

theorem fcOk_app {Γ : List (Id × Ty)} {c : Expr} {args : List Expr}
    (h : fcOk Γ (.Application c args) = true) : fcOkL Γ args = true ∧
    ((∃ f Ts U, c = .Variable f ∧ ibVarTy Γ f = some (.FunctionType Ts U) ∧ intOrBool U = true ∧
      ibArgs Γ args Ts = true) ∨ fcOk Γ c = true) := by
  cases c
  case Variable f =>
    rw [fcOk.eq_def] at h
    simp only [Bool.and_eq_true] at h
    refine ⟨h.2, ?_⟩
    have h1 := h.1
    split at h1
    · rename_i Ts U hf
      simp only [Bool.and_eq_true] at h1
      exact .inl ⟨f, Ts, U, rfl, hf, h1.1, h1.2⟩
    · rename_i hf
      refine .inr ?_
      simp only [fcOk, Bool.not_eq_true', isFnVar]
      all_goals (split <;> first | rfl | (rename_i Ts U h'; exact absurd h' (hf Ts U)))
  all_goals
    rw [fcOk.eq_def] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.2, .inr h.1⟩
end

set_option hygiene false in
/-- A value that the first evaluation finds (`heq`) is eventually found by the second. -/
macro "fc_absorb " heq:ident : tactic => `(tactic| first
  | refine absorb (IH _ (by omega) (by assumption) _ $heq) ?_
  | refine absorb (ev_int (IH _ (by omega) (by assumption)) _ $heq) ?_
  | refine absorb (ev_bool (IH _ (by omega) (by assumption)) _ $heq) ?_
  | refine absorb (ev_rm (IH _ (by omega) (by assumption)) _ $heq) ?_
  | refine absorb (ev_string (IH _ (by omega) (by assumption)) _ $heq) ?_
  | refine absorb (ev_set (IH _ (by omega) (by assumption)) _ $heq) ?_
  | refine absorb (ev_bag (IH _ (by omega) (by assumption)) _ $heq) ?_
  | refine absorb (ev_list (fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
      (fcOkL_mem (by assumption) a ha)) _ $heq) ?_
  | refine absorb (ev_and (fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
      (fcOkL_mem (by assumption) a ha)) _ $heq) ?_
  | refine absorb (ev_or (fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
      (fcOkL_mem (by assumption) a ha)) _ $heq) ?_
  | refine absorb (ev_bag_entries hO _ (fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨IH k (by omega) (fcOkP_mem (by assumption) k c hm).1,
        IH c (by omega) (fcOkP_mem (by assumption) k c hm).2⟩) _ $heq) ?_
  | refine absorb (ev_map_entries hO _ (fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨IH k (by omega) (fcOkP_mem (by assumption) k c hm).1,
        IH c (by omega) (fcOkP_mem (by assumption) k c hm).2⟩) _ $heq) ?_
  | refine absorb (construct_ok (vs2 := vs2) hO $heq) ?_
  | refine absorb ⟨n, fun m hm => (call_mono_all hO hm _ _ _ _).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (apply_mono_all hO hm _ _).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (value_eq_mono_all hO hm _ _).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (eval_mono_all hO (show n - 1 ≤ m - 1 by omega) _ _).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_set_insert hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_set_insert_all hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_set_contains' hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_subset' hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_set_filter hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_bag_get' hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_bag_set hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_bag_merge hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_bag_add_all hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_map_get' hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_map_put hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_map_without hO (hve m hm)).ok $heq⟩ ?_
  | refine absorb ⟨n, fun m hm => (le_map_take hO (hve m hm)).ok $heq⟩ ?_)

set_option hygiene false in
/-- Splits the first evaluation `hv` along its matches, absorbing each value that it finds. -/
macro "fc_split" : tactic => `(tactic| repeat' (first
  | (cases hv; done)
  | (split at hv <;> (try (rename_i heq; fc_absorb heq; try clear heq)))))

set_option hygiene false in
/-- The case of an expression whose subexpressions are evaluated in the same environment. -/
macro "fc_generic" : tactic => `(tactic| (
  simp only [fcOk, Bool.and_eq_true] at hok
  try casesm* _ ∧ _
  rw [eval] at hv
  try simp only [env_types] at hv
  fc_split
  all_goals (try fc_absorb hv)))

set_option hygiene false in
/-- Closes the second evaluation with the values that it eventually finds. -/
macro "fc_close" : tactic => `(tactic| (
  refine ⟨n, fun m hm => ?_⟩
  intros
  try dsimp only at *
  rw [eval]
  try simp only [env_types] at *
  try have hm0 : 0 < m := by omega
  clear ih IH
  try casesm* _ ∧ _
  try subst_vars
  simp_all))

section
variable {O : Oracle} {P : Program}

set_option maxHeartbeats 8000000 in
/-- Bodies of `fcOk`, in environments of `FRel`, eventually have the values that they have in
the first. -/
theorem fc_congr_s (hO : O.Sound) : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ Γ, fcOk Γ e = true →
    ∀ tys vs1 vs2, IBEnv Γ vs1 → IBFEnv O O.answer P Γ vs1 → FRel O P Γ vs1 vs2 →
    ∀ n v, eval O P true n (.Env tys vs1) e = .Ok v →
      ∃ N, ∀ m, N ≤ m → eval O P true m (.Env tys vs2) e = .Ok v := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs Γ hok tys vs1 vs2 hE hF hR n v hv
    have IH : ∀ a, sizeOf a < s → fcOk Γ a = true →
        EvTo (eval O P true n (.Env tys vs1) a) (fun m => eval O P true m (.Env tys vs2) a) :=
      fun a ha hoka w hw => ih a ha Γ hoka tys vs1 vs2 hE hF hR n w hw
    have hve : ∀ m, n ≤ m → ∀ a b, VeLe O P n m a b :=
      fun m hm a b => value_eq_mono_all hO hm a b
    cases e <;> (try simp at hs)
    case Variable x =>
      simp only [fcOk, Bool.not_eq_true'] at hok
      refine ⟨0, fun m _ => ?_⟩
      rw [eval] at hv ⊢
      simp only [env_vars] at hv ⊢
      rw [← hR.1 x hok]; exact hv
    case Lambda _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case Forall _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropAnd _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropOr _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropImplies _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropNot _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropEquals _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropIf _ _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case PropAssume a0 a1 =>
      simp only [fcOk, Bool.and_eq_true] at hok
      obtain ⟨hno, hoka1⟩ := hok
      rw [eval, dite_eq_left_of_eq_true (eq_true rfl)] at hv
      split at hv
      · next ha =>
        obtain ⟨N, hN⟩ := IH a1 (by omega) hoka1 v hv
        refine ⟨N, fun m hm => ?_⟩
        rw [eval, dite_eq_left_of_eq_true (eq_true rfl), ← capture_frel hR hno tys,
          dite_eq_left_of_eq_true (eq_true ha)]
        exact hN m hm
      · split at hv <;> cases hv
    case ExtEquals _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case ExtElementOfSet _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case ExtSubsetOf _ _ =>
      simp only [fcOk] at hok
      exact ⟨0, fun m _ => by rw [eval] at hv ⊢; rw [← capture_frel hR hok tys]; exact hv⟩
    case Let y a b =>
      simp only [fcOk, Bool.and_eq_true] at hok
      obtain ⟨hoka, hokb⟩ := hok
      rw [eval] at hv
      split at hv
      · rename_i w hw
        obtain ⟨N1, h1⟩ := IH a (by omega) hoka w hw
        simp only [env_bind] at hv
        have hE' : IBEnv ((y, letTy Γ a) :: Γ) (.Binding y w :: vs1) := by
          intro x T hx hib w' hw'
          by_cases hxy : x = y
          · subst hxy
            simp only [ibVarTy, if_true, Option.some.injEq] at hx
            simp only [lookup_var, dite_true, Result.Ok.injEq] at hw'
            subst hw' hx
            unfold letTy at hib ⊢
            cases hT : ibTy Γ a with
            | none => simp [hT, isIB] at hib
            | some T0 => exact eval_primTy hT hE hF (by rw [eval_with_answer]; exact hw)
          · simp only [ibVarTy, hxy, if_false] at hx
            simp only [lookup_var, hxy, dite_false] at hw'
            exact hE x T hx hib w' hw'
        have hF' : IBFEnv O O.answer P ((y, letTy Γ a) :: Γ) (.Binding y w :: vs1) := by
          intro x Ts U hx hU w' hw'
          by_cases hxy : x = y
          · subst hxy
            have := letTy_not_fn Γ a x
            simp [isFnVar, hx] at this
          · simp only [ibVarTy, hxy, if_false] at hx
            simp only [lookup_var, hxy, dite_false] at hw'
            exact hF x Ts U hx hU w' hw'
        obtain ⟨N2, h2⟩ := ih b (by omega) _ hokb tys _ _ hE' hF'
          (frel_cons hR (letTy_not_fn Γ a y) w) n v hv
        refine ⟨max N1 N2, fun m hm => ?_⟩
        dsimp only at h1
        rw [eval, h1 m (by omega)]
        simp only [env_bind]
        exact h2 m (by omega)
      all_goals cases hv
    case Application c args =>
      obtain ⟨hargs, hc | hc⟩ := fcOk_app hok
      · -- a call of a captured function
        obtain ⟨f, Ts, U, rfl, hf, hU, hia⟩ := hc
        rw [eval] at hv
        split at hv
        · rename_i u hu
          split at hv
          · rename_i xs hxs
            rw [eval] at hu
            simp only [env_vars] at hu
            obtain ⟨d, hd, hdu⟩ := hR.2 f Ts U hf hU u hu
            obtain ⟨N1, h1⟩ := ev_list (fun a ha => IH a (by have := List.sizeOf_lt_of_mem ha; omega)
              (fcOkL_mem hargs a ha)) xs hxs
            obtain ⟨N2, h2⟩ := hdu n xs v (ibArgs_ibv hE hF hia hxs) hv
            refine ⟨max N1 N2, fun m hm => ?_⟩
            dsimp only at h1
            have hcal : eval O P true m (.Env tys vs2) (.Variable f) = .Ok d := by
              rw [eval]; exact hd
            rw [eval, hcal]
            dsimp only
            rw [h1 m (by omega)]
            exact h2 m (by omega)
          all_goals cases hv
        all_goals cases hv
      · rw [eval] at hv
        fc_split
        all_goals (try fc_absorb hv)
        all_goals fc_close
    all_goals (fc_generic; all_goals fc_close)
end

section
variable {O : Oracle} {P : Program}

theorem fc_congr (hO : O.Sound) {Γ : List (Id × Ty)} {e : Expr} (hok : fcOk Γ e = true)
    {tys : List TypeBinding} {vs1 vs2 : List Binding} (hE : IBEnv Γ vs1)
    (hF : IBFEnv O O.answer P Γ vs1) (hR : FRel O P Γ vs1 vs2) {n : Int} {v : Value}
    (h : eval O P true n (.Env tys vs1) e = .Ok v) :
    ∃ N, ∀ m, N ≤ m → eval O P true m (.Env tys vs2) e = .Ok v :=
  fc_congr_s hO _ e (Nat.lt_succ_self _) Γ hok tys vs1 vs2 hE hF hR n v h

/-- Integer and Boolean parameters bound to the same arguments keep `FRel`. -/
theorem frel_bind {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : FRel O P Γ vs1 vs2) :
    ∀ {ids : List Id} {xs : List Value} {Ts : List Ty} {bs : List Binding},
      (∀ T ∈ Ts, NoFnTy (baseTy T)) → xs.length = Ts.length → bind_all ids xs = .Ok bs →
        FRel O P (ibCtx ids Ts ++ Γ) (append_env bs vs1) (append_env bs vs2)
  | [], [], _, bs, _, _, hb => by
    rw [bind_all] at hb; cases hb
    cases ‹List Ty› <;> simpa [ibCtx, append_env] using h
  | [], _ :: _, _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bind_all] at hb
  | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: ids, v :: xs, T :: Ts, bs, hT, hl, hb => by
    rw [bind_all] at hb
    split at hb
    · rename_i bs' hbs
      cases hb
      simp only [ibCtx, List.cons_append, append_env]
      have hnf : isFnVar ((x, baseTy T) :: (ibCtx ids Ts ++ Γ)) x = false := by
        have := hT T (.head _)
        simp only [isFnVar, ibVarTy, if_true]
        split
        · rename_i As B hAB
          first | exact absurd hAB (this As B) | exact absurd hAB.symm (this As B) | exact absurd (Option.some.inj hAB) (this As B)
        · rfl
      exact frel_cons (frel_bind h (fun U hU => hT U (.tail _ hU)) (by simpa using hl) hbs)
        hnf v
    · cases hb
    · cases hb

/-- The closures of a lambda of `fcOk` that capture environments of `FRel` eventually have the
values of the first at integers and Booleans of the types of its parameters. -/
theorem apply_fc_congr (hO : O.Sound) {Γ : List (Id × Ty)} {Ts : List Ty}
    {ps : List Param} {b : Expr} {vs1 vs2 : List Binding}
    (hok : fcOk (ibCtx (param_ids ps) Ts ++ Γ) b = true)
    (hE : IBEnv Γ vs1) (hF : IBFEnv O O.answer P Γ vs1) (hR : FRel O P Γ vs1 vs2)
    (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T)) {xs : List Value}
    (hxs : List.Forall₂ (fun x T => IBV (baseTy T) x) xs Ts) {n : Int} {r : Value}
    (h : apply O P true n (.ClosureV ps b (.Env [] vs1)) xs = .Ok r) :
    ∃ N, ∀ m, N ≤ m → apply O P true m (.ClosureV ps b (.Env [] vs2)) xs = .Ok r := by
  have hl : xs.length = Ts.length := List.Forall₂.length_eq hxs
  rw [apply] at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · rename_i bs hbs
      obtain ⟨N, hN⟩ := fc_congr hO hok (ibEnv_bindV hE hxs hbs) (ibfEnv_bind hF hTs hl hbs)
        (frel_bind hR hTs hl hbs) h
      refine ⟨max (N + 1) 1, fun m hm => ?_⟩
      rw [apply, dif_neg (by omega), hbs]
      exact hN (m - 1) (by omega)
    · cases h
    · cases h

/-- In a program that compares functions by their values, the closures of a lambda of `fcOk`
whose body is of `ibTy`, of integer and Boolean parameters, that capture environments of `FRel`
either way, have the same code. -/
theorem lamCode_fc_congr (hO : O.Sound) (hX : IsExt P) {Γ : List (Id × Ty)} {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {vs1 vs2 : List Binding}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b = some (baseTy U))
    (hok : fcOk (ibCtx (param_ids ps) Ts ++ Γ) b = true)
    (hE1 : IBEnv Γ vs1) (hF1 : IBFEnv O O.answer P Γ vs1) (hE2 : IBEnv Γ vs2) (hF2 : IBFEnv O O.answer P Γ vs2)
    (hR12 : FRel O P Γ vs1 vs2) (hR21 : FRel O P Γ vs2 vs1)
    (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T)) :
    lamCode O P (.ClosureV ps b (.Env [] vs1)) = lamCode O P (.ClosureV ps b (.Env [] vs2)) := by
  have hA := ib_erase_all _ hpi
  have hab : ∀ vs, IBEnv Γ vs → IBFEnv O O.answer P Γ vs →
      ABase O P (erase_all (param_types ps)) (.ClosureV ps b (.Env [] vs)) := by
    intro vs hE hF
    refine ⟨hA, by simp [ptypes, env_types, resolve_all_empty hO], fun xs hxs a ⟨n, ha⟩ => ?_⟩
    have := lam_ib_result hO hpi hpe hU hE hF hTs hxs ha
    generalize baseTy U = B at this
    cases B <;> cases a <;> simp_all [IBV, BaseV]
  have has : ∀ vs vs', IBEnv Γ vs → IBFEnv O O.answer P Γ vs → FRel O P Γ vs vs' → ∀ xs,
      O.have_types P noEnv xs (erase_all (param_types ps)) = true → ∀ a,
      Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs)) xs a →
      Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs')) xs a := by
    intro vs vs' hE hF hR xs hxs a ⟨n, ha⟩
    obtain ⟨N, hN⟩ := apply_fc_congr hO hok hE hF hR hTs (args_ib hO hpi hpe hxs) ha
    exact ⟨N, hN N le_rfl⟩
  have alike : ∀ vs vs', IBEnv Γ vs → IBFEnv O O.answer P Γ vs → IBEnv Γ vs' → IBFEnv O O.answer P Γ vs' →
      FRel O P Γ vs vs' → FRel O P Γ vs' vs →
      Alike O P noEnv (erase_all (param_types ps)) (.ClosureV ps b (.Env [] vs))
        (.ClosureV ps b (.Env [] vs')) := by
    intro vs vs' hE hF hE' hF' hR hR' xs hxs
    by_cases hx : ∃ a, Inox.Bridge.Has O P (.ClosureV ps b (.Env [] vs)) xs a
    · obtain ⟨a, ha⟩ := hx
      exact .inr ⟨a, a, ha, has vs vs' hE hF hR xs hxs a ha,
        (value_eq_base' hO ((hab vs hE hF).2.2 xs hxs a ha) a).2 rfl⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩,
        fun a ha => hx ⟨a, has vs' vs hE' hF' hR' xs hxs a ha⟩⟩
  have h1 := hab vs1 hE1 hF1
  have h2 := hab vs2 hE2 hF2
  have hs : ASame O P (lamNorm P (.ClosureV ps b (.Env [] vs1)))
      (lamNorm P (.ClosureV ps b (.Env [] vs2))) :=
    .step ⟨_, lamNorm_abase hO h1, lamNorm_abase hO h2,
      alike_lamNorm hO (alike vs1 vs2 hE1 hF1 hE2 hF2 hR12 hR21),
      alike_lamNorm hO (alike vs2 vs1 hE2 hF2 hE1 hF1 hR21 hR12)⟩
  unfold lamCode linkCode
  rw [if_pos ⟨hX, _, lamNorm_abase hO h1⟩, if_pos ⟨hX, _, lamNorm_abase hO h2⟩, arep_eq hs]

theorem ibVarTy_map_some {f : Id → Ty} : ∀ {as : List (Id × Id)} {p : Id × Id}, p ∈ as →
    ∃ T, ibVarTy (as.map fun p => (p.1, f p.1)) p.1 = some T
  | [], _, hp => by cases hp
  | q :: as, p, hp => by
    simp only [List.map_cons, ibVarTy]
    split
    · exact ⟨_, rfl⟩
    · rename_i hne
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd rfl hne
      · exact ibVarTy_map_some hp'

/-- The environments that a term whose free variables are among `as` captures from bindings of
`ExtCap` are of `FRel` either way. -/
theorem ext_env_frel (hO : O.Sound) (hX : IsExt P) {τ : Id → Ty} {as : List (Id × Id)} {e : Expr}
    {l1 l2 : List Binding}
    (hl : ∀ p ∈ as, ∃ u d, lookup_var l1 p.1 = .Ok u ∧ lookup_var l2 p.1 = .Ok d ∧
      ExtCap O P τ u d p.1)
    (hfree : ∀ x, occurs_free x e = true → ∃ p ∈ as, p.1 = x) :
    FRel O P (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l1))
      (sort_bindings (trim_vars e [] l2)) ∧
    FRel O P (as.map fun p => (p.1, τ p.1)) (sort_bindings (trim_vars e [] l2))
      (sort_bindings (trim_vars e [] l1)) := by
  have var : ∀ {x T}, ibVarTy (as.map fun p => (p.1, τ p.1)) x = some T →
      τ x = T ∧ ∃ u d, lookup_var l1 x = .Ok u ∧ lookup_var l2 x = .Ok d ∧ ExtCap O P τ u d x := by
    intro x T hx
    obtain ⟨p, hp, rfl, hT⟩ := ibVarTy_map (f := fun p => τ p.1) hx
    exact ⟨hT, hl p hp⟩
  have fnOf : ∀ {x Ts U u d}, τ x = .FunctionType Ts U → ExtCap O P τ u d x →
      ABase O P Ts u ∧
      (∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n u xs = .Ok r → IBV U r) ∧
      lamCode O P d = lamCode O P u := by
    intro x Ts U u d hT hc
    rcases hc with ⟨hi, -⟩ | ⟨Ts', U', hT', -, hA, hF, hc⟩
    · rw [hT] at hi; cases hi
    · rw [hT] at hT'; cases hT'; exact ⟨hA, hF, hc⟩
  -- the variables that aren't function variables have the same values
  have same : ∀ x, isFnVar (as.map fun p => (p.1, τ p.1)) x = false →
      lookup_var (sort_bindings (trim_vars e [] l1)) x =
        lookup_var (sort_bindings (trim_vars e [] l2)) x := by
    intro x hx
    by_cases hfr : occurs_free x e = true
    · rw [Inox.Canon.lookup_sort_trim hfr l1, Inox.Canon.lookup_sort_trim hfr l2]
      obtain ⟨p, hp, rfl⟩ := hfree x hfr
      obtain ⟨u, d, h1, h2, hc⟩ := hl p hp
      rw [h1, h2]
      rcases hc with ⟨-, rfl⟩ | ⟨Ts, U, hTf, -⟩
      · rfl
      · exfalso
        obtain ⟨T, hT⟩ := ibVarTy_map_some (f := τ) hp
        have := (var hT).1
        rw [hTf] at this; subst this
        simp [isFnVar, hT] at hx
    · have e1 : ∀ l, lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck := fun l =>
        Inox.Canon.lookup_not_mem fun v hm =>
          hfr ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
      rw [e1, e1]
  refine ⟨⟨same, fun x Ts U hx hU w hw => ?_⟩,
    ⟨fun x hx => (same x hx).symm, fun x Ts U hx hU w hw => ?_⟩⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    obtain ⟨hT, u, d, h1, h2, hc⟩ := var hx
    rw [h1] at hw; cases hw
    obtain ⟨hA, hF, hc⟩ := fnOf hT hc
    exact ⟨d, by rw [Inox.Canon.lookup_sort_trim hfr l2, h2],
      fun n xs r hxs hr => (ext_decode_ib hO hX hA hF hc).2.1 n xs r hxs hr⟩
  · obtain ⟨hfr, hw⟩ := lookup_trim_ok hw
    obtain ⟨hT, u, d, h1, h2, hc⟩ := var hx
    rw [h2] at hw; cases hw
    obtain ⟨hA, hF, hc⟩ := fnOf hT hc
    exact ⟨u, by rw [Inox.Canon.lookup_sort_trim hfr l1, h1],
      fun n xs r hxs hr => (ext_decode_ib hO hX hA hF hc).2.2 n xs r hxs hr⟩
end

end Inox.Joined
