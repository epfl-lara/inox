import Inox.Joined.LamTR

/-!
# Type checks with more instances

`tcE` gives the same types with any list of instances that has, for every instance of `GT`, one
with the same parameter and result types up to erasure (`InstAgree`). In particular a list of
instances can be extended (`instAgree_append`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- Every instance that `GT` finds, `GT'` finds as well, with the same types up to erasure. -/
def InstAgree (GT GT' : List (Id × List Ty × List Ty × Ty)) : Prop :=
  ∀ g tps Ts U, findInst GT g tps = some (Ts, U) →
    ∃ Ts' U', findInst GT' g tps = some (Ts', U') ∧ erase_all Ts' = erase_all Ts ∧ erase U' = erase U

theorem instAgree_refl (GT : List (Id × List Ty × List Ty × Ty)) : InstAgree GT GT :=
  fun _ _ Ts U h => ⟨Ts, U, h, rfl, rfl⟩

theorem findInst_append {GT GT2 : List (Id × List Ty × List Ty × Ty)} {g : Id} {tps : List Ty}
    {r : List Ty × Ty} (h : findInst GT g tps = some r) : findInst (GT ++ GT2) g tps = some r := by
  unfold findInst at h ⊢
  rw [List.find?_append]
  cases hf : GT.find? (fun q => q.1 == g && ebeqs (erase_all q.2.1) tps) with
  | none => simp [hf] at h
  | some q => simpa [hf] using h

theorem instAgree_append (GT GT2 : List (Id × List Ty × List Ty × Ty)) :
    InstAgree GT (GT ++ GT2) :=
  fun _ _ Ts U h => ⟨Ts, U, findInst_append h, rfl, rfl⟩

theorem instAgree_trans {GT1 GT2 GT3 : List (Id × List Ty × List Ty × Ty)}
    (h12 : InstAgree GT1 GT2) (h23 : InstAgree GT2 GT3) : InstAgree GT1 GT3 := by
  intro g tps Ts U h
  obtain ⟨Ts2, U2, h2, e1, e2⟩ := h12 g tps Ts U h
  obtain ⟨Ts3, U3, h3, e3, e4⟩ := h23 g tps Ts2 U2 h2
  exact ⟨Ts3, U3, h3, e3.trans e1, e4.trans e2⟩

theorem invOk_mono {ss : List ADTSort} {GT GT' : List (Id × List Ty × List Ty × Ty)}
    (hA : InstAgree GT GT') {s : Id} {tps : List Ty} (h : invOk ss GT s tps = true) :
    invOk ss GT' s tps = true := by
  unfold invOk at h ⊢
  revert h
  split
  · intro _; rfl
  · intro h
    split at h
    · rename_i Ts B hf
      obtain ⟨Ts', U', hf', e1, e2⟩ := hA _ _ _ _ hf
      rw [hf']; simpa [e1, e2] using h
    · cases h
  · intro h; cases h

theorem ite_mono {p q : Bool} {x : Option Ty} {T : Ty} (hpq : p = true → q = true) :
    (if p = true then x else none) = some T → (if q = true then x else none) = some T := by
  cases p <;> simp_all

set_option hygiene false in
/-- Splits on the type of the subexpression `x` with the instances of `GT`. -/
macro "msub " x:term : tactic => `(tactic| (
  rcases hx : tcE cs ss GT σ Γ $x with _ | X
  on_goal 1 => first
    | (simp [hx, sc1, sc2, isTy] at h; done)
    | (rw [hx] at h; repeat' split at h
       all_goals simp_all [sc1, sc2, isTy])
  on_goal 1 => (rw [tcE_mono hA $x Γ X hx]; rw [hx] at h)))

set_option hygiene false in
/-- Splits on the types of the subexpressions `xs` with the instances of `GT`. -/
macro "mlist " x:term : tactic => `(tactic| (
  rcases hx : tcL cs ss GT σ Γ $x with _ | Xs
  on_goal 1 => first
    | (simp [hx] at h; done)
    | (rw [hx] at h; repeat' split at h
       all_goals simp_all)
  on_goal 1 => (rw [tcL_mono hA $x Γ Xs hx]; rw [hx] at h)))

set_option hygiene false in
/-- Closes a goal whose hypothesis is the goal with the instances of `GT`. -/
macro "mfin" : tactic => `(tactic| first | exact h | simpa using h | simp_all)

variable {cs : List Constructor} {ss : List ADTSort} {σ : List (Id × Ty)}

set_option maxHeartbeats 10000000 in
mutual
/-- The type check gives the same types with instances that agree with those of `GT`. -/
theorem tcE_mono {GT GT' : List (Id × List Ty × List Ty × Ty)} (hA : InstAgree GT GT') :
    ∀ (e : Expr) (Γ : List (Id × Ty)) (T : Ty), tcE cs ss GT σ Γ e = some T →
      tcE cs ss GT' σ Γ e = some T
  | .Assume x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Variable x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .Application x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mlist x1
    all_goals mfin
  | .Forall x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .UninterpretedCall x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .Error, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .CharLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .BVLiteral x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .IntegerLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .FractionLiteral x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .FPLiteral x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .BooleanLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .StringLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .UnitLiteral, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .RoundNearestTiesToEven, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .RoundNearestTiesToAway, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .RoundTowardPositive, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .RoundTowardNegative, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .RoundTowardZero, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .IsConstructor x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .ADTSelector x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .Equals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .And x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mlist x0
    all_goals mfin
  | .Or x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mlist x0
    all_goals mfin
  | .Implies x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Not x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .StringConcat x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .SubString x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .StringLength x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .Plus x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Minus x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .UMinus x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .Times x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Division x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Remainder x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Modulo x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .LessThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .GreaterThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .LessEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .GreaterEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVNot x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .BVAnd x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVOr x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVXor x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVShiftLeft x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVAShiftRight x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVLShiftRight x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BVNarrowingCast x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .BVWideningCast x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .BVUnsignedToSigned x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .BVSignedToUnsigned x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .BVToInt x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .IntToBV x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x2
    all_goals mfin
  | .FPEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPAdd x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .FPSub x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .FPUMinus x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPMul x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .FPDiv x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .FPAbs x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPMax x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPMin x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPRound x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .Sqrt x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPCast x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x2
    all_goals msub x3
    all_goals mfin
  | .FPFromBinary x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x2
    all_goals mfin
  | .FPToBV x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x2
    all_goals msub x3
    all_goals mfin
  | .FPToReal x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPLessThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPGreaterThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPLessEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPGreaterEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .FPIsZero x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPIsInfinite x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPIsNaN x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPIsNegative x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPIsPositive x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPIsNormal x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FPIsSubnormal x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .Tuple x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mlist x0
    all_goals mfin
  | .TupleSelect x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals mfin
  | .FiniteSet x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mlist x0
    all_goals mfin
  | .SetAdd x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .ElementOfSet x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .SubsetOf x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .SetIntersection x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .SetUnion x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .SetDifference x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BagAdd x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .MultiplicityInBag x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BagIntersection x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BagUnion x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .BagDifference x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .MapApply x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals mfin
  | .MapUpdated x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .MapMerge x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x2
    all_goals mfin
  | .PropAnd x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .PropOr x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .PropImplies x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .PropNot x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .PropEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .PropIf x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .ExtEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .ExtElementOfSet x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .ExtSubsetOf x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals mfin
  | .Let y v b, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub v
    exact tcE_mono hA b _ T h
  | .IfExpr c t f, Γ, T, h => by
    simp only [tcE] at h ⊢
    split at h
    · rename_i hc
      have hc' : isTy .BooleanType (tcE cs ss GT' σ Γ c) = true := by
        cases hx : tcE cs ss GT σ Γ c with
        | none => simp [hx, isTy] at hc
        | some X => rw [tcE_mono hA c Γ X hx]; rw [hx] at hc; exact hc
      rw [ite_eq_left hc']
      split at h
      · rename_i he; rw [ite_eq_left he]; exact tcE_mono hA f Γ T h
      · rename_i he; rw [ite_eq_right he]
        split at h
        · rename_i hf; rw [ite_eq_left hf]; exact tcE_mono hA t Γ T h
        · rename_i hf; rw [ite_eq_right hf]
          msub t
          all_goals msub f
          all_goals mfin
    · cases h
  | .Lambda ps b, Γ, T, h => by
    simp only [tcE] at h ⊢
    rcases hx : tcE cs ss GT σ ((param_ids ps).zip (erase_all ((param_types ps).map
      (esubst fun x => σ.lookup x))) ++ Γ) b with _ | X
    · simp [hx] at h
    · rw [tcE_mono hA b _ X hx]; rw [hx] at h; exact h
  | .ADT c tps args, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist args
    all_goals (
      revert h
      split
      · split
        · exact ite_mono fun hc => by
            simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨invOk_mono hA hc.1.1, hc.1.2⟩, hc.2⟩
        · exact id
      · exact id)
  | .FPFMA x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h ⊢
    all_goals msub x0
    all_goals msub x1
    all_goals msub x3
    all_goals msub x2
    all_goals mfin
  | .FunctionInvocation g tps args, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist args
    all_goals (
      rcases hf : findInst GT g (erase_all (tps.map (esubst fun x => σ.lookup x))) with _ | ⟨Ts, U⟩
      · simp [hf] at h
      · obtain ⟨Ts', U', hf', e1, e2⟩ := hA _ _ _ _ hf
        rw [hf']; rw [hf] at h; simpa [e1, e2] using h)
  | .FiniteBag es base, Γ, T, h => by
    simp only [tcE] at h ⊢
    cases hp : tcP cs ss GT σ Γ (erase (esubst (fun x => σ.lookup x) base)) .IntegerType es
    · simp [hp] at h
    · rw [tcP_mono hA es Γ _ _ hp]; simpa [hp] using h
  | .FiniteMap es d kt vt, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub d
    all_goals (
      cases hp : tcP cs ss GT σ Γ (erase (esubst (fun x => σ.lookup x) kt))
        (erase (esubst (fun x => σ.lookup x) vt)) es
      · simp [hp] at h
      · rw [tcP_mono hA es Γ _ _ hp]; simpa [hp] using h)
  | .PropAssume p b, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub b
    all_goals mfin

/-- `tcE_mono` for pairs. -/
theorem tcP_mono {GT GT' : List (Id × List Ty × List Ty × Ty)} (hA : InstAgree GT GT') :
    ∀ (es : List ExprPair) (Γ : List (Id × Ty)) (K V : Ty), tcP cs ss GT σ Γ K V es = true →
      tcP cs ss GT' σ Γ K V es = true
  | [], _, _, _, _ => rfl
  | .ExprPair k v :: rest, Γ, K, V, h => by
    simp only [tcP, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    refine ⟨⟨?_, ?_⟩, tcP_mono hA rest Γ K V hr⟩
    · cases hx : tcE cs ss GT σ Γ k with
      | none => simp [hx] at hk
      | some X => rw [tcE_mono hA k Γ X hx]; rw [hx] at hk; exact hk
    · cases hx : tcE cs ss GT σ Γ v with
      | none => simp [hx] at hv
      | some X => rw [tcE_mono hA v Γ X hx]; rw [hx] at hv; exact hv

/-- `tcE_mono` for lists. -/
theorem tcL_mono {GT GT' : List (Id × List Ty × List Ty × Ty)} (hA : InstAgree GT GT') :
    ∀ (es : List Expr) (Γ : List (Id × Ty)) (Ts : List Ty), tcL cs ss GT σ Γ es = some Ts →
      tcL cs ss GT' σ Γ es = some Ts
  | [], _, _, h => h
  | e :: rest, Γ, Ts, h => by
    simp only [tcL] at h ⊢
    msub e
    all_goals mlist rest
    all_goals mfin
end

end Inox.Joined
