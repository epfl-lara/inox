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
    msub x0
    msub x1
    mfin
  | .Variable x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .Application x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mlist x1
    mfin
  | .Forall x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .UninterpretedCall x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .Error, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .CharLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .BVLiteral x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .IntegerLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .FractionLiteral x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .FPLiteral x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .BooleanLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .StringLiteral x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .UnitLiteral, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundNearestTiesToEven, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundNearestTiesToAway, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundTowardPositive, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundTowardNegative, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundTowardZero, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .IsConstructor x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .ADTSelector x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Equals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .And x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .Or x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .Implies x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Not x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .StringConcat x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SubString x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .StringLength x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Plus x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Minus x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .UMinus x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Times x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Division x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Remainder x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Modulo x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .LessThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .GreaterThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .LessEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .GreaterEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVNot x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVAnd x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVOr x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVXor x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVShiftLeft x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVAShiftRight x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVLShiftRight x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVNarrowingCast x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVWideningCast x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVUnsignedToSigned x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVSignedToUnsigned x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVToInt x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .IntToBV x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    mfin
  | .FPEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPAdd x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPSub x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPUMinus x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPMul x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPDiv x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPAbs x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPMax x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPMin x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPRound x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Sqrt x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPCast x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    msub x3
    mfin
  | .FPFromBinary x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    mfin
  | .FPToBV x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    msub x3
    mfin
  | .FPToReal x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPLessThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPGreaterThan x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPLessEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPGreaterEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPIsZero x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsInfinite x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsNaN x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsNegative x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsPositive x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsNormal x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsSubnormal x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Tuple x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .TupleSelect x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FiniteSet x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .SetAdd x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .ElementOfSet x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SubsetOf x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SetIntersection x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SetUnion x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SetDifference x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagAdd x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .MultiplicityInBag x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagIntersection x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagUnion x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagDifference x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .MapApply x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .MapUpdated x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .MapMerge x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .PropAnd x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .PropOr x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .PropImplies x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .PropNot x0, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .PropEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .PropIf x0 x1 x2, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .ExtEquals x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .ExtElementOfSet x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .ExtSubsetOf x0 x1, Γ, T, h => by
    simp only [tcE] at h ⊢
    mfin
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
          msub f
          mfin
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
    (
      revert h
      split
      · split
        · exact ite_mono fun hc => by
            simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨invOk_mono hA hc.1.1, hc.1.2⟩, hc.2⟩
        · exact id
      · exact id)
  | .FPFMA x0 x1 x2 x3, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x3
    msub x2
    mfin
  | .FunctionInvocation g tps args, Γ, T, h => by
    simp only [tcE] at h ⊢
    mlist args
    (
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
    (
      cases hp : tcP cs ss GT σ Γ (erase (esubst (fun x => σ.lookup x) kt))
        (erase (esubst (fun x => σ.lookup x) vt)) es
      · simp [hp] at h
      · rw [tcP_mono hA es Γ _ _ hp]; simpa [hp] using h)
  | .PropAssume p b, Γ, T, h => by
    simp only [tcE] at h ⊢
    msub b
    mfin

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
    mlist rest
    mfin
end

end Inox.Joined
