module

public import Inox.Joined.LamTR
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
# Type checks with more instances, and up to erasure

`tcE` gives the same types with any list of instances that has, for every instance of `GT`, one
with the same parameter and result types up to erasure (`InstAgree`). In particular a list of
instances can be extended (`instAgree_append`). The same holds of the types that stand for type
parameters (`SubstAgree`) and of those of the variables (`CtxAgree`): the check only reads them up
to erasure (`tcE_mono_of`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- Every instance that `GT` finds, `GT'` finds as well, with the same types up to erasure. -/
def InstAgree (GT GT' : List (Callee × List Ty × List Ty × Ty)) : Prop :=
  ∀ k tps Ts U, findK GT k tps = some (Ts, U) →
    ∃ Ts' U', findK GT' k tps = some (Ts', U') ∧ erase_all Ts' = erase_all Ts ∧ erase U' = erase U

/-- `InstAgree` at an instance of a function of the program. -/
theorem InstAgree.fn {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    {g : Id} {tps Ts : List Ty} {U : Ty} (h : findInst GT g tps = some (Ts, U)) :
    ∃ Ts' U', findInst GT' g tps = some (Ts', U') ∧ erase_all Ts' = erase_all Ts ∧
      erase U' = erase U :=
  hA _ _ _ _ h

/-- `InstAgree` at an instance of an uninterpreted function. -/
theorem InstAgree.interp {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    {f : Id} {tps Ts : List Ty} {U : Ty} (h : findInterp GT f tps = some (Ts, U)) :
    ∃ Ts' U', findInterp GT' f tps = some (Ts', U') ∧ erase_all Ts' = erase_all Ts ∧
      erase U' = erase U :=
  hA _ _ _ _ h

theorem instAgree_refl (GT : List (Callee × List Ty × List Ty × Ty)) : InstAgree GT GT :=
  fun _ _ Ts U h => ⟨Ts, U, h, rfl, rfl⟩

theorem findK_append {GT GT2 : List (Callee × List Ty × List Ty × Ty)} {g : Callee} {tps : List Ty}
    {r : List Ty × Ty} (h : findK GT g tps = some r) : findK (GT ++ GT2) g tps = some r := by
  unfold findK at h ⊢
  rw [List.find?_append]
  cases hf : GT.find? (fun q => q.1 == g && ebeqs (erase_all q.2.1) tps) with
  | none => simp [hf] at h
  | some q => simpa [hf] using h

theorem instAgree_append (GT GT2 : List (Callee × List Ty × List Ty × Ty)) :
    InstAgree GT (GT ++ GT2) :=
  fun _ _ Ts U h => ⟨Ts, U, findK_append h, rfl, rfl⟩

theorem findInst_append {GT GT2 : List (Callee × List Ty × List Ty × Ty)} {g : Id} {tps : List Ty}
    {r : List Ty × Ty} (h : findInst GT g tps = some r) : findInst (GT ++ GT2) g tps = some r :=
  findK_append h

theorem instAgree_trans {GT1 GT2 GT3 : List (Callee × List Ty × List Ty × Ty)}
    (h12 : InstAgree GT1 GT2) (h23 : InstAgree GT2 GT3) : InstAgree GT1 GT3 := by
  intro g tps Ts U h
  obtain ⟨Ts2, U2, h2, e1, e2⟩ := h12 g tps Ts U h
  obtain ⟨Ts3, U3, h3, e3, e4⟩ := h23 g tps Ts2 U2 h2
  exact ⟨Ts3, U3, h3, e3.trans e1, e4.trans e2⟩

theorem invOk_mono {ss : List ADTSort} {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (hA : InstAgree GT GT') {s : Id} {tps : List Ty} (h : invOk ss GT s tps = true) :
    invOk ss GT' s tps = true := by
  unfold invOk at h ⊢
  revert h
  split
  · intro _; rfl
  · intro h
    split at h
    · rename_i Ts B hf
      obtain ⟨Ts', U', hf', e1, e2⟩ := hA.fn hf
      rw [hf']; simpa [e1, e2] using h
    · cases h
  · intro h; cases h

theorem eqOk_mono {ss : List ADTSort} {GT GT' : List (Callee × List Ty × List Ty × Ty)}
    (hA : InstAgree GT GT') {s : Id} {tps Fs : List Ty} (h : eqOk ss GT s tps Fs = true) :
    eqOk ss GT' s tps Fs = true := by
  unfold eqOk at h ⊢
  revert h
  split
  · intro _; rfl
  · intro h
    split at h
    · rename_i Ts B hf
      obtain ⟨Ts', U', hf', e1, e2⟩ := hA.fn hf
      rw [hf']; simpa [e1, e2] using h
    · cases h
  · intro h; cases h

theorem ite_mono {p q : Bool} {x : Option Ty} {T : Ty} (hpq : p = true → q = true) :
    (if p = true then x else none) = some T → (if q = true then x else none) = some T := by
  cases p <;> simp_all

/-- `σ` and `σ'` give the same types up to erasure. -/
def SubstAgree (σ σ' : List (Id × Ty)) : Prop :=
  ∀ T : Ty, erase (esubst (fun x => σ'.lookup x) T) = erase (esubst (fun x => σ.lookup x) T)

theorem substAgree_refl (σ : List (Id × Ty)) : SubstAgree σ σ := fun _ => rfl

theorem SubstAgree.all {σ σ' : List (Id × Ty)} (h : SubstAgree σ σ') : ∀ Ts : List Ty,
    erase_all (Ts.map (esubst fun x => σ'.lookup x)) =
      erase_all (Ts.map (esubst fun x => σ.lookup x))
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all, h T, h.all Ts]

/-- `Γ'` gives the variables of `Γ` their types up to erasure, and types whose related values are
the same where those of `Γ` are. -/
def CtxAgree (Γ Γ' : List (Id × Ty)) : Prop :=
  ∀ x T, ibVarTy Γ x = some T → ∃ T', ibVarTy Γ' x = some T' ∧ erase T' = erase T ∧
    ∀ ss E V, eqTy ss E V T = true → eqTy ss E V T' = true

theorem ctxAgree_refl (Γ : List (Id × Ty)) : CtxAgree Γ Γ := fun _ T h => ⟨T, h, rfl, fun _ _ _ => id⟩

theorem CtxAgree.cons {Γ Γ' : List (Id × Ty)} (h : CtxAgree Γ Γ') (p : Id × Ty) :
    CtxAgree (p :: Γ) (p :: Γ') := by
  intro x T hx
  obtain ⟨y, U⟩ := p
  simp only [ibVarTy] at hx ⊢
  by_cases hxy : x = y
  · rw [ite_eq_left hxy] at hx ⊢
    exact ⟨T, hx, rfl, fun _ _ _ => id⟩
  · rw [ite_eq_right hxy] at hx ⊢
    exact h x T hx

theorem CtxAgree.append {Γ Γ' : List (Id × Ty)} (h : CtxAgree Γ Γ') : ∀ l : List (Id × Ty),
    CtxAgree (l ++ Γ) (l ++ Γ')
  | [] => h
  | p :: l => (h.append l).cons p

/-- The types of a context without their refinements. -/
theorem ctxAgree_erase : ∀ Γ : List (Id × Ty), CtxAgree Γ (Γ.map fun p => (p.1, erase p.2))
  | [] => fun _ _ h => by simp [ibVarTy] at h
  | (y, U) :: Γ => fun x T hx => by
    simp only [List.map_cons, ibVarTy] at hx ⊢
    by_cases hxy : x = y
    · rw [ite_eq_left hxy] at hx ⊢
      cases hx; exact ⟨erase U, rfl, erase_erase U, fun _ _ _ => eqTy_erase⟩
    · rw [ite_eq_right hxy] at hx ⊢
      exact ctxAgree_erase Γ x T hx

theorem ctxVars_mono {Γ Γ' : List (Id × Ty)} (h : CtxAgree Γ Γ') {e : Expr}
    (he : ctxVars Γ e = true) : ctxVars Γ' e = true := by
  simp only [ctxVars, List.all_eq_true] at he ⊢
  intro z hz
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (he z hz)
  obtain ⟨T', hT', -⟩ := h z T hT
  simp [hT']

theorem eqVars_mono {cs : List Constructor} {ss : List ADTSort} {Γ Γ' : List (Id × Ty)}
    (h : CtxAgree Γ Γ') {e : Expr} (he : eqVars cs ss Γ e = true) : eqVars cs ss Γ' e = true := by
  simp only [eqVars, List.all_eq_true] at he ⊢
  intro z hz
  have := he z hz
  split at this
  · rename_i T hT
    obtain ⟨T', hT', -, hq⟩ := h z T hT
    rw [hT']; exact hq _ _ _ this
  · cases this

set_option hygiene false in
/-- Splits on the type of the subexpression `x` with the instances of `GT`. -/
macro "msub " x:term : tactic => `(tactic| (
  rcases hx : tcE cs ss GT σ Γ $x with _ | X
  on_goal 1 => first
    | (simp [hx, sc1, sc2, isTy] at h; done)
    | (rw [hx] at h; repeat' split at h
       all_goals simp_all [sc1, sc2, isTy])
  on_goal 1 => (rw [tcE_mono_of hA hσ $x hC X hx]; rw [hx] at h)))

set_option hygiene false in
/-- Splits on the types of the subexpressions `xs` with the instances of `GT`. -/
macro "mlist " x:term : tactic => `(tactic| (
  rcases hx : tcL cs ss GT σ Γ $x with _ | Xs
  on_goal 1 => first
    | (simp [hx] at h; done)
    | (rw [hx] at h; repeat' split at h
       all_goals simp_all)
  on_goal 1 => (rw [tcL_mono_of hA hσ $x hC Xs hx]; rw [hx] at h)))

set_option hygiene false in
/-- Closes a goal whose hypothesis is the goal with the instances of `GT`. -/
macro "mfin" : tactic => `(tactic| first | exact h | simpa using h | simp_all)

variable {cs : List Constructor} {ss : List ADTSort} {σ σ' : List (Id × Ty)}

set_option maxHeartbeats 10000000 in
mutual
/-- The type check gives the same types with instances, types for type parameters and types of
variables that agree up to erasure. -/
theorem tcE_mono_of {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    (hσ : SubstAgree σ σ') :
    ∀ (e : Expr) {Γ Γ' : List (Id × Ty)} (_ : CtxAgree Γ Γ') (T : Ty), tcE cs ss GT σ Γ e = some T →
      tcE cs ss GT' σ' Γ' e = some T
  | .Assume x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Variable x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨U', hU', e, -⟩ := hC x0 U hU
    rw [hU', Option.map_some, e]
  | .Application x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mlist x1
    mfin
  | .Forall x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .UninterpretedCall g tps args, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ.all]
    mlist args
    (
      rcases hf : findInterp GT g (erase_all (tps.map (esubst fun x => σ.lookup x))) with _ | ⟨Ts, U⟩
      · simp [hf] at h
      · obtain ⟨Ts', U', hf', e1, e2⟩ := hA.interp hf
        rw [hf']; rw [hf] at h; simpa [e1, e2] using h)
  | .Error, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .CharLiteral x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .BVLiteral x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .IntegerLiteral x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .FractionLiteral x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .FPLiteral x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .BooleanLiteral x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .StringLiteral x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .UnitLiteral, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundNearestTiesToEven, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundNearestTiesToAway, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundTowardPositive, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundTowardNegative, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .RoundTowardZero, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mfin
  | .IsConstructor x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .ADTSelector x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Equals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .And x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .Or x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .Implies x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Not x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .StringConcat x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SubString x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .StringLength x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Plus x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Minus x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .UMinus x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Times x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Division x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Remainder x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Modulo x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .LessThan x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .GreaterThan x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .LessEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .GreaterEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVNot x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVAnd x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVOr x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVXor x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVShiftLeft x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVAShiftRight x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVLShiftRight x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BVNarrowingCast x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVWideningCast x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVUnsignedToSigned x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVSignedToUnsigned x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .BVToInt x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .IntToBV x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    mfin
  | .FPEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPAdd x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPSub x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPUMinus x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPMul x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPDiv x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .FPAbs x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPMax x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPMin x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPRound x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .Sqrt x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPCast x0 x1 x2 x3, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    msub x3
    mfin
  | .FPFromBinary x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    mfin
  | .FPToBV x0 x1 x2 x3, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x2
    msub x3
    mfin
  | .FPToReal x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPLessThan x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPGreaterThan x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPLessEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPGreaterEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .FPIsZero x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsInfinite x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsNaN x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsNegative x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsPositive x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsNormal x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FPIsSubnormal x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .Tuple x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    mlist x0
    mfin
  | .TupleSelect x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    mfin
  | .FiniteSet x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ x1]
    mlist x0
    mfin
  | .SetAdd x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .ElementOfSet x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SubsetOf x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SetIntersection x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SetUnion x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .SetDifference x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagAdd x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .MultiplicityInBag x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagIntersection x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagUnion x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .BagDifference x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .MapApply x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    mfin
  | .MapUpdated x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .MapMerge x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x2
    mfin
  | .PropAnd x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .PropOr x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .PropImplies x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .PropNot x0, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .PropEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .PropIf x0 x1 x2, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .ExtEquals x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .ExtElementOfSet x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .ExtSubsetOf x0 x1, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    exact ite_mono (ctxVars_mono hC) h
  | .Let y v b, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub v
    exact tcE_mono_of hA hσ b (hC.cons _) T h
  | .IfExpr c t f, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    split at h
    · rename_i hc
      have hc' : isTy .BooleanType (tcE cs ss GT' σ' Γ' c) = true := by
        cases hx : tcE cs ss GT σ Γ c with
        | none => simp [hx, isTy] at hc
        | some X => rw [tcE_mono_of hA hσ c hC X hx]; rw [hx] at hc; exact hc
      rw [ite_eq_left hc']
      split at h
      · rename_i he; rw [ite_eq_left he]; exact tcE_mono_of hA hσ f hC T h
      · rename_i he; rw [ite_eq_right he]
        split at h
        · rename_i hf; rw [ite_eq_left hf]; exact tcE_mono_of hA hσ t hC T h
        · rename_i hf; rw [ite_eq_right hf]
          msub t
          msub f
          mfin
    · cases h
  | .Lambda ps b, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ.all]
    rcases hx : tcE cs ss GT σ ((param_ids ps).zip (erase_all ((param_types ps).map
      (esubst fun x => σ.lookup x))) ++ Γ) b with _ | X
    · simp [hx] at h
    · rw [tcE_mono_of hA hσ b (hC.append _) X hx]; rw [hx] at h; exact h
  | .ADT c tps args, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ.all]
    mlist args
    (
      revert h
      split
      · split
        · exact ite_mono fun hc => by
            simp only [Bool.and_eq_true] at hc ⊢; exact ⟨⟨⟨invOk_mono hA hc.1.1.1, eqOk_mono hA hc.1.1.2⟩, hc.1.2⟩, hc.2⟩
        · exact id
      · exact id)
  | .FPFMA x0 x1 x2 x3, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    msub x0
    msub x1
    msub x3
    msub x2
    mfin
  | .FunctionInvocation g tps args, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ.all]
    mlist args
    (
      rcases hf : findInst GT g (erase_all (tps.map (esubst fun x => σ.lookup x))) with _ | ⟨Ts, U⟩
      · simp [hf] at h
      · obtain ⟨Ts', U', hf', e1, e2⟩ := hA.fn hf
        rw [hf']; rw [hf] at h; simpa [e1, e2] using h)
  | .FiniteBag es base, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ base]
    cases hp : tcP cs ss GT σ Γ (erase (esubst (fun x => σ.lookup x) base)) .IntegerType es
    · simp [hp] at h
    · rw [tcP_mono_of hA hσ es hC _ _ hp]; simpa [hp] using h
  | .FiniteMap es d kt vt, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    rw [hσ kt, hσ vt]
    msub d
    (
      cases hp : tcP cs ss GT σ Γ (erase (esubst (fun x => σ.lookup x) kt))
        (erase (esubst (fun x => σ.lookup x) vt)) es
      · simp [hp] at h
      · rw [tcP_mono_of hA hσ es hC _ _ hp]; simpa [hp] using h)
  | .PropAssume p b, Γ, Γ', hC, T, h => by
    simp only [tcE] at h ⊢
    revert h
    split
    · rename_i hp
      rw [ite_eq_left (eqVars_mono hC hp)]; exact tcE_mono_of hA hσ b hC T
    · intro h; cases h

/-- `tcE_mono_of` for pairs. -/
theorem tcP_mono_of {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    (hσ : SubstAgree σ σ') :
    ∀ (es : List ExprPair) {Γ Γ' : List (Id × Ty)} (_ : CtxAgree Γ Γ') (K V : Ty), tcP cs ss GT σ Γ K V es = true →
      tcP cs ss GT' σ' Γ' K V es = true
  | [], _, _, _, _, _, _ => rfl
  | .ExprPair k v :: rest, Γ, Γ', hC, K, V, h => by
    simp only [tcP, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    refine ⟨⟨?_, ?_⟩, tcP_mono_of hA hσ rest hC K V hr⟩
    · cases hx : tcE cs ss GT σ Γ k with
      | none => simp [hx] at hk
      | some X => rw [tcE_mono_of hA hσ k hC X hx]; rw [hx] at hk; exact hk
    · cases hx : tcE cs ss GT σ Γ v with
      | none => simp [hx] at hv
      | some X => rw [tcE_mono_of hA hσ v hC X hx]; rw [hx] at hv; exact hv

/-- `tcE_mono_of` for lists. -/
theorem tcL_mono_of {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT')
    (hσ : SubstAgree σ σ') :
    ∀ (es : List Expr) {Γ Γ' : List (Id × Ty)} (_ : CtxAgree Γ Γ') (Ts : List Ty), tcL cs ss GT σ Γ es = some Ts →
      tcL cs ss GT' σ' Γ' es = some Ts
  | [], _, _, _, _, h => h
  | e :: rest, Γ, Γ', hC, Ts, h => by
    simp only [tcL] at h ⊢
    msub e
    mlist rest
    mfin
end

/-- The type check gives the same types with instances that agree with those of `GT`. -/
theorem tcE_mono {GT GT' : List (Callee × List Ty × List Ty × Ty)} (hA : InstAgree GT GT') (e : Expr)
    (Γ : List (Id × Ty)) (T : Ty) (h : tcE cs ss GT σ Γ e = some T) :
    tcE cs ss GT' σ Γ e = some T :=
  tcE_mono_of hA (substAgree_refl σ) e (ctxAgree_refl Γ) T h

end Inox.Joined
