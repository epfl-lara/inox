/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Eval
import Inox.FEval

namespace Inox.Lowered

open Inox.Semantics

/-! ## Operands that can't get stuck

The operands that the lowering drops or inlines under partial functions (`TotalK`) have values of
their kinds with any fuel, wherever the variables of the context have values of theirs: they
can't get stuck, so the input doesn't get stuck on them where the lowered expression, which
doesn't evaluate them, wouldn't. -/

theorem total_ok {A : Asm} {G G' : Graph} {O O' : Oracle} {P P' : Program} {K : Id → Option Id}
    {C : Codes} {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {B : Int}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} (hΓ : EnvOk G' O' P' K C T Cd B Γ env env')
    {a : Expr} {k : LK} (h : TotalK Γ a k) (fuel : Int) :
    ∃ v, fevalA A G O P fuel env a = .Ok v ∧ Has T Cd k v := by
  induction h with
  | var hx =>
    obtain ⟨v, hl, hk, -⟩ := hΓ _ _ _ hx
    exact ⟨v, by rw [fevalA]; exact hl, hk⟩
  | int n => exact ⟨_, by rw [fevalA], .int n⟩
  | bool b => exact ⟨_, by rw [fevalA], .bool b⟩
  | weaken _ hs ih =>
    obtain ⟨v, hv, hk⟩ := ih
    exact ⟨v, hv, has_sub hs hk⟩
  | plus _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_plus]; rfl, .int _⟩
  | minus _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_minus]; rfl, .int _⟩
  | times _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_times]; rfl, .int _⟩
  | uminus _ iha =>
    obtain ⟨_, ha, hka⟩ := iha
    cases hka
    exact ⟨_, by rw [fevalA]; simp only [ha, arith_neg]; rfl, .int _⟩
  | lt _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_lt]; rfl, .bool _⟩
  | gt _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_lt]; rfl, .bool _⟩
  | le _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, .bool _⟩
  | ge _ _ iha ihb =>
    obtain ⟨_, ha, hka⟩ := iha; obtain ⟨_, hb, hkb⟩ := ihb
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, .bool _⟩
  | not _ iha =>
    obtain ⟨_, ha, hka⟩ := iha
    cases hka
    exact ⟨_, by rw [fevalA, feval_boolA]; simp only [ha]; rfl, .bool _⟩
  | ite _ _ _ ihc iha ihb =>
    obtain ⟨_, hc, hkc⟩ := ihc
    cases hkc with
    | bool c =>
    obtain ⟨va, ha, hka⟩ := iha; obtain ⟨vb, hb, hkb⟩ := ihb
    cases c
    · exact ⟨vb, by rw [fevalA, feval_boolA]; simp only [hc]; simpa using hb, hkb⟩
    · exact ⟨va, by rw [fevalA, feval_boolA]; simp only [hc]; simpa using ha, hka⟩
  | lambda _ _ => exact ⟨_, by rw [fevalA], .any _⟩
  | forallQ _ _ => exact ⟨_, by rw [fevalA], .any _⟩

/-- An operand that can't get stuck doesn't. -/
theorem total_not_stuck {A : Asm} {G G' : Graph} {O O' : Oracle} {P P' : Program}
    {K : Id → Option Id} {C : Codes} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {B : Int} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hΓ : EnvOk G' O' P' K C T Cd B Γ env env') {a : Expr} {k : LK} (h : TotalK Γ a k)
    (fuel : Int) : fevalA A G O P fuel env a ≠ .Stuck := by
  obtain ⟨v, hv, -⟩ := total_ok (A := A) (G := G) (O := O) (P := P) hΓ h fuel
  rw [hv]; exact fun h => by cases h

end Inox.Lowered
