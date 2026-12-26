/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.FEval
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


namespace Inox.Lowered

open Inox.Semantics

/-! ## Operands that can't get stuck

The operands that the lowering drops or inlines under partial functions (`TotalK`) have values of
their kinds with any fuel, wherever the variables of the context have values of theirs: they
can't get stuck, so the input doesn't get stuck on them where the lowered expression, which
doesn't evaluate them, wouldn't. -/

/-- The variables of `Γ` have values of their kinds in `env`. -/
def EnvHas (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (Γ : Id → Option (Expr × LK)) (env : Env) : Prop :=
  ∀ x y k, Γ x = some (y, k) → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has T Cd k v

/-- An operand that can't get stuck has a value of its kind with any fuel. -/
theorem total_ok_all {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {Γ : Id → Option (Expr × LK)} {a : Expr} {k : LK} (h : TotalK Γ a k) (fuel : Int) :
    ∀ {env : Env}, EnvHas T Cd Γ env → ∃ v, fevalA A G O P fuel env a = .Ok v ∧ Has T Cd k v := by
  induction h with
  | var hx =>
    intro env hΓ
    obtain ⟨v, hl, hk⟩ := hΓ _ _ _ hx
    exact ⟨v, by rw [fevalA]; exact hl, hk⟩
  | int n =>
    intro env hΓ
    exact ⟨_, by rw [fevalA], .int n⟩
  | bool b =>
    intro env hΓ
    exact ⟨_, by rw [fevalA], .bool b⟩
  | weaken _ hs ih =>
    intro env hΓ
    obtain ⟨v, hv, hk⟩ := ih hΓ
    exact ⟨v, hv, has_sub hs hk⟩
  | plus _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_plus]; rfl, .int _⟩
  | minus _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_minus]; rfl, .int _⟩
  | times _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_times]; rfl, .int _⟩
  | uminus _ iha =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ
    cases hka
    exact ⟨_, by rw [fevalA]; simp only [ha, arith_neg]; rfl, .int _⟩
  | lt _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_lt]; rfl, .bool _⟩
  | gt _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_lt]; rfl, .bool _⟩
  | le _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, .bool _⟩
  | ge _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka; cases hkb
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, arith_le, arith_lt]; rfl, .bool _⟩
  | not _ iha =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ
    cases hka
    exact ⟨_, by rw [fevalA, feval_boolA]; simp only [ha]; rfl, .bool _⟩
  | ite _ _ _ ihc iha ihb =>
    intro env hΓ
    obtain ⟨_, hc, hkc⟩ := ihc hΓ
    cases hkc with
    | bool c =>
    obtain ⟨va, ha, hka⟩ := iha hΓ; obtain ⟨vb, hb, hkb⟩ := ihb hΓ
    cases c
    · exact ⟨vb, by rw [fevalA, feval_boolA]; simp only [hc]; simpa using hb, hkb⟩
    · exact ⟨va, by rw [fevalA, feval_boolA]; simp only [hc]; simpa using ha, hka⟩
  | @and Γ es _ ih =>
    intro env hΓ
    suffices h : ∀ l : List Expr, (∀ a ∈ l, a ∈ es) →
        ∃ b, feval_andA A G O P fuel env l = .Ok (.BoolV b) by
      obtain ⟨b, hb⟩ := h es fun _ h => h
      exact ⟨_, by rw [fevalA]; exact hb, .bool b⟩
    intro l
    induction l with
    | nil => intro _; exact ⟨true, by rw [feval_andA]⟩
    | cons a l ihl =>
      intro hl
      obtain ⟨_, ha, hka⟩ := ih a (hl a List.mem_cons_self) hΓ
      obtain ⟨b, hb⟩ := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
      cases hka with
      | bool c =>
      rw [feval_andA, feval_boolA]
      cases c <;> simp [ha, hb]
  | @or Γ es _ ih =>
    intro env hΓ
    suffices h : ∀ l : List Expr, (∀ a ∈ l, a ∈ es) →
        ∃ b, feval_orA A G O P fuel env l = .Ok (.BoolV b) by
      obtain ⟨b, hb⟩ := h es fun _ h => h
      exact ⟨_, by rw [fevalA]; exact hb, .bool b⟩
    intro l
    induction l with
    | nil => intro _; exact ⟨false, by rw [feval_orA]⟩
    | cons a l ihl =>
      intro hl
      obtain ⟨_, ha, hka⟩ := ih a (hl a List.mem_cons_self) hΓ
      obtain ⟨b, hb⟩ := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
      cases hka with
      | bool c =>
      rw [feval_orA, feval_boolA]
      cases c <;> simp [ha, hb]
  | implies _ _ iha ihb =>
    intro env hΓ
    obtain ⟨_, ha, hka⟩ := iha hΓ; obtain ⟨_, hb, hkb⟩ := ihb hΓ
    cases hka with
    | bool a =>
    cases hkb with
    | bool b =>
    cases a
    · exact ⟨_, by rw [fevalA, feval_boolA]; simp only [ha]; simp, .bool true⟩
    · exact ⟨_, by rw [fevalA, feval_boolA, feval_boolA]; simp only [ha, hb]; simp, .bool b⟩
  | equals hk _ _ iha ihb =>
    intro env hΓ
    obtain ⟨va, ha, hka⟩ := iha hΓ; obtain ⟨vb, hb, hkb⟩ := ihb hΓ
    obtain ⟨r, hr⟩ : ∃ r, O.value_eq P fuel va vb = .Ok r := by
      rw [hO.value_eq]
      rcases hk with rfl | rfl <;> cases hka <;> cases hkb <;> exact ⟨_, rfl⟩
    exact ⟨_, by rw [fevalA]; simp only [ha, hb, hr], .bool r⟩
  | @letIn Γ x a b k k' _ _ iha ihb =>
    intro env hΓ
    obtain ⟨va, ha, hka⟩ := iha hΓ
    obtain ⟨vb, hb, hkb⟩ := ihb (env := env_bind env x va) (fun z y k hz => by
      cases env with | Env tys vs =>
      simp only [bindCtx] at hz
      split at hz
      · next h => cases hz; exact ⟨va, by simp [env_bind, env_vars, lookup_var, h], hka⟩
      · next h =>
        obtain ⟨w, hw, hk⟩ := hΓ _ _ _ hz
        exact ⟨w, by simpa [env_bind, env_vars, lookup_var, h] using hw, hk⟩)
    exact ⟨vb, by rw [fevalA]; simp only [ha]; exact hb, hkb⟩
  | lambda _ _ =>
    intro env hΓ
    exact ⟨_, by rw [fevalA], .any _⟩
  | forallQ _ _ =>
    intro env hΓ
    exact ⟨_, by rw [fevalA], .any _⟩

theorem EnvOk.has {G : Graph} {O : Oracle} {P : Program} {K : CMap} {C : Codes}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {B : Int}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {CT : DCodes}
    (h : EnvOk G O P K C T Cd B Γ env env' CT) : EnvHas T Cd Γ env := fun x y k hx =>
  let ⟨v, hl, hk, _⟩ := h x y k hx
  ⟨v, hl, hk⟩

/-- `total_ok_all` in an environment. -/
theorem total_ok {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env)
    {a : Expr} {k : LK} (h : TotalK Γ a k) (fuel : Int) :
    ∃ v, fevalA A G O P fuel env a = .Ok v ∧ Has T Cd k v :=
  total_ok_all hO h fuel hΓ

/-- A lambda with lets around it whose values can't get stuck doesn't get stuck. -/
theorem lets_not_stuck {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {ps : List Param}
    {b : Expr} (fuel : Int) : ∀ {ds : List (Id × Expr)} {Γ : Id → Option (Expr × LK)} {env : Env},
    EnvHas T Cd Γ env → LetsTotal Γ ds →
    fevalA A G O P fuel env (letsE ds (.Lambda ps b)) ≠ .Stuck
  | [], _, _, _, _ => by
    simp only [letsE, List.foldr_nil, fevalA]; exact fun h => by cases h
  | (x, a) :: ds, Γ, .Env tys vs, hΓ, ⟨k, ha, hds⟩ => by
    obtain ⟨v, hv, hk⟩ := total_ok hO (A := A) (G := G) (O := O) (P := P) hΓ ha fuel
    simp only [letsE, List.foldr_cons, fevalA, hv]
    refine lets_not_stuck hO (T := T) (Cd := Cd) fuel (fun z y k hz => ?_) hds
    simp only [bindCtx] at hz
    split at hz
    · next h =>
      cases hz
      exact ⟨v, by simp [env_bind, env_vars, lookup_var, h], hk⟩
    · next h =>
      obtain ⟨w, hw, hk⟩ := hΓ _ _ _ hz
      exact ⟨w, by simpa [env_bind, env_vars, lookup_var, h] using hw, hk⟩

/-- An operand that can't get stuck doesn't. -/
theorem total_not_stuck {A : Asm} {G G' : Graph} {O O' : Oracle} (hO : O.Sound) {P P' : Program}
    {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {B : Int} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    (hΓ : EnvOk G' O' P' K C T Cd B Γ env env') {a : Expr} {k : LK} (h : TotalK Γ a k)
    (fuel : Int) : fevalA A G O P fuel env a ≠ .Stuck := by
  obtain ⟨v, hv, -⟩ := total_ok hO (A := A) (G := G) (O := O) (P := P) hΓ.has h fuel
  rw [hv]; exact fun h => by cases h

/-- A variable never runs out of fuel. -/
theorem lookup_var_ne_oof : ∀ (vs : List Binding) (x : Id), lookup_var vs x ≠ .OutOfFuel
  | [], _ => by simp [lookup_var]
  | .Binding y v :: vs, x => by
    rw [lookup_var]; split
    · exact fun h => by cases h
    · exact lookup_var_ne_oof vs x

/-- Looking up a constructor never runs out of fuel. -/
theorem lookup_ctor_ne_oof : ∀ (cs : List Constructor) (c : Id), lookup_ctor cs c ≠ .OutOfFuel
  | [], _ => by simp [lookup_ctor]
  | .Constructor d s fs :: cs, c => by
    rw [lookup_ctor]; split
    · exact fun h => by cases h
    · exact lookup_ctor_ne_oof cs c

/-- Selecting a field never runs out of fuel. -/
theorem select_field_ne_oof : ∀ (fs : List Param) (vs : List Value) (sel : Id),
    select_field fs vs sel ≠ .OutOfFuel
  | [], _, _ => by simp [select_field]
  | .Param _ _ :: _, [], _ => by simp [select_field]
  | .Param f _ :: fs, _ :: vs, sel => by
    rw [select_field]; split
    · exact fun h => by cases h
    · exact select_field_ne_oof fs vs sel

/-- The selections that the graph answers don't run out of fuel. -/
class _root_.Inox.Semantics.Graph.SelFuel (G : Graph) : Prop where
  fuel : ∀ f g v, G.sel f = some g → g v ≠ .OutOfFuel

instance {G : Graph} [h : G.Reads] : G.SelFuel := ⟨fun f _ _ hg => by rw [h.sel] at hg; cases hg⟩

theorem LSig.Selects.selFuel {S : LSig} {G : Graph} (h : S.Selects G) : G.SelFuel := ⟨h.fuel⟩

/-- Reading a field never runs out of fuel. -/
theorem selectField_ne_oof (P : Program) (v : Value) (sel : Id) : selectField P v sel ≠ .OutOfFuel := by
  unfold selectField
  split
  · split
    split
    · exact select_field_ne_oof _ _ _
    · exact fun h => by cases h
    · next hl => exact absurd hl (lookup_ctor_ne_oof _ _)
  · exact fun h => by cases h

/-- An expression of `nofB` never runs out of fuel, where the constructions of the constructors of
`ni` don't. -/
theorem nof_ne_oof {A : Asm} {G : Graph} [G.SelFuel] {O : Oracle} {P : Program} {ni : Id → List Ty → Bool}
    {fuel : Int} {env : Env}
    (hni : ∀ c tps vs, ni c tps = true → fconstructA A G O P fuel env c tps vs ≠ .OutOfFuel) :
    ∀ (n : Nat) (e : Expr), nofB ni n e = true → fevalA A G O P fuel env e ≠ .OutOfFuel
  | 0, _, h => by simp [nofB] at h
  | n + 1, e, h => by
    have ih := nof_ne_oof hni n
    unfold nofB at h
    split at h
    · rw [fevalA]; exact lookup_var_ne_oof _ _
    · rw [fevalA]; exact fun h => by cases h
    · rw [fevalA]; exact fun h => by cases h
    · next b sel =>
      rw [fevalA_select]
      cases hb : fevalA A G O P fuel env b with
      | Ok v =>
        simp only [Graph.select]
        split
        · next g hg => exact Graph.SelFuel.fuel _ g v hg
        · exact selectField_ne_oof _ _ _
      | Stuck => simp
      | OutOfFuel => exact absurd hb (ih b h)
    · next b c =>
      rw [fevalA]
      cases hb : fevalA A G O P fuel env b with
      | Ok v => simp only []; split <;> exact fun h => by cases h
      | Stuck => simp
      | OutOfFuel => exact absurd hb (ih b h)
    · next c tps es =>
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      have hl : ∀ es : List Expr, (∀ e ∈ es, nofB ni n e = true) →
          feval_listA A G O P fuel env es ≠ .OutOfFuel := by
        intro es hes
        induction es with
        | nil => rw [feval_listA]; exact fun h => by cases h
        | cons e es ihl =>
          rw [feval_listA]
          cases he : fevalA A G O P fuel env e with
          | Ok v =>
            simp only []
            cases hes' : feval_listA A G O P fuel env es with
            | Ok vs => exact fun h => by cases h
            | Stuck => simp
            | OutOfFuel => exact absurd hes' (ihl fun e he => hes e (List.mem_cons_of_mem _ he))
          | Stuck => simp
          | OutOfFuel => exact absurd he (ih e (hes e List.mem_cons_self))
      rw [fevalA]
      cases hv : feval_listA A G O P fuel env es with
      | Ok vs => exact hni c tps vs h.1
      | Stuck => simp
      | OutOfFuel => exact absurd hv (hl es h.2)
    · cases h

/-- An operand that can't get stuck (`totalB`) or can't run out of fuel (`nofB`) has a value or
gets stuck. -/
theorem goes_ok {A : Asm} {G : Graph} [G.SelFuel] {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {ni : Id → List Ty → Bool}
    {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env) {fuel : Int}
    (hni : ∀ c tps vs, ni c tps = true → fconstructA A G O P fuel env c tps vs ≠ .OutOfFuel)
    {b : Expr} (h : totalB 1000 Γ b .any = true ∨ nofB ni 1000 b = true) :
    (∃ v, fevalA A G O P fuel env b = .Ok v) ∨ fevalA A G O P fuel env b = .Stuck := by
  rcases h with h | h
  · obtain ⟨v, hv, -⟩ := total_ok hO (A := A) (G := G) (O := O) (P := P) hΓ (totalB_sound h) fuel
    exact .inl ⟨v, hv⟩
  · have h' := nof_ne_oof hni 1000 b h
    cases hb : fevalA A G O P fuel env b with
    | Ok v => exact .inl ⟨v, rfl⟩
    | Stuck => exact .inr rfl
    | OutOfFuel => exact absurd hb h'

set_option maxHeartbeats 1000000 in
mutual

/-- Where `a` gets stuck, so does an expression that always evaluates it. -/
theorem strict_stuck {A : Asm} {G : Graph} [G.SelFuel] {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {ni : Id → List Ty → Bool} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env)
    {a : Expr} {fuel : Int}
    (hni : ∀ c tps vs, ni c tps = true → fconstructA A G O P fuel env c tps vs ≠ .OutOfFuel)
    (ha : fevalA A G O P fuel env a = .Stuck) :
    ∀ (n : Nat) (e : Expr), strictB ni n Γ a e = true → fevalA A G O P fuel env e = .Stuck
  | 0, _, h => by simp [strictB] at h
  | n + 1, e, h => by
    unfold strictB at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [← exprEq_eq _ _ _ h]; exact ha
    have ih := fun b hb => strict_stuck hO hΓ hni ha n b hb
    have ihL := fun es hb => strictL_stuck hO hΓ hni ha n es hb
    have tot : ∀ {b : Expr} {k : LK}, totalB 1000 Γ b k = true →
        ∃ v, fevalA A G O P fuel env b = .Ok v ∧ Has T Cd k v :=
      fun hb => total_ok hO hΓ (totalB_sound hb) fuel
    split at h
    all_goals
      first
      | (cases h)
      | (have h1 := ih _ h
         first
         | (rw [fevalA]; simp only [h1])
         | (rw [fevalA]; simp only [feval_boolA, h1])
         | (rw [fevalA]; simp only [feval_stringA, h1])
         | (rw [fevalA]; simp only [feval_intA, h1])
         | (rw [fevalA, feval_andA]; simp only [feval_boolA, h1])
         | (rw [fevalA, feval_orA]; simp only [feval_boolA, h1]))
      | (have h1 := ihL _ h
         rw [fevalA]; simp only [h1])
      | (have h1 := ihL _ h
         rename_i f es
         rw [feval_listA] at h1
         rw [fevalA]
         cases hf : fevalA A G O P fuel env f with
         | Ok v =>
           cases he : feval_listA A G O P fuel env es with
           | Ok vs => simp only [hf, he] at h1; cases h1
           | Stuck => rfl
           | OutOfFuel => simp only [hf, he] at h1; cases h1
         | Stuck => rfl
         | OutOfFuel => simp only [hf] at h1; cases h1)
      | (simp only [Bool.or_eq_true, Bool.and_eq_true] at h
         rcases h with h | ⟨h, h2⟩
         · have h1 := ih _ h
           first
           | (rw [fevalA]; simp only [h1])
           | (rw [fevalA]; simp only [feval_boolA, h1])
           | (rw [fevalA]; simp only [feval_setA, h1])
           | (rw [fevalA]; simp only [feval_stringA, h1])
         · first
           | (rcases goes_ok hO hΓ hni h with ⟨v, hv⟩ | hv
              · have h1 := ih _ h2
                rw [fevalA]; simp only [hv, h1]; done
              · rw [fevalA]; simp only [hv])
           | (rcases goes_ok hO hΓ hni h with ⟨v, hv⟩ | hv
              · have h1 := ih _ h2
                rw [fevalA]; cases v <;> simp only [feval_setA, hv, h1]; done
              · rw [fevalA]; simp only [feval_setA, hv])
           | (rcases goes_ok hO hΓ hni h with ⟨v, hv⟩ | hv
              · have h1 := ih _ h2
                rw [fevalA]; cases v <;> simp only [feval_stringA, hv, h1]; done
              · rw [fevalA]; simp only [feval_stringA, hv])
           | (obtain ⟨v, hv, hk⟩ := tot h
              have h1 := ih _ h2
              first
              | (rw [fevalA]; simp only [h1]; done)
              | (cases hk; rename_i b
                 rw [fevalA]; simp only [feval_boolA, hv, h1]; cases b <;> simp; done))
           | (obtain ⟨h, h3⟩ := h
              obtain ⟨v, hv, hk⟩ := tot h
              have h1 := ih _ h2
              have h4 := ih _ h3
              cases hk; rename_i b
              rw [fevalA]; simp only [feval_boolA, hv, h1, h4]; cases b <;> simp))

theorem strictL_stuck {A : Asm} {G : Graph} [G.SelFuel] {O : Oracle} (hO : O.Sound) {P : Program}
    {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {ni : Id → List Ty → Bool} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env)
    {a : Expr} {fuel : Int}
    (hni : ∀ c tps vs, ni c tps = true → fconstructA A G O P fuel env c tps vs ≠ .OutOfFuel)
    (ha : fevalA A G O P fuel env a = .Stuck) :
    ∀ (n : Nat) (es : List Expr), strictL ni n Γ a es = true →
      feval_listA A G O P fuel env es = .Stuck
  | 0, _, h => by simp [strictL] at h
  | _ + 1, [], h => by simp [strictL] at h
  | n + 1, e :: es, h => by
    simp only [strictL, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h2⟩
    · rw [feval_listA]; simp only [strict_stuck hO hΓ hni ha n e h]
    · rcases goes_ok hO hΓ hni h with ⟨v, hv⟩ | hv
      · rw [feval_listA]; simp only [hv, strictL_stuck hO hΓ hni ha n es h2]
      · rw [feval_listA]; simp only [hv]

end

/-- Expressions that always have values, as a tuple. -/
theorem total_tuple {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    (hO : O.Sound) {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env)
    {es : List Expr} {ks : List LK} (h : List.Forall₂ (TotalK Γ) es ks) (fuel : Int) :
    ∃ vs, fevalA A G O P fuel env (.Tuple es) = .Ok (.TupleV vs) := by
  suffices h : ∃ vs, feval_listA A G O P fuel env es = .Ok vs from
    h.imp fun vs h => by simp only [fevalA, h]
  induction h with
  | nil => exact ⟨[], by rw [feval_listA]⟩
  | cons he _ ih =>
    obtain ⟨v, hv, -⟩ := total_ok (A := A) (G := G) (O := O) (P := P) hO hΓ he fuel
    obtain ⟨vs, hvs⟩ := ih
    exact ⟨v :: vs, by simp only [feval_listA, hv, hvs]⟩

/-- Each of the expressions of a list that has values has one. -/
theorem eval_list_mem {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs →
      ∀ e ∈ es, ∃ v, fevalA A G O P fuel env e = .Ok v
  | [], _, _, _, h => by cases h
  | e :: es, vs, h, x, hx => by
    simp only [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v, hv⟩
        · exact eval_list_mem hws x hx
      · cases h
      · cases h
    · cases h
    · cases h

/-- Expressions of a list that has values, as a tuple. -/
theorem tuple_sub {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {es : List Expr} {vs : List Value} (h : feval_listA A G O P fuel env es = .Ok vs) :
    ∀ {as : List Expr}, (∀ a ∈ as, a ∈ es) →
      ∃ ws, fevalA A G O P fuel env (.Tuple as) = .Ok (.TupleV ws) := by
  intro as hs
  suffices h : ∃ vs, feval_listA A G O P fuel env as = .Ok vs from
    h.imp fun vs h => by simp only [fevalA, h]
  induction as with
  | nil => exact ⟨[], by rw [feval_listA]⟩
  | cons a as ih =>
    obtain ⟨v, hv⟩ := eval_list_mem h a (hs a List.mem_cons_self)
    obtain ⟨ws, hws⟩ := ih fun a ha => hs a (List.mem_cons_of_mem _ ha)
    exact ⟨v :: ws, by simp only [feval_listA, hv, hws]⟩

end Inox.Lowered
