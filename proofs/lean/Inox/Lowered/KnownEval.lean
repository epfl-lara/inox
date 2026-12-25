/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Known
public import Inox.Lowered.Values
public import Inox.Lowered.Eval
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Taking the branches that are decided keeps the value

`known` replaces conditionals by their branches where the conditions around them, or the sorts of the
values that they test, decide them. The expression evaluates as before with every fuel, in any
environment whose variables have values of their instances (`known_eval`).
-/

namespace Inox.Lowered

open Inox.Semantics Inox.FMono
open Inox.Bridge (boolFacts FactsHoldA facts_hold)

section
variable {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {Cd : Vals}

/-- What `known` reads of `S`: the kinds of the fields of the constructors of the program, and the
constructors of each instance. -/
structure DataSig (Ps : Program) (S : LSig) : Prop where
  kinds : ∀ c s tps ks, S.kinds c tps = some (s, ks) →
    ∃ fs, CtorIn c fs Ps ∧ FieldKinds (S.fieldKinds s) fs ks
  shapes : ∀ i cs, S.shapes i = some cs → ∀ c tps ks, S.kinds c tps = some (i, ks) →
    ∀ fs, CtorIn c fs Ps → (c, fieldNames fs) ∈ cs

theorem Ctors.dataSig (h : Ctors Ps P S) (Θ : List (Id × Ty)) : DataSig Ps (S.at Θ) :=
  ⟨h.kinds, h.shapes⟩

/-- The variables have values of the instances of `cx`. -/
def DataOk (S : LSig) (Cd : Vals) (cx : Id → Option Id) (env : Env) : Prop :=
  ∀ x i, cx x = some i → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ Has S.kinds Cd (.data i) v

/-- The value of an expression is of its instance. -/
theorem dataAt_has [S.Selects G] (hC : DataSig Ps S) {cx : Id → Option Id} {n : Int} {env : Env}
    (hcx : DataOk S Cd cx env) : ∀ {a : Expr} {i : Id} {v : Value}, dataAt S cx a = some i →
      fevalA A G O Ps n env a = .Ok v → Has S.kinds Cd (.data i) v
  | .Variable x, i, v, h, hv => by
    obtain ⟨w, hl, hw⟩ := hcx x i h
    rw [fevalA, hl] at hv; cases hv; exact hw
  | .Assume p a, i, v, h, hv => by
    rw [dataAt] at h
    rw [fevalA] at hv
    split at hv
    · split at hv
      · exact dataAt_has hC hcx h hv
      · cases hv
    · cases hv
    · cases hv
  | .ADTSelector a f, j, v, h, hv => by
    rw [dataAt] at h
    split at h
    · cases h
    next hq =>
    split at h
    · next i hi =>
      split at h
      · next j' hj =>
        cases h
        rw [fevalA] at hv
        split at hv
        · next w hw =>
          cases dataAt_has hC hcx hi hw with
          | @data _ c tps ks vs hk hks _ =>
          obtain ⟨fs, hin, hfk⟩ := hC.kinds c i tps ks hk
          cases Ps with
          | Program fns cs ss is eqs ft =>
          obtain ⟨s, hl⟩ := hin
          simp only [hl, LSig.Selects.none f (by simpa using hq)] at hv
          exact select_has hfk hks hj hv
        · cases hv
        · cases hv
      · cases h
    · cases h

/-- A fact of a constructor of the value of `a`. -/
theorem testOf_val {n : Int} {env : Env} {Φ : List (Expr × Bool)} (hΦ : FactsHoldA A G O P n env Φ)
    {a : Expr} {ok : Id → Bool → Bool} (h : Φ.any (testOf a ok) = true) :
    ∃ c b d tps vs, ok c b = true ∧ fevalA A G O P n env a = .Ok (.ADTV d tps vs) ∧ b = decide (c = d) := by
  obtain ⟨⟨q, b⟩, hm, h⟩ := List.any_eq_true.mp h
  have hq := hΦ _ hm
  unfold testOf at h
  split at h
  · next a' c hq' =>
    simp only [Bool.and_eq_true] at h
    simp only at hq' hq
    subst hq'
    obtain rfl := exprBeq_eq _ _ h.2
    rw [fevalA] at hq
    split at hq
    · split at hq
      · next d tps vs hv =>
        cases hq
        exact ⟨c, _, d, tps, vs, h.1, hv, rfl⟩
      · cases hq
    · cases hq
    · cases hq
  · cases h

/-- A condition that is decided has the value. -/
theorem decided_val [S.Selects G] (hC : DataSig Ps S) {cx : Id → Option Id} {n : Int} {env : Env}
    (hcx : DataOk S Cd cx env) {Φ : List (Expr × Bool)} (hΦ : FactsHoldA A G O Ps n env Φ)
    {c : Expr} {b : Bool} (h : decided S cx Φ c = some b) :
    fevalA A G O Ps n env c = .Ok (.BoolV b) := by
  unfold decided at h
  split at h
  · next p hp =>
    cases h
    have h1 := List.find?_some hp
    rw [← exprBeq_eq _ _ h1]
    exact hΦ _ (List.mem_of_find?_eq_some hp)
  · split at h
    · cases h; rw [fevalA]
    · next a c _ =>
      split at h
      · next ht =>
        cases h
        obtain ⟨c', b', d, tps, vs, hok, hv, rfl⟩ := testOf_val hΦ ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
        rw [fevalA, hv]
        have hcd : ¬ c = d := fun hc => hok.2 (hok.1.trans hc.symm)
        simp only [hcd, decide_false]
      · split at h
        · next cs hcs =>
          split at h
          · next hall =>
            cases h
            simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hall
            obtain ⟨i, hi, hcs⟩ := Option.bind_eq_some_iff.mp hcs
            obtain ⟨v, hv⟩ : ∃ v, fevalA A G O Ps n env a = .Ok v := by
              rcases hall.1 with hx | hx
              · unfold isVarE at hx
                split at hx
                · obtain ⟨v, hl, _⟩ := hcx _ i hi
                  exact ⟨v, by rw [fevalA, hl]⟩
                · cases hx
              · obtain ⟨_, _, _, _, _, _, hv, _⟩ := testOf_val hΦ hx
                exact ⟨_, hv⟩
            cases dataAt_has hC hcx hi hv with
            | @data _ d tps ks vs hk hks _ =>
            obtain ⟨fs, hin, _⟩ := hC.kinds d i tps ks hk
            have hm := hC.shapes i cs hcs d tps ks hk fs hin
            rcases hall.2 _ hm with hd | hd
            · simp only [beq_iff_eq] at hd
              rw [fevalA, hv]; simp [hd]
            · obtain ⟨c', b', d', _, _, hok, hv', rfl⟩ := testOf_val hΦ hd
              rw [hv] at hv'; cases hv'
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at hok
              exact absurd hok.2 hok.1
          · cases h
        · cases h
    · cases h

/-- A fact that doesn't mention a variable holds where the variable is bound. -/
theorem facts_bind (hA : Inox.FLocal.ALocal A) {n : Int} {env : Env} {Φ : List (Expr × Bool)}
    (hΦ : FactsHoldA A G O P n env Φ) (x : Id) (v : Value) :
    FactsHoldA A G O P n (env_bind env x v) (Φ.filter fun p => !occurs_free x p.1) := by
  intro p hp
  obtain ⟨hm, hx⟩ := List.mem_filter.mp hp
  rw [← hΦ p hm]
  cases env with
  | Env tys vars =>
  refine (Inox.FLocal.flocal_all hA _).1 p.1 (Nat.lt_succ_self _) n tys _ _ fun z hz => ?_
  have : x ≠ z := fun h => by subst h; simp [hz] at hx
  simp [lookup_var, Ne.symm this]

mutual
/-- An expression evaluates as the one with the branches that are decided (`known`). -/
theorem known_eval [S.Selects G] (hC : DataSig Ps S) (hA : Inox.FLocal.ALocal A) {n : Int} :
    ∀ (e : Expr) (cx : Id → Option Id) (Φ : List (Expr × Bool)) (env : Env), DataOk S Cd cx env →
      FactsHoldA A G O Ps n env Φ →
      fevalA A G O Ps n env (known S cx Φ e) = fevalA A G O Ps n env e := by
  intro e cx Φ env hcx hΦ
  have hb : ∀ c, fevalA A G O Ps n env (known S cx Φ c) = fevalA A G O Ps n env c →
      feval_boolA A G O Ps n env (known S cx Φ c) = feval_boolA A G O Ps n env c :=
    fun c h => by rw [feval_boolA, feval_boolA, h]
  cases e
  case IfExpr c a b =>
    rw [known]
    split
    · next h =>
      rw [known_eval hC hA a cx Φ env hcx hΦ]
      conv => rhs; rw [fevalA, feval_boolA, decided_val hC hcx hΦ h]
      simp
    · next h =>
      rw [known_eval hC hA b cx Φ env hcx hΦ]
      conv => rhs; rw [fevalA, feval_boolA, decided_val hC hcx hΦ h]
      simp
    · rw [fevalA, fevalA, hb c (known_eval hC hA c cx Φ env hcx hΦ)]
      cases hc : feval_boolA A G O Ps n env c with
      | Ok r =>
        have hf := (facts_hold _ _ (Inox.Bridge.bool_val hc)).append hΦ
        cases r with
        | true => simpa using known_eval hC hA a cx _ env hcx hf
        | false => simpa using known_eval hC hA b cx _ env hcx hf
      | Stuck => rfl
      | OutOfFuel => rfl
  case Assume p a =>
    rw [known, fevalA, fevalA, hb p (known_eval hC hA p cx Φ env hcx hΦ)]
    cases hc : feval_boolA A G O Ps n env p with
    | Ok r =>
      cases r with
      | true =>
        simpa using known_eval hC hA a cx _ env hcx
          ((facts_hold _ _ (Inox.Bridge.bool_val hc)).append hΦ)
      | false => rfl
    | Stuck => rfl
    | OutOfFuel => rfl
  case Implies a b =>
    rw [known, fevalA, fevalA, hb a (known_eval hC hA a cx Φ env hcx hΦ)]
    cases hc : feval_boolA A G O Ps n env a with
    | Ok r =>
      cases r with
      | true =>
        have := known_eval hC hA b cx _ env hcx
          ((facts_hold _ _ (Inox.Bridge.bool_val hc)).append hΦ)
        simp only [feval_boolA, this]
      | false => rfl
    | Stuck => rfl
    | OutOfFuel => rfl
  case Not a => rw [known, fevalA, fevalA, hb a (known_eval hC hA a cx Φ env hcx hΦ)]
  case And es => rw [known, fevalA, fevalA]; exact (knownL_eval hC hA es cx Φ env hcx hΦ).1
  case Or es => rw [known, fevalA, fevalA]; exact (knownL_eval hC hA es cx Φ env hcx hΦ).2
  case Let x v b =>
    rw [known, fevalA, fevalA, known_eval hC hA v cx Φ env hcx hΦ]
    cases hv : fevalA A G O Ps n env v with
    | Ok w =>
      refine known_eval hC hA b _ _ _ (fun y i hy => ?_) (facts_bind hA hΦ x w)
      cases env with
      | Env tys vars =>
      by_cases hyx : y = x
      · subst hyx
        rw [ite_eq_left rfl] at hy
        exact ⟨w, by simp [env_bind, env_vars, lookup_var], dataAt_has hC hcx hy hv⟩
      · rw [ite_eq_right hyx] at hy
        obtain ⟨u, hu, hk⟩ := hcx y i hy
        exact ⟨u, by simpa [env_bind, env_vars, lookup_var, hyx] using hu, hk⟩
    | Stuck => rfl
    | OutOfFuel => rfl
  all_goals rfl
termination_by e => sizeOf e

/-- `known_eval` of the operands of a conjunction and of a disjunction. -/
theorem knownL_eval [S.Selects G] (hC : DataSig Ps S) (hA : Inox.FLocal.ALocal A) {n : Int} :
    ∀ (es : List Expr) (cx : Id → Option Id) (Φ : List (Expr × Bool)) (env : Env),
      DataOk S Cd cx env → FactsHoldA A G O Ps n env Φ →
      feval_andA A G O Ps n env (knownL S true cx Φ es) = feval_andA A G O Ps n env es ∧
        feval_orA A G O Ps n env (knownL S false cx Φ es) = feval_orA A G O Ps n env es := by
  intro es cx Φ env hcx hΦ
  cases es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es =>
    have he : feval_boolA A G O Ps n env (known S cx Φ e) = feval_boolA A G O Ps n env e := by
      rw [feval_boolA, feval_boolA, known_eval hC hA e cx Φ env hcx hΦ]
    refine ⟨?_, ?_⟩ <;> rw [knownL]
    · rw [feval_andA, feval_andA, he]
      cases hc : feval_boolA A G O Ps n env e with
      | Ok r =>
        cases r with
        | true =>
          simpa using (knownL_eval hC hA es cx _ env hcx
            ((facts_hold _ _ (Inox.Bridge.bool_val hc)).append hΦ)).1
        | false => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
    · rw [feval_orA, feval_orA, he]
      cases hc : feval_boolA A G O Ps n env e with
      | Ok r =>
        cases r with
        | false =>
          simpa using (knownL_eval hC hA es cx _ env hcx
            ((facts_hold _ _ (Inox.Bridge.bool_val hc)).append hΦ)).2
        | true => rfl
      | Stuck => rfl
      | OutOfFuel => rfl
termination_by es => sizeOf es
end

/-- The variables of the context of a lowering have values of their instances. -/
theorem dataCtx_ok {C : Codes} {CT : DCodes} {B : Int} {Γ : Id → Option (Expr × LK)} {env env' : Env}
    {K : CMap} (h : EnvOk G O P K C S.kinds Cd B Γ env env' CT) : DataOk S Cd (dataCtx Γ) env := by
  intro x i hx
  unfold dataCtx at hx
  split at hx
  · next y j hy =>
    cases hx
    obtain ⟨v, hl, hv, _⟩ := h x y _ hy
    exact ⟨v, hl, hv⟩
  · cases hx

/-- An expression evaluates as the one without the branches that its conditions leave out. -/
theorem known_same [S.Selects G] (hC : Ctors Ps P S) (hA : Inox.FLocal.ALocal A) {C : Codes} {CT : DCodes} {B : Int}
    {Γ : Id → Option (Expr × LK)} {env env' : Env} {K : CMap} {Gq : Graph} {Θ : List (Id × Ty)}
    (h : EnvOk Gq O P K C S.kinds Cd B Γ env env' CT) (n : Int) (e : Expr) :
    fevalA A G O Ps n env (known (S.at Θ) (dataCtx Γ) [] e) = fevalA A G O Ps n env e :=
  known_eval (S := S.at Θ) (Cd := Cd) (hC.dataSig Θ) hA e _ _ _ (dataCtx_ok h) nofun

end

end Inox.Lowered
