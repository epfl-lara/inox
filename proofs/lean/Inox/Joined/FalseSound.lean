/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FalseProps
import Inox.Joined.PropCodes
import Inox.SameUpTo

/-!
# Soundness of the lowering of negated quantifiers over propositions

`falseQ_sound`: where a quantifier of the input fails and `falseQ` lowers it, the expression of
the query it is lowered to doesn't hold in the reading `QF`, given the soundness of the lowering
of Boolean expressions (`hLow`), of the reading of the constants of lambdas as calls (`hσ`), of
the operands of extensional equalities outside the quantifiers (`hL0`) and of the lambdas that
capture their parameters (`hLc`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered

theorem fkQ_kind {R : InputRead} {L : Link} {D : List Data} {S : List Sig}
    {Γt : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {X : List Id} {a a' : Expr} {k : LK}
    (h : fkQ R L D S Γt Γ X a a' k = true) :
    (∃ h n, k = .fn h n ∧ arrowTyB (tyE D S Γt a') = true) ∨ ∃ g, k = .code g := by
  simp only [fkQ, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨-, h⟩ | h) | h
  · exact fkA_kind h
  · obtain ⟨_, _, _, _, _, -, -, rfl, -, -, -, -, -, harr⟩ := fkCap_spec h
    exact .inl ⟨_, _, rfl, harr⟩
  · obtain ⟨_, _, _, _, _, -, -, rfl, -⟩ := fkCapC_spec h
    exact .inr ⟨_, rfl⟩

section Kinds

variable {O : Oracle} {P : Program} {G : Graph} {Pq : Program} {D : List Data} {Sq : List Sig}
  {Γq : List (Id × Ty)} {env' : Env} {R : InputRead} {L : Link}

/-- `hEqP` of `plow_sound` for operands at kinds of function values. -/
theorem extP_kind (hO : O.Sound) (hE : IsExt P) {k : LK} {v w v' w' : Value} {a' b' : Expr}
    {m : Int} (hk : (∃ h n, k = .fn h n ∧ arrowTyB (tyE D Sq Γq a') = true) ∨ ∃ g, k = .code g)
    (hv : RelK O P (kindTys R L) k v v') (hw : RelK O P (kindTys R L) k w w')
    (h : O.ext_equal P v w = true) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : PH O G Pq D Sq Γq env' m (.Equals a' b') := by
  have he := relK_eq hO hE hv hw h
  subst he
  rcases hk with ⟨h, n, rfl, hT⟩ | ⟨g, rfl⟩
  · refine ⟨.fnEq hT ha hb rfl, fun h1 _ => ?_⟩
    simp only [hasFnEq] at h1
    rw [hT] at h1; cases h1
  · obtain ⟨rfl, -⟩ := hv
    have := feval_equals_int hO ha hb
    simp only [decide_true] at this
    exact ⟨.bool this, fun _ _ => this⟩

/-- `hEqN` of `plow_sound` for operands at kinds of function values. -/
theorem extN_kind (hO : O.Sound) (hE : IsExt P) {k k' : LK} {v w v' w' : Value}
    {a' b' : Expr} {m : Int}
    (hk : (∃ h n, k = .fn h n ∧ arrowTyB (tyE D Sq Γq a') = true) ∨ ∃ g, k = .code g)
    (hk' : (∃ h n, k' = .fn h n ∧ arrowTyB (tyE D Sq Γq b') = true) ∨ ∃ g, k' = .code g)
    (hc : extCompat k k' = true)
    (hv : RelK O P (kindTys R L) k v v') (hw : RelK O P (kindTys R L) k' w w')
    (h : O.ext_equal P v w = false) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : NF O G Pq D Sq Γq env' m (.Equals a' b') := by
  obtain ⟨rfl, hv⟩ := hv
  obtain ⟨rfl, hw⟩ := hw
  rcases hk with ⟨h1, n, rfl, hT⟩ | ⟨g, rfl⟩ <;>
    rcases hk' with ⟨h2, n', rfl, hT'⟩ | ⟨g', rfl⟩
  · refine ⟨.fnEq hT ha hb (trV_mkClo_ne ?_), fun h1 _ => ?_⟩
    · rintro ⟨rfl, hj⟩
      rw [ext_of_lamCode_eq hO hE hv (kindTys_fn (n := n') (n' := n) ▸ hw) hj] at h
      cases h
    · simp only [hasFnEq] at h1
      rw [hT] at h1; cases h1
  · simp [extCompat, LK.eqB] at hc
  · simp [extCompat, LK.eqB] at hc
  · have hg : g = g' := by simpa [extCompat, LK.eqB] using hc
    subst hg
    have := feval_equals_int hO ha hb
    have hne : decide (lamCode O P v = lamCode O P w) = false := by
      rw [decide_eq_false_iff_not]
      intro hj
      rw [ext_of_lamCode_eq hO hE hv hw hj] at h
      cases h
    simp only [hne] at this
    exact ⟨.bool this, fun _ _ => this⟩

end Kinds

/-- A variable or a lambda whose free variables are none of `X` has the same value in
environments that agree outside `X`. -/
theorem fevalA_outside {A A' : Asm} {G G' : Graph} {O O' : Oracle} {P P' : Program} {f f' : Int}
    {X : List Id} {vars vars0 : List Binding}
    (hX : ∀ x, x ∉ X → lookup_var vars x = lookup_var vars0 x) {e : Expr}
    (hXf : ∀ x ∈ X, occurs_free x e = false)
    (he : (∃ y, e = .Variable y) ∨ ∃ ps b, e = .Lambda ps b) :
    fevalA A G O P f (.Env [] vars) e = fevalA A' G' O' P' f' (.Env [] vars0) e := by
  rcases he with ⟨y, rfl⟩ | ⟨ps, b, rfl⟩
  · have hy : y ∉ X := fun hy => by
      have := hXf y hy
      simp [occurs_free] at this
    simp only [fevalA, env_vars]
    exact hX y hy
  · simp only [fevalA, capture]
    rw [Inox.Canon.sort_trim_eq (v1 := vars) (v2 := vars0) fun z hz => hX z fun hzX => by
      rw [hXf z hzX] at hz; cases hz]

/-- The operands of `fkA` are variables and lambdas. -/
theorem fkA_shape {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {Γt : List (Id × Ty)}
    {a a' : Expr} {k : LK} (h : fkA R L D S Γt a a' k = true) :
    (∃ y, a = .Variable y) ∨ ∃ ps b, a = .Lambda ps b := by
  simp only [fkA, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h, -⟩ | h) | h
  · obtain ⟨x, -, -, -, rfl, -⟩ := fkL_spec h
    exact .inl ⟨x, rfl⟩
  · obtain ⟨ps, b, -, -, rfl, -⟩ := fkLam_spec h
    exact .inr ⟨ps, b, rfl⟩
  · obtain ⟨ps, b, -, -, rfl, -⟩ := fkLamC_spec h
    exact .inr ⟨ps, b, rfl⟩

theorem forall₂_of_map {α β : Type} {P : α → β → Prop} (f : α → β) :
    ∀ l : List α, (∀ a ∈ l, P a (f a)) → List.Forall₂ P l (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a (.head _)) (forall₂_of_map f l fun b hb => h b (.tail _ hb))

theorem nf_of_false {O : Oracle} {G : Graph} {Pq : Program} {D : List Data} {Sq : List Sig}
    {Γq : List (Id × Ty)} {env' : Env} {m : Int} {e : Expr}
    (h : feval G O Pq m env' e = .Ok (.BoolV false)) : NF O G Pq D Sq Γq env' m e :=
  ⟨.bool h, fun _ _ => h⟩

theorem ftruth_propNot_false {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int}
    {env : Env} {a : Expr} (h : ftruthA A G O P n env (.PropNot a) = .Ok false) :
    ftruthA A G O P n env a = .Ok true := by
  rw [ftruthA] at h
  cases hb : ftruthA A G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

/-- A negated Boolean expression that fails is the negation of the expression, which fails. -/
theorem ftruth_not_of_propNot {O : Oracle} {P : Program} {n : Int} {env : Env} {a : Expr}
    (hb : Inox.Simplified.boolShaped 1000 a = true)
    (h : ftruth noGraph O P n env (.PropNot a) = .Ok false) :
    ftruth noGraph O P n env (.Not a) = .Ok false := by
  have ha := Inox.FMono.ftruth_bool (ftruth_propNot_false h)
    fun _ hv => Inox.Simplified.boolShaped_bool n env 1000 a hb hv
  exact Inox.FMono.ftruth_of_bool (by simp only [fevalA, feval_boolA, ha]; rfl)

/-- The propositions of `wpath e` have witnesses among those of `e`. -/
theorem wits_wpath {O : Oracle} {P : Program} {ω : List (Id × Id)} {env : Env} (e e' : Expr)
    (h : e' ∈ wpath e) : ∀ p ∈ wits O P ω env e', p ∈ wits O P ω env e := by
  revert h
  fun_induction wpath e
  next l r ih =>
    intro h p hp
    simp only [List.mem_cons] at h
    rw [wits]
    rcases h with rfl | h
    · exact hp
    · exact ih h p hp
  next => intro h; simp at h

section Sound

variable {G : Graph} {O : Oracle} {Ps Pq : Program} {S : LSig} {R : InputRead} {L : Link}
  {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} {ω : List (Id × Id)} {C : Codes}
  {Cd : Id → Value → Prop} {B : Int} {vars0 : List Binding} {env' : Env}
  (hO : O.Sound) (hTW : O.TypingWF Ps) (hE : IsExt Ps)
  -- the lowering of Boolean expressions is sound
  (hLow : ∀ Γ env e e' fuel r, 0 ≤ fuel → env_types env = [] →
    EnvOk G O Pq S.ctors C S.kinds Cd B Γ env env' →
    lowersCheck S 1000 Γ e e' .prim = true → ftruth noGraph O Ps fuel env e = .Ok r →
    ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' e' = .Ok (.BoolV r))
  -- the constants of lambdas read as calls have the values of the constants
  (hσ : ∀ e' m v, 1 ≤ m → feval G O Pq m env' (lamSub L e') = .Ok v →
    feval G O Pq m env' e' = .Ok v)
  -- the operands of extensional equalities outside the quantifiers
  (hL0 : ∀ e e' k, fkA R L D Sq Γq e e' k = true → ∀ v,
    fevalA (asmC noGraph O Ps) noGraph O Ps 0 (.Env [] vars0) e = .Ok v →
    ∃ v', RelK O Ps (kindTys R L) k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
  -- the lambdas that capture integers that are the values of the variables of the query
  (hLc : ∀ c ps b h as, L.lm.lookup c = some (ps, b, h) → L.la.lookup c = some as →
    param_types ps = kindTys R L (.fn h ps.length) → ∀ vars,
    (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) →
    (∀ p ∈ as, ∃ i, lookup_var vars p.1 = .Ok (.IntV i) ∧
      lookup_var (env_vars env') p.2 = .Ok (.IntV i)) →
    ∃ v', RelK O Ps (kindTys R L) (.fn h ps.length)
        (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) v' ∧
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.Variable c) = .Ok v')
  -- and those whose closures' codes are named
  (hLcC : ∀ c ps b h as, L.lc.lookup c = some (ps, b, h) → L.la.lookup c = some as →
    param_types ps = kindTys R L (.code h) → ∀ vars,
    (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) →
    (∀ p ∈ as, ∃ i, lookup_var vars p.1 = .Ok (.IntV i) ∧
      lookup_var (env_vars env') p.2 = .Ok (.IntV i)) →
    ∃ v', RelK O Ps (kindTys R L) (.code h)
        (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) v' ∧
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.Variable c) = .Ok v')
include hO hTW hE hLow hσ hL0 hLc hLcC

/-- The lowering of negated quantifiers over propositions is sound. -/
theorem falseQ_sound :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (X : List Id) (vars : List Binding) (e b' : Expr)
      (fuel : Int), 0 ≤ fuel → EnvOk G O Pq S.ctors C S.kinds Cd B Γ (.Env [] vars) env' →
      (∀ x, x ∉ X → lookup_var vars x = lookup_var vars0 x) →
      falseQ S R L D Sq Γq ω n Γ X e b' = true →
      ftruth noGraph O Ps fuel (.Env [] vars) e = .Ok false →
      (∀ p ∈ wits O Ps ω (.Env [] vars) e, WitL S.ctors C env' p) →
      ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m b'
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [falseQ] at h
  | n + 1, Γ, X, vars, e, b', fuel, h0, hEo, hX, h, he, hw => by
    -- what the base check lowers
    have hFB : ∀ a a', falseB S L Γ a a' = true →
        ftruthA (asmC noGraph O Ps) noGraph O Ps fuel (.Env [] vars) a = .Ok false →
        ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m a' := by
      intro a a' ha hh
      simp only [falseB, Bool.or_eq_true] at ha
      have hlow : ∃ a0, lowersCheck S 1000 Γ a0 (lamSub L a') .prim = true ∧
          ftruth noGraph O Ps fuel (.Env [] vars) a0 = .Ok false := by
        rcases ha with ha | ha
        · exact ⟨a, ha, hh⟩
        · split at ha
          · next p =>
            simp only [Bool.and_eq_true] at ha
            exact ⟨.Not p, ha.2, ftruth_not_of_propNot ha.1 hh⟩
          · cases ha
      obtain ⟨a0, ha0, hh0⟩ := hlow
      obtain ⟨B', hB'⟩ := hLow Γ _ a0 (lamSub L a') fuel false h0 rfl hEo ha0 hh0
      exact ⟨max B' 1, fun m hm =>
        nf_of_false (hσ _ _ _ (by omega) (hB' m (le_trans (le_max_left _ _) hm)))⟩
    unfold falseQ at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · -- a Boolean expression
      exact hFB e b' h he
    · -- a quantifier, at the witnesses of its parameters
      split at h
      · next ps body =>
        obtain ⟨hp, Nw, hNw, hi⟩ := witness_spec hO (forall_false hO he)
        obtain ⟨hb, tys, vars', bs, htv, hbs, hx⟩ := finst_ok hi
        simp only [Env.Env.injEq] at htv
        obtain ⟨rfl, rfl⟩ := htv
        simp only [wits, List.mem_append] at hw
        have hE' := envOk_wctx (ω := ω) hO hTW hEo hp hbs (fun p hp' => hw p (.inl hp'))
        rw [hx] at hb hw
        refine falseQ_sound n _ _ _ body b' Nw hNw hE' ?_ h hb
          (fun p hp' => hw p (.inr (.inr hp')))
        intro x hx'
        simp only [List.mem_append, not_or] at hx'
        rw [Inox.SameUpTo.lookup_append_bind _ _ _ _ hbs x hx'.1]
        exact hX x hx'.2
      · cases h
    · -- an implication from `true`
      split at h
      · next b'' =>
        obtain ⟨N, hN⟩ := falseQ_sound n Γ X vars e b'' fuel h0 hEo hX h
          he hw
        exact ⟨N, fun m hm => ⟨.imp (.bool (by rw [fevalA])) (hN m hm).1,
          fun hf hs => feval_implies_true ((hN m hm).2 (by simpa [hasFnEq] using hf)
            (evalShape_implies hs).2)⟩⟩
      · cases h
    · -- a proposition
      have hL : ∀ a a' k, (fkQ R L D Sq Γq Γ X a a' k = true ∨ fkQ R L D Sq Γq Γ X a a' k = true) →
          ∀ v, fevalA (asmC noGraph O Ps) noGraph O Ps fuel (.Env [] vars) a = .Ok v →
          ∃ v', RelK O Ps (kindTys R L) k v v' ∧ ∃ N, ∀ m, N ≤ m →
            feval G O Pq m env' a' = .Ok v' := by
        intro a a' k hk v hv
        have hk := hk.elim id id
        simp only [fkQ, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hk
        rcases hk with (⟨hXf, hk⟩ | hk) | hk
        · rw [fevalA_outside (A' := asmC noGraph O Ps) (G' := noGraph) (O' := O) (P' := Ps)
            (f' := 0) hX hXf (fkA_shape hk)] at hv
          exact hL0 a a' k hk v hv
        · obtain ⟨ps, b, c, h, as, rfl, rfl, rfl, hlm, hla, hcap, hfree, hTs, -⟩ := fkCap_spec hk
          simp only [fevalA] at hv
          cases hv
          refine hLc c ps b h as hlm hla hTs vars hfree fun p hp => ?_
          obtain ⟨u, hu1, hu2, u', hu3, hu4⟩ := hEo _ _ _ (hcap p hp)
          cases hu2 with
          | int i =>
            have hu3 : u' = .IntV i := vr_prim hu3 rfl
            subst hu3
            have := hu4 (max B 0) (le_max_left _ _)
            simp only [fevalA] at this
            exact ⟨i, hu1, this⟩
        · obtain ⟨ps, b, c, h, as, rfl, rfl, rfl, hlm, hla, hcap, hfree, hTs⟩ := fkCapC_spec hk
          simp only [fevalA] at hv
          cases hv
          refine hLcC c ps b h as hlm hla hTs vars hfree fun p hp => ?_
          obtain ⟨u, hu1, hu2, u', hu3, hu4⟩ := hEo _ _ _ (hcap p hp)
          cases hu2 with
          | int i =>
            have hu3 : u' = .IntV i := vr_prim hu3 rfl
            subst hu3
            have := hu4 (max B 0) (le_max_left _ _)
            simp only [fevalA] at this
            exact ⟨i, hu1, this⟩
      have hB : ∀ a a', lowersCheck S 1000 Γ a (lamSub L a') .prim = true →
          ftruthA (asmC noGraph O Ps) noGraph O Ps fuel (.Env [] vars) a = .Ok true →
          ∃ N, ∀ m, N ≤ m → feval G O Pq m env' a' = .Ok (.BoolV true) := by
        intro a a' ha hh
        obtain ⟨B', hB'⟩ := hLow Γ _ a (lamSub L a') fuel true h0 rfl hEo ha hh
        exact ⟨max B' 1, fun m hm => hσ _ _ _ (by omega) (hB' m (le_trans (le_max_left _ _) hm))⟩
      have hHF : ∀ a a', (falseB S L Γ a a' ||
            (wpath e).any (exprEq 1000 a) && falseQ S R L D Sq Γq ω n Γ X a a') = true →
          ftruthA (asmC noGraph O Ps) noGraph O Ps fuel (.Env [] vars) a = .Ok false →
          ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m a' := by
        intro a a' ha hh
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at ha
        rcases ha with ha | ⟨⟨a0, ha0, hae⟩, ha⟩
        · exact hFB a a' ha hh
        · obtain rfl := exprEq_eq _ _ _ hae
          exact falseQ_sound n Γ X vars _ a' fuel h0 hEo hX ha hh
            fun p hp => hw p (wits_wpath _ _ ha0 p hp)
      exact (plow_sound (Rel := RelK O Ps (kindTys R L)) (D := D) (Sq := Sq) (Γq := Γq) hL hB
        (fun k v w v' w' a b a' b' m hf _ hv hw h ha hb =>
          extP_kind (L := L) hO hE (fkQ_kind hf) hv hw h ha hb)
        (fun k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb =>
          extN_kind hO hE (fkQ_kind hf) (fkQ_kind hf') hc hv hw h ha hb) hHF 1000).2.1 e b' h he

end Sound

end Inox.Joined
