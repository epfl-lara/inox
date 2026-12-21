/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FalseProps
import Inox.Joined.ClassKinds
import Inox.Joined.LamAlpha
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
  · obtain ⟨_, _, _, _, _, _, _, -, -, rfl, -⟩ := fkCapC_spec h
    exact .inr ⟨_, rfl⟩

section Kinds

variable {O : Oracle} {P : Program} {G : Graph} {Pq : Program} {D : List Data} {Sq : List Sig}
  {Γq : List (Id × Ty)} {env' : Env} {R : InputRead} {L : Link}

/-- `hEqP` of `plow_sound` for operands at kinds of function values. -/
theorem extP_kind (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {k : LK} {v w v' w' : Value} {a' b' : Expr}
    {m : Int} (hk : (∃ h n, k = .fn h n ∧ arrowTyB (tyE D Sq Γq a') = true) ∨ ∃ g, k = .code g)
    (hv : RelK O P (kindTy R L) k v v') (hw : RelK O P (kindTy R L) k w w')
    (h : O.ext_equal P v w = true) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : PH O G Pq D Sq Γq env' m (.Equals a' b') := by
  have he := relK_eq hO hEC hE hv hw h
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
theorem extN_kind (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {k k' : LK} {v w v' w' : Value}
    {a' b' : Expr} {m : Int}
    (hk : (∃ h n, k = .fn h n ∧ arrowTyB (tyE D Sq Γq a') = true) ∨ ∃ g, k = .code g)
    (hk' : (∃ h n, k' = .fn h n ∧ arrowTyB (tyE D Sq Γq b') = true) ∨ ∃ g, k' = .code g)
    (hc : extCompat k k' = true)
    (hv : RelK O P (kindTy R L) k v v') (hw : RelK O P (kindTy R L) k' w w')
    (h : O.ext_equal P v w = false) (ha : feval G O Pq m env' a' = .Ok v')
    (hb : feval G O Pq m env' b' = .Ok w') : NF O G Pq D Sq Γq env' m (.Equals a' b') := by
  have hv0 := hv
  have hw0 := hw
  obtain ⟨rfl, -⟩ := hv0
  obtain ⟨rfl, -⟩ := hw0
  rcases hk with ⟨h1, n, rfl, hT⟩ | ⟨g, rfl⟩ <;>
    rcases hk' with ⟨h2, n', rfl, hT'⟩ | ⟨g', rfl⟩
  · refine ⟨.fnEq hT ha hb (trV_mkClo_ne ?_), fun h1 _ => ?_⟩
    · rintro ⟨rfl, hj⟩
      rw [relK_ext_of_code hO hEC hE hv hw rfl hj] at h
      cases h
    · simp only [hasFnEq] at h1
      rw [hT] at h1; cases h1
  · simp [extCompat, LK.eqB] at hc
  · simp [extCompat, LK.eqB] at hc
  · have hg : g = g' := by simpa [extCompat, LK.eqB] using hc
    subst hg
    have := feval_equals_int hO ha hb
    have hne : ¬ chainCodeT O P (erase (kindTy R L (.code g))) v =
        chainCodeT O P (erase (kindTy R L (.code g))) w := fun hj => by
      rw [relK_ext_of_code hO hEC hE hv hw rfl hj] at h
      cases h
    simp only [hne, decide_false] at this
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
theorem wits_wpath {O : Oracle} {P : Program} {cg : List (Ty × Id)} {ω : List (Id × Id)} {env : Env} (e e' : Expr)
    (h : e' ∈ wpath e) : ∀ p ∈ wits O P cg ω env e', p ∈ wits O P cg ω env e := by
  revert h
  fun_induction wpath e
  next l r ih =>
    intro h p hp
    simp only [List.mem_cons] at h
    rw [wits]
    rcases h with rfl | h
    · exact hp
    · exact ih h p hp
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [wits, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [wits, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next => intro h; simp at h

theorem witKeys_wpath {cg : List (Ty × Id)} {ω : List (Id × Id)} (e e' : Expr)
    (h : e' ∈ wpath e) : ∀ k ∈ witKeys cg ω e', k ∈ witKeys cg ω e := by
  revert h
  fun_induction wpath e
  next l r ih =>
    intro h p hp
    simp only [List.mem_cons] at h
    rw [witKeys]
    rcases h with rfl | h
    · exact hp
    · exact ih h p hp
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next ps ih =>
    intro h p hp
    simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_cons] at h
    obtain ⟨q, hq, h⟩ := h
    simp only [witKeys, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    rcases h with rfl | h
    · exact ⟨_, hq, hp⟩
    · exact ⟨q, hq, ih q hq h p hp⟩
  next => intro h; simp at h

section Local
open Inox.Bridge (QH QF)
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
  {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}

mutual
/-- The reading `QH` of an expression depends only on the values of its free variables. -/
theorem qh_local : ∀ {e : Expr}, QH G O P D S n Γ (.Env tys v1) e → Inox.Local.Agree e v1 v2 →
    QH G O P D S n Γ (.Env tys v2) e
  | _, .fnEq hT ha hb h, hag => .fnEq hT
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact ha)
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hb) h
  | _, .not h, hag => .not (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .and h, hag => .and fun e he => qh_local (h e he) (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz)
  | _, .or he h, hag => .or he (qh_local h (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz))
  | _, .impL h, hag => .impL (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .impR h, hag => .impR (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .assume hp h, hag => .assume
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hp)
      (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .bool h, hag => .bool (by rw [← Inox.FLocal.feval_local hag]; exact h)
/-- The reading `QF` of an expression depends only on the values of its free variables. -/
theorem qf_local : ∀ {e : Expr}, QF G O P D S n Γ (.Env tys v1) e → Inox.Local.Agree e v1 v2 →
    QF G O P D S n Γ (.Env tys v2) e
  | _, .fnEq hT ha hb h, hag => .fnEq hT
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact ha)
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hb) h
  | _, .not h, hag => .not (qh_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .and he h, hag => .and he (qf_local h (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz))
  | _, .or h, hag => .or fun e he => qf_local (h e he) (hag.sub fun z hz => by
      rw [occurs_free]; exact Inox.Local.occurs_exprs_mem he hz)
  | _, .imp ha hb, hag => .imp (qh_local ha (hag.sub fun z hz => by simp [occurs_free, hz]))
      (qf_local hb (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .assume hp h, hag => .assume
      (by rw [← Inox.FLocal.feval_local (hag.sub fun z hz => by simp [occurs_free, hz])]; exact hp)
      (qf_local h (hag.sub fun z hz => by simp [occurs_free, hz]))
  | _, .bool h, hag => .bool (by rw [← Inox.FLocal.feval_local hag]; exact h)
end

/-- `NF` depends only on the values of the free variables of the expression. -/
theorem nf_local {Pq : Program} {Sq : List Sig} {Γq : List (Id × Ty)} {m : Int} {e : Expr}
    (h : NF O G Pq D Sq Γq (.Env tys v1) m e) (hag : Inox.Local.Agree e v1 v2) :
    NF O G Pq D Sq Γq (.Env tys v2) m e :=
  ⟨qf_local h.1 hag, fun h1 h2 => by rw [← Inox.FLocal.feval_local hag]; exact h.2 h1 h2⟩

end Local

theorem lookup_app_ok {bs l : List Binding} {z : Id} {v : Value} (h : lookup_var bs z = .Ok v) :
    lookup_var (bs ++ l) z = .Ok v := by
  induction bs with
  | nil => simp [lookup_var] at h
  | cons b bs ih =>
    obtain ⟨y, w⟩ := b
    rw [List.cons_append, lookup_var]
    rw [lookup_var] at h
    split
    · next hz => rw [dite_eq_left hz] at h; exact h
    · next hz => rw [dite_eq_right hz] at h; exact ih h

theorem lookup_app_stuck {bs l : List Binding} {z : Id} (h : lookup_var bs z = .Stuck) :
    lookup_var (bs ++ l) z = lookup_var l z := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨y, w⟩ := b
    rw [List.cons_append, lookup_var]
    rw [lookup_var] at h
    split
    · next hz => rw [dite_eq_left hz] at h; cases h
    · next hz => rw [dite_eq_right hz] at h; exact ih h

theorem lookup_stuck_of_bind {xs : List Id} {as : List Value} {bs : List Binding} {z : Id}
    (h : bind_all xs as = .Ok bs) (hz : z ∉ xs) : lookup_var bs z = .Stuck := by
  cases hl : lookup_var bs z with
  | Ok w => exact absurd (bind_all_lookup h hl).2.1 hz
  | Stuck => rfl
  | OutOfFuel => exact absurd hl (Inox.Equivalent.lookup_not_oof _ _)

/-- The free variable of what a variable of the input is lowered to. -/
theorem ctxVar_free {e : Expr} {y z : Id} (h : ctxVar e = some y) (hz : occurs_free z e = true) :
    z = y := by
  unfold ctxVar at h
  split at h
  · cases h; simpa [occurs_free] using hz
  · cases h; simpa [occurs_free] using hz
  · cases h

/-- What a variable of the input is lowered to evaluates where its variable has a value. -/
theorem ctxVar_bound {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {tys : List TypeBinding}
    {vs : List Binding} {e : Expr} {y : Id} {v : Value} (h : ctxVar e = some y)
    (he : fevalA A G O P n (.Env tys vs) e = .Ok v) : ∃ w, lookup_var vs y = .Ok w := by
  unfold ctxVar at h
  split at h
  · cases h; exact ⟨v, by simpa [fevalA, env_vars] using he⟩
  · cases h
    rw [fevalA] at he
    split at he
    · next a ha => exact ⟨a, by simpa [fevalA, env_vars] using ha⟩
    · cases he
    · cases he
  · cases h

/-- What `ctx` lowers a variable of the input to has a variable of the query. -/
theorem ctx_target {L : Link} {R : InputRead} {x : Id} {e : Expr} {k : LK}
    (h : L.ctx R x = some (e, k)) : ∃ y, ctxVar e = some y := by
  unfold Link.ctx at h
  split at h
  · next y T _ _ =>
    split at h
    · obtain ⟨g, -, hg⟩ := Option.map_eq_some_iff.mp h
      cases hg
      exact ⟨y, rfl⟩
    · split at h
      · cases h; exact ⟨y, rfl⟩
      · split at h
        · cases h; exact ⟨y, rfl⟩
        · have h' : L.ctxD R y T = (e, k) := Option.some.inj h
          refine ⟨y, ?_⟩
          have := ctxVar_ctxD L R y T
          rw [h'] at this
          exact this
  · cases h

/-- The operands of `fkA` are lowered to variables. -/
theorem fkA_target {R : InputRead} {L : Link} {D : List Data} {S : List Sig} {Γt : List (Id × Ty)}
    {a a' : Expr} {k : LK} (h : fkA R L D S Γt a a' k = true) : ∃ y, a' = .Variable y := by
  simp only [fkA, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨h, -⟩ | h) | h
  · obtain ⟨-, y, -, -, -, rfl, -⟩ := fkL_spec h
    exact ⟨y, rfl⟩
  · obtain ⟨-, -, c, -, -, rfl, -⟩ := fkLam_spec h
    exact ⟨c, rfl⟩
  · obtain ⟨-, -, c, -, -, rfl, -⟩ := fkLamC_spec h
    exact ⟨c, rfl⟩


section Sound

variable {G : Graph} {O : Oracle} {Ps Pq : Program} {S : LSig} {R : InputRead} {L : Link}
  {D : List Data} {Sq : List Sig} {Γq : List (Id × Ty)} {cg : List (Ty × Id)} {ω : List (Id × Id)} {C : Codes}
  {Cd : Id → Value → Prop} {B : Int} {vars0 : List Binding} {env' : Env}
  (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF Ps) (hE : IsExt Ps)
  -- the codes of the function values that witness parameters are those of `cg`
  (hCg : ∀ U g, witFnKind cg U = some (.code g) → ∀ vars v,
    O.has_type Ps (.Env [] vars) v U = true → Cd g v)
  -- the lowering of Boolean expressions is sound
  (hLow : ∀ Γ env e e' fuel r, 0 ≤ fuel → env_types env = [] →
    EnvOk G O Pq S.ctors C S.kinds Cd B Γ env env' CT →
    lowersCheck S 1000 Γ e e' .prim = true → ftruth noGraph O Ps fuel env e = .Ok r →
    ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' e' = .Ok (.BoolV r))
  -- the constants of lambdas read as calls have the values of the constants
  (hσ : ∀ e' m v, 1 ≤ m → feval G O Pq m env' (lamSub L e') = .Ok v →
    feval G O Pq m env' e' = .Ok v)
  -- the operands of extensional equalities outside the quantifiers
  (hL0 : ∀ e e' k, fkA R L D Sq Γq e e' k = true → ∀ v,
    fevalA (asmC noGraph O Ps) noGraph O Ps 0 (.Env [] vars0) e = .Ok v →
    ∃ v', RelK O Ps (kindTy R L) k v v' ∧ ∃ N, ∀ m, N ≤ m → feval G O Pq m env' e' = .Ok v')
  -- the lambdas that capture integers that are the values of the variables of the query
  (hLc : ∀ c ps b h as, L.lm.lookup c = some (ps, b, h) → L.la.lookup c = some as →
    param_types ps = kindTys R L (.fn h ps.length) → ∀ vars,
    (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) →
    (∀ p ∈ as, ∃ i, lookup_var vars p.1 = .Ok (.IntV i) ∧
      lookup_var (env_vars env') p.2 = .Ok (.IntV i)) →
    ∃ v', RelK O Ps (kindTy R L) (.fn h ps.length)
        (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) v' ∧
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.Variable c) = .Ok v')
  -- and those whose closures' codes are named
  (hLcC : ∀ c ps b h as, L.lc.lookup c = some (ps, b, h) → L.la.lookup c = some as →
    (∀ p ∈ as, L.ψ.lookup p.1 = none) → param_types ps = kindTys R L (.code h) → ∀ vars,
    (∀ p ∈ as, occurs_free p.1 (.Lambda ps b) = true) →
    (∀ p ∈ as, ∃ i, lookup_var vars p.1 = .Ok (.IntV i) ∧
      lookup_var (env_vars env') p.2 = .Ok (.IntV i)) →
    ∃ v', RelK O Ps (kindTy R L) (.code h)
        (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b))) v' ∧
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.Variable c) = .Ok v')
include hO hEC hTW hE hCg hLow hσ hL0 hLc hLcC

/-- The lowering of negated quantifiers over propositions is sound. -/
theorem falseQ_sound :
    ∀ (n : Nat) (Γ : Id → Option (Expr × LK)) (X : List Id) (vars : List Binding) (e b' : Expr)
      (fuel : Int), 0 ≤ fuel → EnvOk G O Pq S.ctors C S.kinds Cd B Γ (.Env [] vars) env' CT →
      (∀ x, x ∉ X → lookup_var vars x = lookup_var vars0 x) →
      falseQ S R L D Sq Γq cg ω n Γ X e b' = true →
      ftruth noGraph O Ps fuel (.Env [] vars) e = .Ok false →
      (∀ p ∈ wits O Ps cg ω (.Env [] vars) e, WitL S.ctors C env' p cg ω CT) →
      KeysIn CT (witKeys cg ω e) →
      ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m b'
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by simp [falseQ] at h
  | n + 1, Γ, X, vars, e, b', fuel, h0, hEo, hX, h, he, hw, hK => by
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
        have hE' := envOk_wctx (ω := ω) hO hTW hCg (by simp [capture, env_types]) hEo hp hbs (fun p hp' => hw p (.inl hp'))
          (fnKeys_of (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inl hk))
        rw [hx] at hb hw
        refine falseQ_sound n _ _ _ body b' Nw hNw hE' ?_ h hb
          (fun p hp' => hw p (.inr (.inr hp')))
          (hK.mono fun k hk => by simp only [witKeys, List.mem_append]; exact .inr (.inr hk))
        intro x hx'
        simp only [List.mem_append, not_or] at hx'
        rw [Inox.SameUpTo.lookup_append_bind _ _ _ _ hbs x hx'.1]
        exact hX x hx'.2
      · cases h
    · -- an implication from `true`
      split at h
      · next b'' =>
        obtain ⟨N, hN⟩ := falseQ_sound n Γ X vars e b'' fuel h0 hEo hX h
          he hw (by simpa [witKeys] using hK)
        exact ⟨N, fun m hm => ⟨.imp (.bool (by rw [fevalA])) (hN m hm).1,
          fun hf hs => feval_implies_true ((hN m hm).2 (by simpa [hasFnEq] using hf)
            (evalShape_implies hs).2)⟩⟩
      · cases h
    · -- a proposition
      have hL : ∀ a a' k, (fkQ R L D Sq Γq Γ X a a' k = true ∨ fkQ R L D Sq Γq Γ X a a' k = true) →
          ∀ v, fevalA (asmC noGraph O Ps) noGraph O Ps fuel (.Env [] vars) a = .Ok v →
          ∃ v', RelK O Ps (kindTy R L) k v v' ∧ ∃ N, ∀ m, N ≤ m →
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
        · obtain ⟨ps, b, c, h, as, ps', b', rfl, rfl, rfl, hlm, hren, hla, hcap, hfree, hTs, hψa⟩ :=
            fkCapC_spec hk
          simp only [fevalA] at hv
          cases hv
          -- the lambda of the link is this one, or this one with its parameters renamed
          have hTs' : param_types ps' = kindTys R L (.code h) := by
            rcases hren with ⟨rfl, rfl⟩ | hren
            · exact hTs
            · exact (lamRen_spec hren).1.trans hTs
          suffices hs : ∃ v', RelK O Ps (kindTy R L) (.code h)
              (.ClosureV ps' b' (capture (.Env [] vars) (.Lambda ps' b'))) v' ∧
              ∃ N, ∀ m, N ≤ m → feval G O Pq m env' (.Variable c) = .Ok v' by
            rcases hren with ⟨rfl, rfl⟩ | hren
            · exact hs
            · obtain ⟨v', hr, hN⟩ := hs
              exact ⟨v', relK_lamRen hO hren hr, hN⟩
          refine hLcC c ps' b' h as hlm hla hψa hTs' vars hfree fun p hp => ?_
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
            (wpath e).any (exprEq 1000 a) && falseQ S R L D Sq Γq cg ω n Γ X a a') = true →
          ftruthA (asmC noGraph O Ps) noGraph O Ps fuel (.Env [] vars) a = .Ok false →
          ∃ N, ∀ m, N ≤ m → NF O G Pq D Sq Γq env' m a' := by
        intro a a' ha hh
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at ha
        rcases ha with ha | ⟨⟨a0, ha0, hae⟩, ha⟩
        · exact hFB a a' ha hh
        · obtain rfl := exprEq_eq _ _ _ hae
          exact falseQ_sound n Γ X vars _ a' fuel h0 hEo hX ha hh
            (fun p hp => hw p (wits_wpath _ _ ha0 p hp))
            (hK.mono (witKeys_wpath _ _ ha0))
      exact (plow_sound (Rel := RelK O Ps (kindTy R L)) (D := D) (Sq := Sq) (Γq := Γq) hL hB
        (fun k v w v' w' a b a' b' m hf _ hv hw h ha hb =>
          extP_kind (L := L) hO hEC hE (fkQ_kind hf) hv hw h ha hb)
        (fun k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb =>
          extN_kind hO hEC hE (fkQ_kind hf) (fkQ_kind hf') hc hv hw h ha hb)
        (fun _ h => by cases h) hHF hO (fun _ _ _ hv => relK_code_closure hv)
        (fun _ _ _ _ _ _ _ _ hv hw => relK_code_eq hO hEC hE hv hw) 1000).2.1 e b' h he

end Sound

end Inox.Joined
