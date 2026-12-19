/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Translation

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## Terms without binders -/

theorem noBinder_andT : ∀ ts : List SmtTerm, (∀ t ∈ ts, noBinder t = true) →
    noBinder (andT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [andT, noBinder, Bool.and_eq_true]
    exact ⟨h t (.head _), noBinder_andT ts fun u hu => h u (.tail _ hu)⟩

theorem noBinder_orT : ∀ ts : List SmtTerm, (∀ t ∈ ts, noBinder t = true) →
    noBinder (orT ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [orT, noBinder, Bool.and_eq_true]
    exact ⟨h t (.head _), noBinder_orT ts fun u hu => h u (.tail _ hu)⟩

theorem noBinder_spine : ∀ (us : List SmtTerm) (f : SmtTerm), noBinder f = true →
    (∀ u ∈ us, noBinder u = true) → noBinder (spine f us) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, h =>
    noBinder_spine as (.Apply f a) (by simp [noBinder, hf, h a (.head _)])
      fun u hu => h u (.tail _ hu)

theorem all_of_zip {α β : Type} {Q : α → Prop} : ∀ {l : List α} {m : List β},
    l.length = m.length → (∀ p ∈ l.zip m, Q p.1) → ∀ a ∈ l, Q a
  | [], _, _, _, _, ha => by cases ha
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | a :: l, b :: m, hl, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h (x, b) (.head _)
    · exact all_of_zip (by simpa using hl) (fun p hp => h p (.tail _ hp)) x hx

section NoBinder
variable {D : List Data}

/-- The term of an expression of the fragment has no binder. -/
theorem noBinder_tr {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : noBinder (tr D S Γ e) = true := by
  induction h with
  | var hx hT => simp [tr, hx, noBinder]
  | int i => rfl
  | bool b => rfl
  | @and Γ es _ ih =>
    simp only [tr, trs_eq]
    exact noBinder_andT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @or Γ es _ ih =>
    simp only [tr, trs_eq]
    exact noBinder_orT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @invoke Γ s args hs hl _ _ ih =>
    simp only [tr, hs, trs_eq]
    refine noBinder_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noBinder (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @app Γ f args As B s hs hf hl _ ihf ih =>
    simp only [tr, tyE_eq hf, hs, trs_eq]
    refine noBinder_spine _ _ rfl fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ihf
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact all_of_zip (Q := fun a => noBinder (tr D S Γ a) = true) hl ih e he
  | assume _ _ _ ihb => simpa [tr] using ihb
  | @adt Γ c d i fs args hc hl _ ih =>
    simp only [tr, hc, trs_eq]
    refine noBinder_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noBinder (tr D S Γ a) = true) (by simpa using hl) ih e he
  | @tuple Γ es Ts hT hl hes ih =>
    obtain ⟨_, d, _, _, _, hT'⟩ := fragTy_tuple hT
    simp only [tr, tyEs_of hl hes, hT', trs_eq]
    refine noBinder_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noBinder (tr D S Γ a) = true) hl ih e he
  | tupSel _ _ _ ih => simp only [tr]; split <;> simp_all [noBinder]
  | isCons hc _ ih => simpa [tr, hc, noBinder] using ih
  | sel hx _ ih => simpa [tr, hx, noBinder] using ih
  | frac _ => simp only [tr, lit, noBinder]; split <;> (try split) <;> (try split) <;> simp [noBinder]
  | setEmpty _ => simp [tr, trs, noBinder]
  | setOne _ _ ih => simpa [tr, trs, noBinder] using ih
  | _ => simp only [tr]; (try split) <;> (try split) <;> simp_all [noBinder]

end NoBinder

theorem applyAll_setConsts (M : SmtModel) (σ : List (native_String × SmtType × SmtValue)) :
    ∀ fv ws, applyAll (setConsts M σ) fv ws = applyAll M fv ws
  | _, [] => rfl
  | fv, w :: ws => by
    simp only [applyAll]
    rw [model_eval_apply_setConsts]
    exact applyAll_setConsts M σ _ ws

theorem wf_setConsts {M : SmtModel} {σ : List (native_String × SmtType × SmtValue)}
    (hw : model_wf M)
    (hσ : ∀ e ∈ σ, __smtx_typeof_value e.2.2 = e.2.1 ∧
      __smtx_value_canonical M.usortDom e.2.2 = true) :
    model_wf (setConsts M σ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, h3, h4⟩
  · intro isVar s T hT
    simp only [setConsts]
    split
    · exact h1 _ _ _ hT
    · split
      · rename_i e he
        unfold bindingOf at he
        have hp := List.find?_some he
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        rw [← hp.2]; exact (hσ e (List.mem_of_find?_eq_some he)).1
      · exact h1 _ _ _ hT
  · intro isVar s T hT
    simp only [setConsts]
    split
    · exact h2 _ _ _ hT
    · split
      · rename_i e he
        unfold bindingOf at he
        exact (hσ e (List.mem_of_find?_eq_some he)).2
      · exact h2 _ _ _ hT

variable {D : List Data}

/-! ## Models with a bound variable -/

theorem wf_push {M : SmtModel} (hw : model_wf M) (s : native_String) {T : SmtType}
    {w : SmtValue} (hT : __smtx_typeof_value w = T)
    (hc : __smtx_value_canonical M.usortDom w = true) :
    model_wf (native_model_push M s T w) := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨?_, ?_, h3, h4⟩
  · intro isVar s' T' hT'
    simp only [native_model_push]
    split
    · next hk =>
      simp only [SmtModelKey.mk.injEq] at hk
      rw [hk.2.2]; exact hT
    · exact h1 _ _ _ hT'
  · intro isVar s' T' hT'
    simp only [native_model_push]
    split
    · exact hc
    · exact h2 _ _ _ hT'

theorem lookup_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue)
    (a : native_String) (A : SmtType) :
    native_model_lookup (native_model_push M s T w) a A = native_model_lookup M a A := by
  simp [native_model_lookup, native_model_push, model_key]

theorem var_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    native_model_var_lookup (native_model_push M s T w) s T = w := by
  simp [native_model_var_lookup, native_model_push]

theorem model_eval_apply_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    __smtx_model_eval_apply (native_model_push M s T w) = __smtx_model_eval_apply M := rfl

theorem applyAll_push (M : SmtModel) (s : native_String) (T : SmtType) (w : SmtValue) :
    ∀ fv ws, applyAll (native_model_push M s T w) fv ws = applyAll M fv ws
  | _, [] => rfl
  | fv, u :: ws => by
    simp only [applyAll]
    rw [model_eval_apply_push]
    exact applyAll_push M s T w _ ws

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

theorem callsOk_push {n : Int} {M : SmtModel} (hc : CallsOk G O P D S n M) (s : native_String)
    (T : SmtType) (w : SmtValue) : CallsOk G O P D S n (native_model_push M s T w) := by
  refine hc.of_same fun s' hs' ws => ?_
  simp only [__smtx_model_eval]
  rw [applyAll_push, lookup_push]

/-- The model `M` where the bound variable of `x` and the constant of `x` have the value `w`. -/
def boundModel (D : List Data) (M : SmtModel) (x : Id) (T : Ty) (w : SmtValue) : SmtModel :=
  setConsts (native_model_push M (nm x) (trT D T) w) [(nm x, trT D T, w)]

theorem bindingValues_bound (M : SmtModel) (x : Id) (T : Ty) (w : SmtValue) :
    bindingValues (native_model_push M (nm x) (trT D T) w) (boundSubst (ptys D [(x, T)])) =
      [(nm x, trT D T, w)] := by
  simp [bindingValues, boundSubst, ptys, __smtx_model_eval, var_push]

/-- The term of the body of a quantifier, with the bound variable for the constant of its
parameter, has, where the bound variable has the value `w`, the value of the term in the model
where the constant has it. -/
theorem eval_bound {S : List Sig} {x : Id} {T : Ty} (hB : QBinder D S x T) (M : SmtModel)
    (w : SmtValue) {Γ : List (Id × Ty)} {b : Expr} {U : Ty} (hb : HasTy D S ((x, T) :: Γ) b U) :
    __smtx_model_eval (native_model_push M (nm x) (trT D T) w)
        (substSmt (boundSubst (ptys D [(x, T)])) (tr D S ((x, T) :: Γ) b)) =
      __smtx_model_eval (boundModel D M x T w) (tr D S ((x, T) :: Γ) b) := by
  rw [eval_subst _ _ _ (noBinder_tr hb), bindingValues_bound]
  · rfl
  · intro e he
    simp only [boundSubst, ptys, List.map, List.mem_singleton] at he
    subst he
    exact ⟨hB.unreserved, rfl⟩

theorem wf_bound {M : SmtModel} (hw : model_wf M) (x : Id) (T : Ty) {w : SmtValue}
    (hT : __smtx_typeof_value w = trT D T) (hc : __smtx_value_canonical M.usortDom w = true) :
    model_wf (boundModel D M x T w) := by
  refine wf_setConsts (wf_push hw _ hT hc) ?_
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨hT, hc⟩

theorem lookup_bound_other {M : SmtModel} {x : Id} {T : Ty} {w : SmtValue} {a : native_String}
    {A : SmtType} (h : ¬ (a = nm x ∧ A = trT D T)) :
    native_model_lookup (boundModel D M x T w) a A = native_model_lookup M a A := by
  rw [boundModel, lookup_setConsts]
  have : bindingOf [(nm x, trT D T, w)] a A = none := by
    simp only [bindingOf, List.find?_cons, List.find?_nil]
    split
    · next hk =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      exact absurd ⟨hk.1.symm, hk.2.symm⟩ h
    · rfl
  rw [this, lookup_push]

theorem lookup_bound_self (M : SmtModel) (x : Id) (T : Ty) (w : SmtValue) :
    native_model_lookup (boundModel D M x T w) (nm x) (trT D T) = w := by
  rw [boundModel, lookup_setConsts]
  simp [bindingOf]

theorem callsOk_bound {S : List Sig} {x : Id} {T : Ty} (hB : QBinder D S x T) {n : Int}
    {M : SmtModel} (hc : CallsOk G O P D S n M) (w : SmtValue) :
    CallsOk G O P D S n (boundModel D M x T w) := by
  refine hc.of_same fun s' hs' ws => ?_
  simp only [__smtx_model_eval]
  rw [boundModel, applyAll_setConsts, applyAll_push, ← boundModel,
    lookup_bound_other (fun h => hB.fresh s' hs' (nm_inj h.1).symm)]

/-- The environment of the body of a quantifier, at the value `u` of its parameter. -/
theorem envTy_bound {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    (hE : EnvTy D Γ (.Env tys vars)) {x : Id} {T : Ty} {u : Value} (hu : HasV D u T) :
    EnvTy D ((x, T) :: Γ) (.Env tys (.Binding x u :: vars)) := by
  intro y U hy v hv
  rw [List.lookup_cons] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    simp only [env_vars, lookup_var, dite_true] at hv
    cases hv
    exact hu
  · have hne : (y == x) = false := by simp [hyx]
    rw [hne] at hy
    simp only [env_vars, lookup_var, hyx, dite_false] at hv
    exact hE y U hy v hv

theorem varsOk_bound {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    {M : SmtModel} (hV : VarsOk D Γ (.Env tys vars) M) (x : Id) (T : Ty) (u : Value) :
    VarsOk D ((x, T) :: Γ) (.Env tys (.Binding x u :: vars)) (boundModel D M x T (trV D u)) := by
  intro y U hy v hv
  rw [List.lookup_cons] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [beq_self_eq_true, Option.some.injEq] at hy
    subst hy
    simp only [env_vars, lookup_var, dite_true] at hv
    cases hv
    simp only [__smtx_model_eval]
    exact lookup_bound_self _ _ _ _
  · have hne : (y == x) = false := by simp [hyx]
    rw [hne] at hy
    simp only [env_vars, lookup_var, hyx, dite_false] at hv
    simp only [__smtx_model_eval]
    rw [lookup_bound_other (fun h => hyx (nm_inj h.1))]
    exact hV y U hy v hv

end Agree

/-! ## Values of the parameters -/

/-- The sorts of the values of constructors, applied to some of their arguments. -/
def DtcTy : SmtType → Prop
  | .Datatype _ _ => True
  | .None => True
  | .DtcAppType _ U => DtcTy U
  | _ => False

theorem dtcTy_rec (s : native_String) (dd : SmtDatatypeDecl) :
    ∀ (d : SmtDatatype) (n : Nat), DtcTy (__smtx_typeof_dt_cons_value_rec (.Datatype s dd) d n)
  | .null, n => by cases n <;> simp [__smtx_typeof_dt_cons_value_rec, DtcTy]
  | .sum .unit d, 0 => by simp [__smtx_typeof_dt_cons_value_rec, DtcTy]
  | .sum (.cons U c) d, 0 => by
    simp only [__smtx_typeof_dt_cons_value_rec, DtcTy]
    exact dtcTy_rec s dd (.sum c d) 0
  | .sum c d, n + 1 => by
    simp only [__smtx_typeof_dt_cons_value_rec]
    exact dtcTy_rec s dd d n

/-- A value of the sort of a constructor applied to some of its arguments has the sort of a
constructor applied to more of them, or of a datatype. -/
theorem dtcTy_of_app : ∀ (v : SmtValue) {T U : SmtType},
    __smtx_typeof_value v = .DtcAppType T U → DtcTy U
  | .DtCons s dd n, T, U, h => by
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this
    exact this
  | .Apply f a, T, U, h => by
    simp only [__smtx_typeof_value] at h
    generalize hf : __smtx_typeof_value f = F at h
    cases F
    case DtcAppType A B =>
      have ih := dtcTy_of_app f hf
      simp only [__smtx_typeof_apply_value, __smtx_typeof_guard, native_ite, native_Teq] at h
      by_cases h1 : A = SmtType.None
      · simp [h1] at h
      · by_cases h2 : A = __smtx_typeof_value a
        · have h1' : decide (A = SmtType.None) = false := by simpa using h1
          have h2' : decide (A = __smtx_typeof_value a) = true := by simpa using h2
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at h
          subst h; exact ih
        · simp [h1, h2] at h
    all_goals simp [__smtx_typeof_apply_value] at h
  | .Binary w x, T, U, h => by
    simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  | .Map m, T, U, h => by
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  | .Set m, T, U, h => by
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  | .Seq q, T, U, h => by
    simp only [__smtx_typeof_value] at h
    rcases typeof_seq_value_shape q with ⟨_, h'⟩ | h' <;> rw [h'] at h <;> cases h
  | .Char c, T, U, h => by
    simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  | .NotValue, _, _, h | .Boolean _, _, _, h | .Numeral _, _, _, h | .Real _, _, _, h
  | .Fun _ _ _, _, _, h | .UValue _ _, _, _, h | .RegLan _, _, _, h => by
    simp [__smtx_typeof_value] at h

theorem dtcTy_apply (f a : SmtValue) : DtcTy (__smtx_typeof_value (.Apply f a)) := by
  simp only [__smtx_typeof_value]
  generalize hf : __smtx_typeof_value f = F
  cases F
  case DtcAppType A B =>
    have := dtcTy_of_app f hf
    simp only [__smtx_typeof_apply_value, __smtx_typeof_guard, native_ite, native_Teq]
    by_cases h1 : A = SmtType.None
    · simp [h1, DtcTy]
    · by_cases h2 : A = __smtx_typeof_value a
      · have h1' : decide (A = SmtType.None) = false := by simpa using h1
        have h2' : decide (A = __smtx_typeof_value a) = true := by simpa using h2
        simp only [h1', h2', Bool.false_eq_true, ↓reduceIte]
        exact this
      · simp [h1, h2, DtcTy]
  all_goals simp [__smtx_typeof_apply_value, DtcTy]

theorem int_of_typeof {w : SmtValue} (h : __smtx_typeof_value w = .Int) : ∃ i, w = .Numeral i := by
  cases w
  case Numeral i => exact ⟨i, rfl⟩
  case Apply f a => have := dtcTy_apply f a; rw [h] at this; exact this.elim
  case DtCons s dd n =>
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this; exact this.elim
  case Binary => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  case Map m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Set m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  case Seq q =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_seq_value_shape q with ⟨_, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Char => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  all_goals simp [__smtx_typeof_value] at h

theorem bool_of_typeof {w : SmtValue} (h : __smtx_typeof_value w = .Bool) :
    ∃ b, w = .Boolean b := by
  cases w
  case Boolean b => exact ⟨b, rfl⟩
  case Apply f a => have := dtcTy_apply f a; rw [h] at this; exact this.elim
  case DtCons s dd n =>
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this; exact this.elim
  case Binary => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  case Map m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Set m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  case Seq q =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_seq_value_shape q with ⟨_, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Char => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  all_goals simp [__smtx_typeof_value] at h

/-- A value of Logos of the sort of the bit vectors of width `w` is that of a bit vector of that
width. -/
theorem bv_of_typeof {w : SmtValue} {wd : Int} (hw : 0 < wd)
    (h : __smtx_typeof_value w = .BitVec wd.toNat) :
    ∃ x, w = .Binary wd x ∧ 0 ≤ x ∧ x < 2 ^ wd.toNat := by
  cases w
  case Binary m x =>
    simp only [__smtx_typeof_value] at h
    revert h
    unfold native_ite
    split
    · next hc =>
      intro h
      simp only [native_and, native_zleq, native_zeq, Bool.and_eq_true,
        decide_eq_true_eq] at hc
      simp only [SmtType.BitVec.injEq, native_int_to_nat] at h
      have hm : m = wd := by
        have h0 : (0 : Int) ≤ m := hc.1
        rw [← Int.toNat_of_nonneg h0, ← Int.toNat_of_nonneg (Int.le_of_lt hw)]
        exact congrArg _ h
      subst hm
      have hx : x = x % 2 ^ m.toNat := by
        have := hc.2; simp only [native_mod_total, int_pow2_eq hc.1] at this; exact this
      have hp := two_pow_pos m.toNat
      refine ⟨x, rfl, ?_, ?_⟩
      · rw [hx]; exact Int.emod_nonneg _ (by omega)
      · rw [hx]; exact Int.emod_lt_of_pos _ hp
    · intro h; cases h
  case Apply f a => have := dtcTy_apply f a; rw [h] at this; exact this.elim
  case DtCons s dd n =>
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this; exact this.elim
  case Map m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Set m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  case Seq q =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_seq_value_shape q with ⟨_, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Char => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  all_goals simp [__smtx_typeof_value] at h

/-- A value of Logos of the sort of characters is a valid character. -/
theorem char_of_typeof {w : SmtValue} (h : __smtx_typeof_value w = .Char) :
    ∃ c, w = .Char c ∧ c < 196608 := by
  cases w
  case Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h
    · next hc => exact ⟨c, rfl, by simpa [native_char_valid] using hc⟩
    · cases h
  case Apply f a => have := dtcTy_apply f a; rw [h] at this; exact this.elim
  case DtCons s dd n =>
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this; exact this.elim
  case Binary => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  case Map m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Set m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  case Seq q =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_seq_value_shape q with ⟨_, h'⟩ | h' <;> rw [h'] at h <;> cases h
  all_goals simp [__smtx_typeof_value] at h

/-- A sequence of Logos of characters is the packing of valid characters. -/
theorem seq_char_of_typeof : ∀ {q : SmtSeq}, __smtx_typeof_seq_value q = .Seq .Char →
    ∃ cs : List Nat, q = native_pack_string cs ∧ ∀ c ∈ cs, c < 196608
  | .empty T, h => by
    simp only [__smtx_typeof_seq_value, SmtType.Seq.injEq] at h
    subst h
    exact ⟨[], rfl, by simp⟩
  | .cons v vs, h => by
    simp only [__smtx_typeof_seq_value, native_ite, native_Teq] at h
    by_cases hc : SmtType.Seq (__smtx_typeof_value v) = __smtx_typeof_seq_value vs
    · simp only [hc, decide_true, if_true] at h
      rw [h] at hc
      simp only [SmtType.Seq.injEq] at hc
      obtain ⟨c, rfl, hcv⟩ := char_of_typeof hc
      obtain ⟨cs, rfl, hcs⟩ := seq_char_of_typeof h
      exact ⟨c :: cs, rfl, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hcv, hcs⟩⟩
    · simp [hc] at h

/-- A value of Logos of the sort of strings is that of a string of Inox of valid characters. -/
theorem str_of_typeof {D : List Data} {w : SmtValue} (h : __smtx_typeof_value w = .Seq .Char) :
    ∃ u, trV D u = w ∧ HasV D u .StringType := by
  cases w
  case Seq q =>
    simp only [__smtx_typeof_value] at h
    obtain ⟨cs, rfl, hcs⟩ := seq_char_of_typeof h
    refine ⟨.StringV (cs.map Int.ofNat), ?_, ?_⟩
    · simp only [trV, List.map_map]
      congr 2
      conv_rhs => rw [← List.map_id cs]
      exact List.map_congr_left fun _ _ => rfl
    · simp only [HasV, List.mem_map]
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨Int.natCast_nonneg c, Int.ofNat_lt.mpr (hcs c hc)⟩
  case Apply f a => have := dtcTy_apply f a; rw [h] at this; exact this.elim
  case DtCons s dd n =>
    have := dtcTy_rec s dd (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) n
    simp only [__smtx_typeof_value] at h
    rw [h] at this; exact this.elim
  case Binary => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  case Map m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨_, _, h'⟩ | h' <;> rw [h'] at h <;> cases h
  case Set m =>
    simp only [__smtx_typeof_value] at h
    rcases typeof_map_value_shape m with ⟨A, B, h'⟩ | h' <;> rw [h'] at h
    · cases B <;> simp [__smtx_map_to_set_type] at h
    · simp [__smtx_map_to_set_type] at h
  case Char => simp only [__smtx_typeof_value, native_ite] at h; split at h <;> cases h
  all_goals simp [__smtx_typeof_value] at h

/-! ## Values of datatypes -/

theorem chainT_inj {s s' : native_String} {dd dd' : SmtDatatypeDecl} :
    ∀ {Us Vs : List SmtType}, chainT (.Datatype s dd) Us = chainT (.Datatype s' dd') Vs →
      s = s' ∧ dd = dd' ∧ Us = Vs
  | [], [], h => by simp only [chainT, SmtType.Datatype.injEq] at h; exact ⟨h.1, h.2, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [chainT] at h
  | U :: Us, V :: Vs, h => by
    simp only [chainT, SmtType.DtcAppType.injEq] at h
    obtain ⟨h1, h2, h3⟩ := chainT_inj h.2
    exact ⟨h1, h2, by rw [h.1, h3]⟩

theorem chainT_shape (s : native_String) (dd : SmtDatatypeDecl) (Us : List SmtType) :
    chainT (.Datatype s dd) Us = .Datatype s dd ∨
      ∃ A B, chainT (.Datatype s dd) Us = .DtcAppType A B := by
  cases Us
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl⟩

/-- A value of a datatype, or of a constructor applied to some of its fields, is a constructor
applied to values of the sorts of its fields. -/
theorem spine_of_typeof {s0 : native_String} {dd0 : SmtDatatypeDecl} :
    ∀ (w : SmtValue) (Us : List SmtType),
      __smtx_typeof_value w = chainT (.Datatype s0 dd0) Us →
      ∃ s dd i as Vs, w = applyVs (.DtCons s dd i) as ∧
        __smtx_typeof_value (.DtCons s dd i) = chainT (.Datatype s0 dd0) (Vs ++ Us) ∧
        List.Forall₂ (fun a V => __smtx_typeof_value a = V) as Vs
  | .DtCons s dd i, Us, h => ⟨s, dd, i, [], [], rfl, h, .nil⟩
  | .Apply f a, Us, h => by
    have hne := chainT_ne (T := .Datatype s0 dd0) (by simp) Us
    simp only [__smtx_typeof_value] at h
    generalize hf : __smtx_typeof_value f = F at h
    cases F
    case DtcAppType A B =>
      simp only [__smtx_typeof_apply_value, __smtx_typeof_guard, native_ite, native_Teq] at h
      by_cases h1 : A = SmtType.None
      · simp [h1] at h; exact absurd h.symm hne
      · by_cases h2 : A = __smtx_typeof_value a
        · have h1' : decide (A = SmtType.None) = false := by simpa using h1
          have h2' : decide (A = __smtx_typeof_value a) = true := by simpa using h2
          simp only [h1', h2', Bool.false_eq_true, ↓reduceIte] at h
          subst h
          obtain ⟨s, dd, i, as, Vs, rfl, hc, hs⟩ := spine_of_typeof f (A :: Us) (by rw [hf]; rfl)
          refine ⟨s, dd, i, as ++ [a], Vs ++ [A], (applyVs_snoc _ _ _).symm, ?_, ?_⟩
          · simpa using hc
          · exact forall₂_snoc hs h2.symm
        · simp [h1, h2] at h; exact absurd h.symm hne
    all_goals simp [__smtx_typeof_apply_value] at h; exact absurd h.symm hne
  | .Binary w x, Us, h => by
    simp only [__smtx_typeof_value, native_ite] at h
    rcases chainT_shape s0 dd0 Us with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;> split at h <;> cases h
  | .Map m, Us, h => by
    simp only [__smtx_typeof_value] at h
    rcases chainT_shape s0 dd0 Us with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;>
      rcases typeof_map_value_shape m with ⟨_, _, h''⟩ | h'' <;> rw [h''] at h <;> cases h
  | .Set m, Us, h => by
    simp only [__smtx_typeof_value] at h
    rcases chainT_shape s0 dd0 Us with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;>
      rcases typeof_map_value_shape m with ⟨A, B, h''⟩ | h'' <;> rw [h''] at h <;>
      first | (cases B <;> simp [__smtx_map_to_set_type] at h) | simp [__smtx_map_to_set_type] at h
  | .Seq q, Us, h => by
    simp only [__smtx_typeof_value] at h
    rcases chainT_shape s0 dd0 Us with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;>
      rcases typeof_seq_value_shape q with ⟨_, h''⟩ | h'' <;> rw [h''] at h <;> cases h
  | .Char c, Us, h => by
    simp only [__smtx_typeof_value, native_ite] at h
    rcases chainT_shape s0 dd0 Us with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;> split at h <;> cases h
  | .NotValue, Us, h | .Boolean _, Us, h | .Numeral _, Us, h | .Real _, Us, h
  | .Fun _ _ _, Us, h | .UValue _ _, Us, h | .RegLan _, Us, h => by
    simp only [__smtx_typeof_value] at h
    rcases chainT_shape s0 dd0 Us with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h

theorem sizeOf_le_applyVs : ∀ (as : List SmtValue) (f : SmtValue), sizeOf f ≤ sizeOf (applyVs f as)
  | [], f => by simp [applyVs]
  | a :: as, f => by
    have := sizeOf_le_applyVs as (.Apply f a)
    simp only [applyVs, List.foldl_cons] at this ⊢
    simp only [SmtValue.Apply.sizeOf_spec] at this
    omega

theorem sizeOf_lt_applyVs : ∀ (as : List SmtValue) (f : SmtValue) {a : SmtValue}, a ∈ as →
    sizeOf a < sizeOf (applyVs f as)
  | [], _, _, h => by cases h
  | b :: as, f, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · have := sizeOf_le_applyVs as (.Apply f a)
      simp only [applyVs, List.foldl_cons] at this ⊢
      simp only [SmtValue.Apply.sizeOf_spec] at this
      omega
    · exact sizeOf_lt_applyVs as (.Apply f b) h

theorem forall₂_imp_mem2 {α β : Type} {R Q : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b ∈ m, R a b → Q a b) →
      List.Forall₂ Q l m
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, .cons h hs, f =>
    .cons (f _ (.head _) _ (.head _) h)
      (forall₂_imp_mem2 hs fun a ha b hb => f a (.tail _ ha) b (.tail _ hb))

theorem values_of_forall₂ {D : List Data} : ∀ {as : List SmtValue} {Ts : List Ty},
    List.Forall₂ (fun a T => ∃ u, trV D u = a ∧ HasV D u T) as Ts →
    ∃ us, us.map (trV D) = as ∧ List.Forall₂ (HasV D) us Ts
  | [], [], .nil => ⟨[], rfl, .nil⟩
  | _ :: _, _ :: _, .cons ⟨u, hu, hT⟩ hs => by
    obtain ⟨us, rfl, hus⟩ := values_of_forall₂ hs
    exact ⟨u :: us, by simp [hu], .cons hT hus⟩

/-- The typing of values of a type of tuples is that of its components. -/
theorem wf_tuple_of {O : Oracle} {P : Program} {env : Env} {vs : List Value} {Ts : List Ty}
    (h : O.WF (.have_types P env vs Ts)) : O.WF (.has_type P env (.TupleV vs) (.TupleType Ts)) :=
  Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    rw [h.agree hqa Oracle.consistent_detAnswer]

theorem ht_wf {Q : Ty → Prop} {O : Oracle} {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T → O.WF (.has_type P env u T)) :
    ∀ (vs : List Value) (Ts : List Ty) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ T ∈ Ts, Q T ∧ FragTy D T) → O.WF (.have_types P env vs Ts)
  | [], [], _, _, _ => by wf_leaf
  | [], _ :: _, _, _, _ => by wf_leaf
  | _ :: _, [], _, _, _ => by wf_leaf
  | v :: vs, T :: Ts, env, hv, hT => by
    obtain ⟨β, h1⟩ := ih v T env (hv v (.head _)) (hT T (.head _)).1 (hT T (.head _)).2
    exact wf_have_types_cons h1 fun _ =>
      ht_wf ih vs Ts env (fun w hw => hv w (.tail _ hw)) (fun U hU => hT U (.tail _ hU))

theorem ht_iff {Q : Ty → Prop} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ihw : ∀ u T env, sizeOf u < k → Q T → FragTy D T → O.WF (.has_type P env u T))
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T →
      (O.has_type P env u T = true ↔ HasV D u T)) :
    ∀ (vs : List Value) (Ts : List Ty) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ T ∈ Ts, Q T ∧ FragTy D T) →
      (O.have_types P env vs Ts = true ↔ HasVs D vs Ts)
  | [], [], _, _, _ => by simp (disch := wf_leaf) [hO.have_types, HasVs]
  | [], _ :: _, _, _, _ => by simp (disch := wf_leaf) [hO.have_types, HasVs]
  | _ :: _, [], _, _, _ => by simp (disch := wf_leaf) [hO.have_types, HasVs]
  | v :: vs, T :: Ts, env, hv, hT => by
    rw [hO.have_types _ _ _ _ (ht_wf ihw (v :: vs) (T :: Ts) env hv hT)]
    simp only [HasVs, Bool.and_eq_true]
    rw [ih v T env (hv v (.head _)) (hT T (.head _)).1 (hT T (.head _)).2,
      ht_iff hO ihw ih vs Ts env (fun w hw => hv w (.tail _ hw)) (fun U hU => hT U (.tail _ hU))]

theorem ht_hasV {Q : Ty → Prop} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T →
      O.WF (.has_type P env u T) → O.has_type P env u T = true → HasV D u T) :
    ∀ (vs : List Value) (Ts : List Ty) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ T ∈ Ts, Q T ∧ FragTy D T) →
      O.WF (.have_types P env vs Ts) → O.have_types P env vs Ts = true → HasVs D vs Ts
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, hw, h => by rw [hO.have_types _ _ _ _ hw] at h; simp at h
  | _ :: _, [], _, _, _, hw, h => by rw [hO.have_types _ _ _ _ hw] at h; simp at h
  | v :: vs, T :: Ts, env, hv, hT, hw, h => by
    have h1 := hO.wf_have_types_head hw h
    have h2 := hO.wf_have_types_tail hw h
    rw [hO.have_types _ _ _ _ hw, Bool.and_eq_true] at h
    exact ⟨ih v T env (hv v (.head _)) (hT T (.head _)).1 (hT T (.head _)).2 h1 h.1,
      ht_hasV hO ih vs Ts env (fun w hw => hv w (.tail _ hw)) (fun U hU => hT U (.tail _ hU)) h2 h.2⟩

theorem tup_sizes {vs : List Value} {k : Nat} (hk : sizeOf (Value.TupleV vs) < k + 1) :
    ∀ v ∈ vs, sizeOf v < k := fun v hv => by
  have := List.sizeOf_lt_of_mem hv
  simp only [Value.TupleV.sizeOf_spec] at hk
  omega

theorem tup_fields {D : List Data} {Ts : List Ty} (hs : simpleTyL Ts = true)
    (hT : FragTy D (.TupleType Ts)) : ∀ T ∈ Ts, simpleTy T = true ∧ FragTy D T :=
  fun T hT' => ⟨simpleTyL_mem hs T hT', (fragTy_tuple hT).1 T hT'⟩

theorem tup_fieldsN {ns : List Id} {D : List Data} {Ts : List Ty} (hs : simpleTyNL ns Ts = true)
    (hT : FragTy D (.TupleType Ts)) : ∀ T ∈ Ts, simpleTyN ns T = true ∧ FragTy D T :=
  fun T hT' => ⟨simpleTyNL_mem hs T hT', (fragTy_tuple hT).1 T hT'⟩

/-- The bit vectors that the program gives a type of bit vectors are values of that type for the
bridge. -/
theorem hasV_bv_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {sg : Bool} {wd : Int}
    (hw : FragTy D (.BVType sg wd)) {u : Value} (h : O.has_type P env u (.BVType sg wd) = true) :
    HasV D u (.BVType sg wd) := by
  rw [hO.has_type _ _ _ _ (by wf_leaf)] at h
  simp only [FragTy] at hw
  cases u <;> simp [Oracle.rhsWith, prim_has_type] at h
  next s2 w2 x =>
    obtain ⟨⟨rfl, rfl⟩, h0, hx⟩ := h
    exact hasV_bv_of hw h0 (by rw [← pow2_eq (Int.le_of_lt hw)]; exact hx)

/-- The bit vectors that are values of a type of bit vectors for the bridge have that type in the
program. -/
theorem has_type_bv_of_hasV {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {sg : Bool} {wd : Int}
    {u : Value} (h : HasV D u (.BVType sg wd)) : O.has_type P env u (.BVType sg wd) = true := by
  rw [hO.has_type _ _ _ _ (by wf_leaf)]
  cases u <;> simp [HasV] at h
  next s2 w2 x =>
    obtain ⟨rfl, rfl, hw, h0, hx⟩ := h
    simp [Oracle.rhsWith, prim_has_type, h0, pow2_eq (Int.le_of_lt hw), hx]

theorem valid_chars_iff : ∀ cs : List Int, valid_chars cs = true ↔ ∀ c ∈ cs, 0 ≤ c ∧ c < 196608
  | [] => by simp [valid_chars]
  | c :: cs => by
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq, valid_chars_iff cs, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩; exact ⟨⟨h0, by omega⟩, h⟩
    · rintro ⟨⟨h0, h1⟩, h⟩; exact ⟨⟨h0, by omega⟩, h⟩

/-- The program gives the strings of valid characters, and only them, the type of strings. -/
theorem str_has_type_iff {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {u : Value} :
    O.has_type P env u .StringType = true ↔ HasV D u .StringType := by
  rw [hO.has_type _ _ _ _ (by wf_leaf)]
  cases u <;> simp [Oracle.rhsWith, prim_has_type, HasV, valid_chars_iff]

/-- A value of Logos of the sort of a type of `simpleTy`, in datatypes whose fields are of such
types, is that of a value of Inox of the type. -/
theorem value_of_sort_k {ns : List Id} {D : List Data} (hD : DataOk D) (hsd : simpleDataN ns D = true) :
    ∀ (k : Nat) (w : SmtValue) (T : Ty), sizeOf w < k → simpleTyN ns T = true → FragTy D T →
      __smtx_typeof_value w = trT D T → ∃ u, trV D u = w ∧ HasV D u T
  | 0, _, _, h, _, _, _ => by omega
  | k + 1, w, T, hk, hs, hT, h => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · obtain ⟨i, rfl⟩ := int_of_typeof h
      exact ⟨.IntV i, rfl, trivial⟩
    · obtain ⟨b, rfl⟩ := bool_of_typeof h
      exact ⟨.BoolV b, rfl, trivial⟩
    · exact str_of_typeof h
    · rename_i sg wd
      have hw : 0 < wd := hT
      obtain ⟨x, rfl, h0, hx⟩ := bv_of_typeof hw h
      exact ⟨.BVV sg wd x, rfl, hasV_bv_of hw h0 hx⟩
    · rename_i Ts
      obtain ⟨hTs, d, hfd, hd, hts, htT⟩ := fragTy_tuple hT
      have hfs := tup_fieldsN hs hT
      obtain ⟨htup, hcf0⟩ := tupSorts_spec hts
      rw [htT] at h
      obtain ⟨s', dd, i, as, Vs, rfl, hc, has⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) w [] h
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd) dd) i with
      | none =>
        rw [hcf] at hc
        exact absurd hc.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
        -- the datatype of tuples has one constructor
        have hi : i = 0 := by
          have hl := hD.tuples d hd htup
          rw [ctorFields_data hD hd] at hcf
          cases i with
          | zero => rfl
          | succ j =>
            rw [List.getElem?_eq_none (by omega)] at hcf
            cases hcf
        subst hi
        rw [hcf0] at hcf
        cases hcf
        rw [trTs_eq] at has
        have hall : List.Forall₂ (fun a T => ∃ u, trV D u = a ∧ HasV D u T) as Ts := by
          rw [List.forall₂_map_right_iff] at has
          refine forall₂_imp_mem2 has fun a ha T hT' hR => ?_
          have := sizeOf_lt_applyVs as (.DtCons (nm d.name) d.decl 0) ha
          exact value_of_sort_k hD hsd k a T (by omega) (hfs T hT').1 (hfs T hT').2 hR
        obtain ⟨us, rfl, hus⟩ := values_of_forall₂ hall
        have hty : List.Forall₂ (fun v T => __smtx_typeof_value (trV D v) = trT D T) us Ts := by
          rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff] at has
          exact has
        refine ⟨.TupleV us, trV_tuple_of hfd hty, ?_⟩
        simp only [HasV]
        exact ⟨hT, hasVs_iff.mpr hus⟩
    · rename_i s
      simp only [FragTy, Option.isSome_iff_exists] at hT
      obtain ⟨d, hfd⟩ := hT
      obtain ⟨hd, rfl⟩ := findData_spec hfd
      rw [trT_data hD hd] at h
      obtain ⟨s', dd, i, as, Vs, rfl, hc, has⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) w [] h
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd) dd) i with
      | none =>
        rw [hcf] at hc
        exact absurd hc.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc
        rw [ctorFields_data hD hd] at hcf
        cases hci : d.ctors[i]? with
        | none => rw [hci] at hcf; cases hcf
        | some cf =>
          obtain ⟨c, fs⟩ := cf
          rw [hci] at hcf
          simp only [Option.map_some, Option.some.injEq] at hcf
          subst hcf
          have hcD := findCtor_of hD hd hci
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hci
          have hall : List.Forall₂ (fun a T => ∃ u, trV D u = a ∧ HasV D u T) as
              (fs.map Prod.snd) := by
            rw [List.forall₂_map_right_iff] at has ⊢
            refine forall₂_imp_mem2 has fun a ha f hf hR => ?_
            have := sizeOf_lt_applyVs as (.DtCons (nm d.name) d.decl i) ha
            exact value_of_sort_k hD hsd k a f.2 (by omega) (simpleTyN_field hsd hd hs hmem hf)
              (hD.fields d hd _ hmem f hf) hR
          obtain ⟨us, rfl, hus⟩ := values_of_forall₂ hall
          refine ⟨.ADTV c [] us, ?_, hasV_adt hcD hus⟩
          simp only [trV, hcD, trVs_eq]

theorem pht_wf {Q : Ty → Prop} {O : Oracle} {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T → O.WF (.has_type P env u T)) :
    ∀ (vs : List Value) (fs : List (Id × Ty)) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ f ∈ fs, Q f.2 ∧ FragTy D f.2) →
      O.WF (.params_have_types P env vs (fs.map fun f => .Param f.1 f.2))
  | [], [], _, _, _ => by wf_leaf
  | [], _ :: _, _, _, _ => by wf_leaf
  | _ :: _, [], _, _, _ => by wf_leaf
  | v :: vs, f :: fs, env, hv, hf => by
    obtain ⟨β, h1⟩ := ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2
    exact wf_params_cons h1 fun _ =>
      pht_wf ih vs fs _ (fun w hw => hv w (.tail _ hw)) (fun g hg => hf g (.tail _ hg))

/-- The typing of values of a type of `simpleTy`, in datatypes whose fields are of such types and
not refined, is well-founded. -/
theorem has_type_wf_k {ns : List Id} {O : Oracle} {D : List Data} (hD : DataOk D)
    (hsd : simpleDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · rename_i Ts
      cases u
      case TupleV vs =>
        exact wf_tuple_of (ht_wf (has_type_wf_k hD hsd hPD hpl k) vs Ts env (tup_sizes hk)
          (tup_fieldsN hs hT))
      all_goals wf_leaf
    · rename_i s
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        apply wf_adt
        intro c1 s2 fields s3 tparams inv eqf hl hsort hss _
        obtain ⟨d, i, fs, hc⟩ := hPD.2 c _ hl
        have hlc := hpl c d i fs hc
        obtain ⟨hd, hi⟩ := findCtor_spec hc
        have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
        rw [hlc] at hl
        cases hl
        have hf : ∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
          ⟨simpleTyN_field hsd hd (hss ▸ hs) hmem hf, hD.fields d hd _ hmem f hf⟩
        obtain ⟨w, hw⟩ := pht_wf (has_type_wf_k hD hsd hPD hpl k) vs fs
          (.Env (bind_types tparams _ (env_types _)) []) hv hf
        refine ⟨w, hw, fun _ f hf' => ?_⟩
        obtain ⟨_, hls⟩ := hPD.1 c d i fs hc
        by_cases hsn : s = d.name
        · subst hsn; rw [hls] at hsort; cases hsort; cases hf'
        · exact absurd ‹s = d.name› hsn
      all_goals wf_leaf
    all_goals wf_leaf

theorem pht_iff {Q : Ty → Prop} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ihw : ∀ u T env, sizeOf u < k → Q T → FragTy D T → O.WF (.has_type P env u T))
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T →
      (O.has_type P env u T = true ↔ HasV D u T)) :
    ∀ (vs : List Value) (fs : List (Id × Ty)) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ f ∈ fs, Q f.2 ∧ FragTy D f.2) →
      (O.params_have_types P env vs (fs.map fun f => .Param f.1 f.2) = true ↔
        HasVs D vs (fs.map Prod.snd))
  | [], [], _, _, _ => by simp (disch := wf_leaf) [hO.params_have_types, HasVs]
  | [], _ :: _, _, _, _ => by simp (disch := wf_leaf) [hO.params_have_types, HasVs]
  | _ :: _, [], _, _, _ => by simp (disch := wf_leaf) [hO.params_have_types, HasVs]
  | v :: vs, f :: fs, env, hv, hf => by
    rw [hO.params_have_types _ _ _ _ (pht_wf ihw (v :: vs) (f :: fs) env hv hf)]
    simp only [List.map_cons, HasVs, Bool.and_eq_true]
    rw [ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2,
      pht_iff hO ihw ih vs fs _ (fun w hw => hv w (.tail _ hw)) (fun g hg => hf g (.tail _ hg))]

/-- The values of Inox of a type of `simpleTy`, in datatypes whose fields are of such types, are
those that the bridge gives the type. -/
theorem has_type_iff_k {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : simpleDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTyN ns T = true →
      FragTy D T → (O.has_type P env u T = true ↔ HasV D u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp [HasV]
    · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp [HasV]
    · exact str_has_type_iff hO
    · exact ⟨hasV_bv_of_has_type hO hT, has_type_bv_of_hasV hO⟩
    · rename_i Ts
      cases u
      case TupleV vs =>
        rw [hO.has_type _ _ _ _ (wf_tuple_of (ht_wf (has_type_wf_k hD hsd hPD hpl k) vs Ts env
          (tup_sizes hk) (tup_fieldsN hs hT)))]
        simp only [Oracle.rhsWith, HasV, hT, true_and]
        exact ht_iff hO (has_type_wf_k hD hsd hPD hpl k) (has_type_iff_k hO hD hsd hPD hpl k) vs Ts
          env (tup_sizes hk) (tup_fieldsN hs hT)
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)]; simp [HasV]
    · rename_i s
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        rw [hO.has_type _ _ _ _ (has_type_wf_k hD hsd hPD hpl (k + 1) _ _ env hk (by simp only [simpleTyN, List.isEmpty_nil, Bool.true_and]; exact hs) hT)]
        simp only [HasV]
        cases hl : lookup_ctor cs c with
        | Ok kc =>
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c kc hl
          obtain ⟨_, hls⟩ := hPD.1 c d i fs hc
          have hlc := hpl c d i fs hc
          obtain ⟨hd, hi⟩ := findCtor_spec hc
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
          have hf : ns.contains d.name = true → ∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2 :=
            fun hn f hf => ⟨simpleTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
          rw [hlc] at hl
          cases hl
          by_cases hsn : s = d.name
          · subst hsn
            simp only [hls, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, hO.resolve_all]
            rw [pht_iff hO (has_type_wf_k hD hsd hPD hpl k) (has_type_iff_k hO hD hsd hPD hpl k) vs fs _ hv (hf hs)]
            constructor
            · intro ⟨h1, h2⟩
              exact ⟨h1, d, i, fs, hc, rfl, h2⟩
            · intro ⟨h1, d', i', fs', hc', _, h2⟩
              rw [hc] at hc'
              cases hc'
              exact ⟨h1, h2⟩
          · constructor
            · intro h
              simp only at h
              split at h
              · simp only [hsn, decide_false, Bool.false_and] at h
                cases h
              · cases h
            · intro ⟨_, d', i', fs', hc', hn, _⟩
              rw [hc] at hc'
              cases hc'
              exact absurd hn.symm hsn
        | _ =>
          constructor
          · intro h; simp at h
          · intro ⟨_, d', i', fs', hc', _, _⟩
            obtain ⟨⟨_, hlc, _⟩, _⟩ := hPD.1 c d' i' fs' hc'
            rw [hlc] at hl
            cases hl
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)]; simp [HasV]

/-! ## The values of types with refined fields -/

theorem pht_hasV {Q : Ty → Prop} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T →
      O.WF (.has_type P env u T) → O.has_type P env u T = true → HasV D u T) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, Q f.2 ∧ FragTy D f.2) →
      List.Forall₂ FieldParam ps fs → O.WF (.params_have_types P env vs ps) →
        O.params_have_types P env vs ps = true → HasVs D vs (fs.map Prod.snd)
  | [], [], [], _, _, _, _, _, _ => by simp [HasVs]
  | [], _ :: _, _, _, _, _, _, hw, h => by
    rw [hO.params_have_types _ _ _ _ hw] at h; simp at h
  | _ :: _, [], _, _, _, _, _, hw, h => by
    rw [hO.params_have_types _ _ _ _ hw] at h; simp at h
  | v :: vs, .Param y T :: ps, f :: fs, env, hv, hf, .cons hp hps, hw, h => by
    have w1 := hO.wf_params_head hw h
    have w2 := hO.wf_params_tail hw h
    rw [hO.params_have_types _ _ _ _ hw] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, HasVs]
    refine ⟨?_, pht_hasV hO ih vs ps fs _ (fun w hw => hv w (.tail _ hw))
      (fun g hg => hf g (.tail _ hg)) hps w2 h.2⟩
    have hT : O.WF (.has_type P env v f.2) ∧ O.has_type P env v f.2 = true := by
      rcases hp.2 with rfl | ⟨z, q, rfl⟩
      · exact ⟨w1, h.1⟩
      · have := h.1
        refine ⟨hO.wf_refinement_base w1 this, ?_⟩
        rw [hO.has_type _ _ _ _ w1] at this
        simp only [Bool.and_eq_true] at this
        exact this.1
    exact ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2 hT.1 hT.2

/-- A value of Inox of a type of `simpleTy`, in datatypes whose fields are of such types and may
be refined in the program, is a value of the type for the bridge, where its typing is
well-founded. -/
theorem hasV_of_has_type_k {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : simpleDataN ns D = true) {P : Program} (hPD : ProgData D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T) → O.has_type P env u T = true → HasV D u T
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · intro _ h; rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
    · intro _ h; rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
    · intro _ h; exact (str_has_type_iff hO).mp h
    · intro _ h; exact hasV_bv_of_has_type hO hT h
    · rename_i Ts
      intro hw h
      cases u
      case TupleV vs =>
        have hw' : O.WF (.have_types P env vs Ts) :=
          hO.wf_sub' hw _ (by
            have h' := h
            rw [hO.has_type _ _ _ _ hw] at h'
            simp only [Oracle.rhsWith] at h'
            simp [Oracle.rhsWith, Oracle.answer, flipAt, h', h])
        rw [hO.has_type _ _ _ _ hw] at h
        simp only [Oracle.rhsWith] at h
        simp only [HasV]
        exact ⟨hT, hasVs_iff.mpr (hasVs_iff.mp (ht_hasV hO (hasV_of_has_type_k hO hD hsd hPD k) vs Ts
          env (tup_sizes hk) (tup_fieldsN hs hT) hw' h))⟩
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h
    · rename_i s
      intro hw h
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        have h0 := h
        rw [hO.has_type _ _ _ _ hw] at h
        simp only [HasV]
        cases hl : lookup_ctor cs c with
        | Ok kc =>
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c kc hl
          obtain ⟨⟨ps, hlc, hps⟩, hls⟩ := hPD.1 c d i fs hc
          obtain ⟨hd, hi⟩ := findCtor_spec hc
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
          have hf : ns.contains d.name = true → ∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2 :=
            fun hn f hf => ⟨simpleTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
          rw [hlc] at hl
          cases hl
          simp only [hlc] at h
          by_cases hsn : s = d.name
          · subst hsn
            have wps := hO.wf_adt_params hw h0 hlc hls
            simp only [hls, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, hO.resolve_all] at h
            exact ⟨h.1, d, i, fs, hc, rfl, hasVs_iff.mpr (List.forall₂_map_right_iff.mp
              (hasVs_iff.mp (pht_hasV hO (hasV_of_has_type_k hO hD hsd hPD k) vs ps fs _ hv (hf hs)
                hps wps h.2)) |> List.forall₂_map_right_iff.mpr)⟩
          · split at h
            · simp only [hsn, decide_false, Bool.false_and] at h
              cases h
            · cases h
        | _ => simp [hl] at h
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h

/-! ## The agreement -/

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

theorem pht_one (hO : O.Sound) (P : Program) (env : Env) (x : Id) (T : Ty) (vs : List Value)
    (hw : ∀ u, O.WF (.has_type P env u T)) :
    O.params_have_types P env vs [.Param x T] = true ↔
      ∃ u, vs = [u] ∧ O.has_type P env u T = true := by
  have wf : O.WF (.params_have_types P env vs [.Param x T]) := by
    cases vs with
    | nil => wf_leaf
    | cons u rest =>
      obtain ⟨β, h1⟩ := hw u
      exact wf_params_cons h1 fun _ => by cases rest <;> wf_leaf
  rw [hO.params_have_types _ _ _ _ wf]
  cases vs with
  | nil => simp
  | cons u rest =>
    cases rest with
    | nil => simp (disch := wf_leaf) [hO.params_have_types]
    | cons _ _ => simp (disch := wf_leaf) [hO.params_have_types]

/-- The program gives the type of the reals to the fractions in lowest terms with a positive
denominator: the reals of the bridge. -/
theorem real_has_type_iff (hO : O.Sound) {P : Program} {env : Env} {u : Value} :
    O.has_type P env u .RealType = true ↔ HasV D u .RealType := by
  rw [hO.has_type _ _ _ _ (by wf_leaf)]
  cases u
  case RealV n d =>
    simp only [Oracle.rhsWith, prim_has_type, Bool.and_eq_true, decide_eq_true_eq]
    have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    constructor
    · rintro ⟨h0, hg⟩
      have hd : d = (d.toNat : Int) := by omega
      rw [ha, hd, gcd_nat] at hg
      have hc : Nat.Coprime n.natAbs d.toNat := by unfold Nat.Coprime; exact_mod_cast hg
      refine ⟨⟨n, d.toNat, by omega, hc⟩, rfl, ?_⟩
      simp only
      omega
    · rintro ⟨q, rfl, rfl⟩
      refine ⟨by exact_mod_cast q.den_pos, ?_⟩
      rw [ha, gcd_nat]
      exact_mod_cast q.reduced
  all_goals simp [Oracle.rhsWith, prim_has_type, HasV]

/-- The values that the program gives a type of `QBaseTy` are values of the type for the
bridge. -/
theorem hasV_of_has_type_base (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P) {env : Env} {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨-, ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · exact hasV_bv_of_has_type hO hT h
  · exact (str_has_type_iff hO).mp h
  · exact (has_type_iff_k hO hD hsd.2 hPD hpl _ u T env (Nat.lt_succ_self _) hsd.1 hT).mp h

/-- The values of a type of `QBaseTy` for the bridge have the type in the program. -/
theorem has_type_of_hasV_base (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P) {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) {u : Value}
    (h : HasV D u T) (env : Env) : O.has_type P env u T = true := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨-, ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp_all [HasV]
  · exact has_type_bv_of_hasV hO h
  · exact (str_has_type_iff hO).mpr h
  · exact (has_type_iff_k hO hD hsd.2 hPD hpl _ u T env (Nat.lt_succ_self _) hsd.1 hT).mpr h

/-- The typing of values of a type of `QBaseTy` is well-founded. -/
theorem has_type_wf_base (hD : DataOk D) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P)
    {env : Env} {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) (u : Value) :
    O.WF (.has_type P env u T) := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨-, ns, hsd⟩
  · wf_leaf
  · wf_leaf
  · wf_leaf
  · wf_leaf
  · exact has_type_wf_k hD hsd.2 hPD hpl _ u T env (Nat.lt_succ_self _) hsd.1 hT

/-- The value of Inox of a type of `QBaseTy` that the program gives it, in datatypes whose fields
are of such types and may be refined, is a value of the type for the bridge. -/
theorem hasV_of_has_type_w_base (hO : O.Sound) (hD : DataOk D) {P : Program}
    (hPD : ProgData D P) {env : Env} {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) {u : Value}
    (hw : O.WF (.has_type P env u T)) (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨-, ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · exact hasV_bv_of_has_type hO hT h
  · exact (str_has_type_iff hO).mp h
  · exact hasV_of_has_type_k hO hD hsd.2 hPD _ u T env (Nat.lt_succ_self _) hsd.1 hT hw h

/-- A value of Logos of the sort of a type of `QBaseTy` is that of a value of Inox of the type. -/
theorem value_of_typeof_base (hD : DataOk D) {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T)
    {w : SmtValue} (h : __smtx_typeof_value w = trT D T) : ∃ u, trV D u = w ∧ HasV D u T := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨-, ns, hsd⟩
  · obtain ⟨i, rfl⟩ := int_of_typeof h
    exact ⟨.IntV i, rfl, trivial⟩
  · obtain ⟨b, rfl⟩ := bool_of_typeof h
    exact ⟨.BoolV b, rfl, trivial⟩
  · have hw : 0 < wd := hT
    obtain ⟨x, rfl, h0, hx⟩ := bv_of_typeof hw h
    exact ⟨.BVV sg wd x, rfl, hasV_bv_of hw h0 hx⟩
  · exact str_of_typeof h
  · exact value_of_sort_k hD hsd.2 _ w T (Nat.lt_succ_self _) hsd.1 hT h

end Agree

/-! ## The values of types, where the typing questions are determined by class

An oracle of `Oracle.TypingWF` determines each question it answers `true`, so the readings above
need no well-foundedness there. -/

section Class
variable {O : Oracle} {PW : Program}

theorem ht_hasVC {Q : Ty → Prop} (hO : O.Sound) (hTW : O.TypingWF PW) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T →
      O.has_type P env u T = true → HasV D u T) :
    ∀ (vs : List Value) (Ts : List Ty) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ T ∈ Ts, Q T ∧ FragTy D T) →
      O.have_types P env vs Ts = true → HasVs D vs Ts
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, _, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (q := .have_types _ _ _ _) h)] at h; simp at h
  | _ :: _, [], _, _, _, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (q := .have_types _ _ _ _) h)] at h; simp at h
  | v :: vs, T :: Ts, env, hv, hT, h => by
    rw [(hTW.so hO).have_types _ _ _ _ (hTW.wf (q := .have_types _ _ _ _) h),
      Bool.and_eq_true] at h
    exact ⟨ih v T env (hv v (.head _)) (hT T (.head _)).1 (hT T (.head _)).2 h.1,
      ht_hasVC hO hTW ih vs Ts env (fun w hw => hv w (.tail _ hw))
        (fun U hU => hT U (.tail _ hU)) h.2⟩

theorem pht_hasVC {Q : Ty → Prop} (hO : O.Sound) (hTW : O.TypingWF PW) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T →
      O.has_type P env u T = true → HasV D u T) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, Q f.2 ∧ FragTy D f.2) →
      List.Forall₂ FieldParam ps fs →
        O.params_have_types P env vs ps = true → HasVs D vs (fs.map Prod.snd)
  | [], [], [], _, _, _, _, _ => by simp [HasVs]
  | [], _ :: _, _, _, _, _, _, h => by
    rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (q := .params_have_types _ _ _ _) h)] at h
    simp at h
  | _ :: _, [], _, _, _, _, _, h => by
    rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (q := .params_have_types _ _ _ _) h)] at h
    simp at h
  | v :: vs, .Param y T :: ps, f :: fs, env, hv, hf, .cons hp hps, h => by
    rw [(hTW.so hO).params_have_types _ _ _ _ (hTW.wf (q := .params_have_types _ _ _ _) h)] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, HasVs]
    refine ⟨?_, pht_hasVC hO hTW ih vs ps fs _ (fun w hw => hv w (.tail _ hw))
      (fun g hg => hf g (.tail _ hg)) hps h.2⟩
    have hT : O.has_type P env v f.2 = true := by
      rcases hp.2 with rfl | ⟨z, q, rfl⟩
      · exact h.1
      · have := h.1
        rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) this)] at this
        simp only [Bool.and_eq_true] at this
        exact this.1
    exact ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2 hT

theorem hasV_of_has_type_kC {ns : List Id} {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {D : List Data} (hD : DataOk D)
    (hsd : simpleDataN ns D = true) {P : Program} (hPD : ProgData D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTyN ns T = true →
      FragTy D T → O.has_type P env u T = true → HasV D u T
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · intro h; rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
    · intro h; rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
    · intro h; exact (str_has_type_iff hO).mp h
    · intro h; exact hasV_bv_of_has_type hO hT h
    · rename_i Ts
      intro h
      have hw := hTW.wf (q := .has_type _ _ _ _) h
      cases u
      case TupleV vs =>
        rw [(hTW.so hO).has_type _ _ _ _ hw] at h
        simp only [Oracle.rhsWith] at h
        simp only [HasV]
        exact ⟨hT, hasVs_iff.mpr (hasVs_iff.mp (ht_hasVC hO hTW (hasV_of_has_type_kC hO hTW hD hsd hPD k) vs Ts
          env (tup_sizes hk) (tup_fieldsN hs hT) h))⟩
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h
    · rename_i s
      intro h
      have hw := hTW.wf (q := .has_type _ _ _ _) h
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        have h0 := h
        rw [(hTW.so hO).has_type _ _ _ _ hw] at h
        simp only [HasV]
        cases hl : lookup_ctor cs c with
        | Ok kc =>
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c kc hl
          obtain ⟨⟨ps, hlc, hps⟩, hls⟩ := hPD.1 c d i fs hc
          obtain ⟨hd, hi⟩ := findCtor_spec hc
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
          have hf : ns.contains d.name = true → ∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2 :=
            fun hn f hf => ⟨simpleTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
          rw [hlc] at hl
          cases hl
          simp only [hlc] at h
          by_cases hsn : s = d.name
          · subst hsn
            simp only [hls, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, hO.resolve_all] at h
            exact ⟨h.1, d, i, fs, hc, rfl, hasVs_iff.mpr (List.forall₂_map_right_iff.mp
              (hasVs_iff.mp (pht_hasVC hO hTW (hasV_of_has_type_kC hO hTW hD hsd hPD k) vs ps fs _ hv (hf hs)
                hps h.2)) |> List.forall₂_map_right_iff.mpr)⟩
          · split at h
            · simp only [hsn, decide_false, Bool.false_and] at h
              cases h
            · cases h
        | _ => simp [hl] at h
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h

theorem hasV_of_has_type_w_baseC (hO : O.Sound) (hTW : O.TypingWF PW) {D : List Data}
    (hD : DataOk D) {P : Program} (hPD : ProgData D P) {env : Env} {T : Ty} (hT : FragTy D T)
    (hb : QBaseTy D T) {u : Value} (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨-, ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · exact hasV_bv_of_has_type hO hT h
  · exact (str_has_type_iff hO).mp h
  · exact hasV_of_has_type_kC hO hTW hD hsd.2 hPD _ u T env (Nat.lt_succ_self _) hsd.1 hT h

end Class

end Inox.Bridge
