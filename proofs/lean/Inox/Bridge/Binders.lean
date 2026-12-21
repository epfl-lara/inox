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

section NoBinder
variable {D : List Data}

private theorem noBinder_subst {σ : List (native_String × SmtType × SmtTerm)}
    (hσ : ∀ e ∈ σ, noBinder e.2.2 = true) (t : SmtTerm) (h : noBinder t = true) :
    noBinder (substSmt σ t) = true := by
  cases t
  case UConst c U =>
    simp only [substSmt, substConst]
    cases he : List.find? (fun e => e.1 == c && e.2.1 == U) σ with
    | none => rfl
    | some e => exact hσ e (List.mem_of_find?_eq_some he)
  all_goals
    first
    | (simp [noBinder] at h; done)
    | (simp only [noBinder, Bool.and_eq_true] at h
       first
       | simp only [substSmt, noBinder, noBinder_subst hσ _ h]
       | simp_all [noBinder, substSmt, noBinder_subst hσ])
termination_by structural t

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
  | letIn _ _ hv _ ihv ihb =>
    simp only [tr, tyE_eq hv]
    refine noBinder_subst (fun e he => ?_) _ ihb
    simp only [List.mem_singleton] at he
    subst he; exact ihv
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
  | frac _ => simp only [tr, lit]; split <;> (try split) <;> (try split) <;> simp [noBinder]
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
    · simp only [hc, decide_true, ite_true] at h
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
  cases u <;> simp [prim_has_type] at h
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
    simp [prim_has_type, h0, pow2_eq (Int.le_of_lt hw), hx]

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
  cases u <;> simp [prim_has_type, HasV, valid_chars_iff]

/-! ## Distinct values -/

/-- A list of values that the equality of the semantics compares by `κ` is of distinct values
when their values of `κ` are. -/
theorem distinct_of_eq {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {β : Type} [DecidableEq β]
    {κ : Value → β} :
    ∀ {xs : List Value}, (∀ a ∈ xs, has_closure a = false) →
      (∀ a ∈ xs, ∀ b ∈ xs, O.value_eq P fuel a b = .Ok (decide (κ a = κ b))) →
      distinct_values O P fuel xs = .Ok (decide ((xs.map κ).Nodup))
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hnc, h => by
    have hc : ∀ (ys : List Value), (∀ y ∈ ys, y ∈ xs) →
        O.set_contains P fuel ys x = .Ok (decide (∃ y ∈ ys, κ y = κ x)) := by
      intro ys hys
      induction ys with
      | nil => rw [hO.set_contains]; simp
      | cons y ys ih =>
        rw [hO.set_contains]
        simp only [h y (.tail _ (hys y (.head _))) x (.head _)]
        by_cases hy : κ y = κ x
        · have : ∃ z ∈ y :: ys, κ z = κ x := ⟨y, by simp, hy⟩
          simp [hy]
        · simp only [hy, decide_false, Bool.false_eq_true, dite_false]
          rw [ih (fun z hz => hys z (.tail _ hz))]
          simp [hy]
    simp only [distinct_values, hnc x (.head _), Bool.false_eq_true, dite_false, hc xs (fun _ h => h),
      distinct_of_eq hO (fun a ha => hnc a (.tail _ ha))
        (fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)), List.map_cons,
      List.nodup_cons, List.mem_map]
    by_cases hx : ∃ y ∈ xs, κ y = κ x
    · simp [hx]
    · simp [hx]

open Classical in
/-- A list without duplicates of the members of a list. -/
theorem exists_nodup {α : Type} (l : List α) : ∃ l' : List α, l'.Nodup ∧ ∀ a, a ∈ l' ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2⟩ := ih
    by_cases ha : a ∈ l'
    · refine ⟨l', h1, fun b => ?_⟩
      rw [h2, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact (h2 _).mp ha
        · exact h
    · exact ⟨a :: l', List.nodup_cons.mpr ⟨ha, h1⟩, fun b => by simp [h2]⟩

mutual
/-- The SMT values of the elements of a set are distinct, and so are those of the keys of a map;
and so, to any depth, are those of the elements, keys and values of these and of the fields of
datatypes and tuples. -/
def NodupV (D : List Data) : Value → Prop
  | .SetV _ xs => (xs.map (trV D)).Nodup ∧ NodupVs D xs
  | .MapV _ _ es d => ((map_keys es).map (trV D)).Nodup ∧ NodupV D d ∧ NodupEs D es
  | .ADTV _ _ vs => NodupVs D vs
  | .TupleV vs => NodupVs D vs
  | _ => True
/-- `NodupV` of each value. -/
def NodupVs (D : List Data) : List Value → Prop
  | [] => True
  | x :: xs => NodupV D x ∧ NodupVs D xs
/-- `NodupV` of the key and of the value of each entry. -/
def NodupEs (D : List Data) : List MapEntry → Prop
  | [] => True
  | .MapEntry k v :: es => NodupV D k ∧ NodupV D v ∧ NodupEs D es
end

theorem nodupVs_iff {D : List Data} : ∀ {xs : List Value}, NodupVs D xs ↔ ∀ x ∈ xs, NodupV D x
  | [] => by simp [NodupVs]
  | x :: xs => by simp [NodupVs, nodupVs_iff]

theorem nodupEs_iff {D : List Data} : ∀ {es : List MapEntry},
    NodupEs D es ↔ ∀ e ∈ es, NodupV D (entKey e) ∧ NodupV D (entVal e)
  | [] => by simp [NodupEs]
  | .MapEntry k v :: es => by
    rw [NodupEs, nodupEs_iff (es := es), List.forall_mem_cons]
    simp only [entKey, entVal, and_assoc]

theorem map_keys_eq : ∀ es : List MapEntry, map_keys es = es.map entKey
  | [] => by simp [map_keys]
  | .MapEntry k v :: es => by simp [map_keys, map_keys_eq es, entKey]

theorem lookupE_filter (d x y : SmtValue) (hxy : x ≠ y) : ∀ ws : List (SmtValue × SmtValue),
    lookupE d x (ws.filter fun q => decide (q.1 ≠ y)) = lookupE d x ws
  | [] => rfl
  | q :: ws => by
    by_cases hq : q.1 = y
    · have hyx : ¬ y = x := fun h => hxy h.symm
      simp only [List.filter_cons, hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false, lookupE, hyx]
      have := lookupE_filter d x y hxy ws
      simp only [ne_eq] at this
      exact this
    · simp only [List.filter_cons, hq, ne_eq, not_false_eq_true, decide_true, ite_true, lookupE]
      have := lookupE_filter d x y hxy ws
      simp only [ne_eq] at this
      rw [this]

/-- The entries of a list, without those of keys an earlier entry has: their keys are distinct,
and each key has the same value in them. -/
theorem exists_dedupE : ∀ ps : List (SmtValue × SmtValue), ∃ ws : List (SmtValue × SmtValue),
    (ws.map Prod.fst).Nodup ∧ (∀ p ∈ ws, p ∈ ps) ∧ ∀ d x, lookupE d x ws = lookupE d x ps
  | [] => ⟨[], .nil, fun _ h => h, fun _ _ => rfl⟩
  | p :: ps => by
    obtain ⟨ws, hn, hm, hl⟩ := exists_dedupE ps
    refine ⟨p :: ws.filter fun q => decide (q.1 ≠ p.1), ?_, ?_, ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, (List.filter_sublist.map _).nodup hn⟩
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp h
      simp only [List.mem_filter, ne_eq, decide_eq_true_eq] at hq
      exact hq.2 hqp
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .head _
      · exact .tail _ (hm q (List.mem_filter.mp hq).1)
    · intro d x
      simp only [lookupE]
      by_cases hpx : p.1 = x
      · simp [hpx]
      · simp only [hpx, ite_false]
        rw [lookupE_filter d x p.1 (Ne.symm hpx), hl]

/-- A list of values whose members are those of the values that a predicate gives, with the same
images. -/
theorem exists_allP {α β : Type} {f : α → β} {Q : α → Prop} : ∀ {ws : List β},
    (∀ w ∈ ws, ∃ v, Q v ∧ w = f v) → ∃ xs : List α, (∀ x ∈ xs, Q x) ∧ ws = xs.map f
  | [], _ => ⟨[], (fun _ h => nomatch h), rfl⟩
  | w :: ws, h => by
    obtain ⟨v, hv, rfl⟩ := h w (.head _)
    obtain ⟨xs, hxs, rfl⟩ := exists_allP fun x hx => h x (.tail _ hx)
    exact ⟨v :: xs, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hxs x hx, rfl⟩

/-! ## Well-foundedness -/

section WF
variable {O : Oracle} {P : Program} {env : Env}

theorem wf_all_have_type {t : Ty} (h : ∀ v, O.WF (.has_type P env v t)) :
    ∀ xs, O.WF (.all_have_type P env xs t)
  | [] => by wf_leaf
  | v :: xs => by wf_of [h v, wf_all_have_type h xs]

theorem wf_has_type_set {A : Ty} (h : ∀ xs, O.WF (.all_have_type P env xs A)) (v : Value) :
    O.WF (.has_type P env v (.SetType A)) := by
  cases v
  case SetV B xs => wf_of [h xs]
  all_goals wf_leaf

theorem wf_set_all (hO : O.Sound) {A B : Ty} {xs : List Value}
    (hw : O.WF (.has_type P env (.SetV B xs) (.SetType A)))
    (h : O.has_type P env (.SetV B xs) (.SetType A) = true) :
    O.WF (.all_have_type P env xs A) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [Bool.and_eq_true] at h'
  exact hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2.1, h'.2.2, h])

theorem wf_all_cons (hO : O.Sound) {t : Ty} {v : Value} {xs : List Value}
    (hw : O.WF (.all_have_type P env (v :: xs) t)) (h : O.all_have_type P env (v :: xs) t = true) :
    O.WF (.has_type P env v t) ∧ O.WF (.all_have_type P env xs t) := by
  have h' := h
  rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h'.1, h'.2, h])⟩

/-- The elements of a list that the program gives a type, where that is well-founded, have it,
well-foundedly. -/
theorem all_have_type_mem_w (hO : O.Sound) {t : Ty} :
    ∀ {xs : List Value}, O.WF (.all_have_type P env xs t) → O.all_have_type P env xs t = true →
      ∀ x ∈ xs, O.WF (.has_type P env x t) ∧ O.has_type P env x t = true
  | [], _, _, _, hx => nomatch hx
  | v :: xs, hw, h, x, hx => by
    obtain ⟨hw1, hw2⟩ := wf_all_cons hO hw h
    have h' := h
    rw [hO.all_have_type _ _ _ _ hw, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hw1, h'.1⟩
    · exact all_have_type_mem_w hO hw2 h'.2 x hx

theorem wf_map_has_type {t u : Ty} (ht : ∀ v, O.WF (.has_type P env v t))
    (hu : ∀ v, O.WF (.has_type P env v u)) : ∀ xs, O.WF (.map_has_type P env xs t u)
  | [] => by wf_leaf
  | .MapEntry k v :: xs => by wf_of [ht k, hu v, wf_map_has_type ht hu xs]

theorem wf_has_type_map {A B : Ty} (hd : ∀ v, O.WF (.has_type P env v B))
    (h : ∀ xs, O.WF (.map_has_type P env xs A B)) (v : Value) :
    O.WF (.has_type P env v (.MapType A B)) := by
  cases v
  case MapV A' B' xs d => wf_of [hd d, h xs]
  all_goals wf_leaf

theorem wf_map_parts (hO : O.Sound) {A B A' B' : Ty} {xs : List MapEntry} {d : Value}
    (hw : O.WF (.has_type P env (.MapV A' B' xs d) (.MapType A B)))
    (h : O.has_type P env (.MapV A' B' xs d) (.MapType A B) = true) :
    O.WF (.has_type P env d B) ∧ O.WF (.map_has_type P env xs A B) := by
  have h' := h
  rw [hO.has_type _ _ _ _ hw] at h'
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h4, h5, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h4, h5, h])⟩

theorem wf_map_cons (hO : O.Sound) {t u : Ty} {k v : Value} {xs : List MapEntry}
    (hw : O.WF (.map_has_type P env (.MapEntry k v :: xs) t u))
    (h : O.map_has_type P env (.MapEntry k v :: xs) t u = true) :
    O.WF (.has_type P env k t) ∧ O.WF (.has_type P env v u) ∧
      O.WF (.map_has_type P env xs t u) := by
  have h' := h
  rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨⟨h1, h2⟩, h3⟩ := h'
  exact ⟨hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h]),
    hO.wf_sub' hw _ (by simp [Oracle.rhsWith, Oracle.answer, flipAt, h1, h2, h3, h])⟩

/-- The keys and the values of the entries that the program gives types, where that is
well-founded, have them, well-foundedly. -/
theorem map_has_type_mem_w (hO : O.Sound) {t u : Ty} :
    ∀ {xs : List MapEntry}, O.WF (.map_has_type P env xs t u) → O.map_has_type P env xs t u = true →
      ∀ e ∈ xs, (O.WF (.has_type P env (entKey e) t) ∧ O.has_type P env (entKey e) t = true) ∧
        (O.WF (.has_type P env (entVal e) u) ∧ O.has_type P env (entVal e) u = true)
  | [], _, _, _, he => nomatch he
  | .MapEntry k v :: xs, hw, h, e, he => by
    obtain ⟨hw1, hw2, hw3⟩ := wf_map_cons hO hw h
    have h' := h
    rw [hO.map_has_type _ _ _ _ _ hw, Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨hw1, h'.1.1⟩, ⟨hw2, h'.1.2⟩⟩
    · exact map_has_type_mem_w hO hw3 h'.2 e he

theorem map_has_type_iff (hO : O.Sound) {t u : Ty} (ht : ∀ v, O.WF (.has_type P env v t))
    (hu : ∀ v, O.WF (.has_type P env v u)) : ∀ xs, O.map_has_type P env xs t u = true ↔
      ∀ e ∈ xs, O.has_type P env (entKey e) t = true ∧ O.has_type P env (entVal e) u = true
  | [] => by rw [hO.map_has_type _ _ _ _ _ (wf_map_has_type ht hu [])]; simp
  | .MapEntry k v :: xs => by
    rw [hO.map_has_type _ _ _ _ _ (wf_map_has_type ht hu _), Bool.and_eq_true, Bool.and_eq_true,
      map_has_type_iff hO ht hu xs]
    simp [entKey, entVal]

theorem all_have_type_iff (hO : O.Sound) {t : Ty} (hw : ∀ v, O.WF (.has_type P env v t)) :
    ∀ xs, O.all_have_type P env xs t = true ↔ ∀ x ∈ xs, O.has_type P env x t = true
  | [] => by rw [hO.all_have_type _ _ _ _ (wf_all_have_type hw [])]; simp
  | v :: xs => by
    rw [hO.all_have_type _ _ _ _ (wf_all_have_type hw _), Bool.and_eq_true,
      all_have_type_iff hO hw xs]
    simp

end WF

/-! ## The typing of sets and maps of smaller values -/

section WFMem
variable {O : Oracle} {P : Program} {env : Env}

theorem wf_all_have_type_mem {t : Ty} :
    ∀ xs, (∀ v ∈ xs, O.WF (.has_type P env v t)) → O.WF (.all_have_type P env xs t)
  | [], _ => by wf_leaf
  | v :: xs, h => by
    wf_of [h v (.head _), wf_all_have_type_mem xs fun w hw => h w (.tail _ hw)]

theorem wf_map_has_type_mem {t u : Ty} : ∀ xs,
    (∀ e ∈ xs, O.WF (.has_type P env (entKey e) t) ∧ O.WF (.has_type P env (entVal e) u)) →
      O.WF (.map_has_type P env xs t u)
  | [], _ => by wf_leaf
  | .MapEntry k v :: xs, h => by
    have h1 := h _ (.head _)
    simp only [entKey, entVal] at h1
    wf_of [h1.1, h1.2, wf_map_has_type_mem xs fun e he => h e (.tail _ he)]

theorem all_have_type_iff_mem (hO : O.Sound) {t : Ty} : ∀ xs,
    (∀ v ∈ xs, O.WF (.has_type P env v t)) →
      (O.all_have_type P env xs t = true ↔ ∀ x ∈ xs, O.has_type P env x t = true)
  | [], hw => by rw [hO.all_have_type _ _ _ _ (wf_all_have_type_mem [] hw)]; simp
  | v :: xs, hw => by
    rw [hO.all_have_type _ _ _ _ (wf_all_have_type_mem _ hw), Bool.and_eq_true,
      all_have_type_iff_mem hO xs fun w h => hw w (.tail _ h)]
    simp

theorem map_has_type_iff_mem (hO : O.Sound) {t u : Ty} : ∀ xs,
    (∀ e ∈ xs, O.WF (.has_type P env (entKey e) t) ∧ O.WF (.has_type P env (entVal e) u)) →
      (O.map_has_type P env xs t u = true ↔
        ∀ e ∈ xs, O.has_type P env (entKey e) t = true ∧ O.has_type P env (entVal e) u = true)
  | [], hw => by rw [hO.map_has_type _ _ _ _ _ (wf_map_has_type_mem [] hw)]; simp
  | .MapEntry k v :: xs, hw => by
    rw [hO.map_has_type _ _ _ _ _ (wf_map_has_type_mem _ hw), Bool.and_eq_true, Bool.and_eq_true,
      map_has_type_iff_mem hO xs fun e he => hw e (.tail _ he)]
    simp [entKey, entVal]

/-- The keys of the entries of a map of the bridge are values of the type of its keys. -/
theorem keys_hasV {D : List Data} {A B : Ty} {es : List MapEntry}
    (h : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) : ∀ k ∈ map_keys es, HasV D k A := by
  rw [map_keys_eq]
  intro k hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact (h e he).1

/-- The elements of a list that the program gives a type have it, for an oracle of
`Oracle.TypingWF`. -/
theorem all_have_type_memC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P env xs t = true →
      ∀ x ∈ xs, O.has_type P env x t = true
  | [], _, _, hx => nomatch hx
  | v :: xs, h, x, hx => by
    rw [(hTW.so hO).all_have_type _ _ _ _ (hTW.wf (q := .all_have_type _ _ _ _) h),
      Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_memC hO hTW h.2 x hx

/-- The keys and the values of the entries that the program gives types have them, for an
oracle of `Oracle.TypingWF`. -/
theorem map_has_type_memC (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {t u : Ty} :
    ∀ {xs : List MapEntry}, O.map_has_type P env xs t u = true →
      ∀ e ∈ xs, O.has_type P env (entKey e) t = true ∧ O.has_type P env (entVal e) u = true
  | [], _, _, he => nomatch he
  | .MapEntry k v :: xs, h, e, he => by
    rw [(hTW.so hO).map_has_type _ _ _ _ _ (hTW.wf (q := .map_has_type _ _ _ _ _) h),
      Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact map_has_type_memC hO hTW h.2 e he

end WFMem

/-- The program gives the type of the reals to the fractions in lowest terms with a positive
denominator: the reals of the bridge. -/
theorem real_has_type_iff {O : Oracle} (hO : O.Sound) {P : Program} {env : Env} {u : Value} :
    O.has_type P env u .RealType = true ↔ HasV D u .RealType := by
  rw [hO.has_type _ _ _ _ (by wf_leaf)]
  cases u
  case RealV n d =>
    simp only [prim_has_type, Bool.and_eq_true, decide_eq_true_eq]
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
  all_goals simp [prim_has_type, HasV]

theorem set_sizes {B : Ty} {xs : List Value} {k : Nat} (hk : sizeOf (Value.SetV B xs) < k + 1) :
    ∀ v ∈ xs, sizeOf v < k := fun v hv => by
  have := List.sizeOf_lt_of_mem hv
  simp only [Value.SetV.sizeOf_spec] at hk
  omega

theorem map_sizes {A B : Ty} {es : List MapEntry} {d : Value} {k : Nat}
    (hk : sizeOf (Value.MapV A B es d) < k + 1) :
    sizeOf d < k ∧ ∀ e ∈ es, sizeOf (entKey e) < k ∧ sizeOf (entVal e) < k := by
  simp only [Value.MapV.sizeOf_spec] at hk
  refine ⟨by omega, fun e he => ?_⟩
  have := List.sizeOf_lt_of_mem he
  cases e with
  | MapEntry a b =>
    simp only [entKey, entVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
    omega

theorem forall₂_hasV_nodup {D : List Data} : ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun u T => HasV D u T ∧ NodupV D u) vs Ts ↔ HasVs D vs Ts ∧ NodupVs D vs
  | [], [] => by simp [HasVs, NodupVs]
  | [], _ :: _ => by simp [HasVs]
  | _ :: _, [] => by simp [HasVs]
  | v :: vs, T :: Ts => by
    simp only [List.forall₂_cons, HasVs, NodupVs, forall₂_hasV_nodup (vs := vs)]
    tauto

/-- The types of `fieldTyN` that are types of the elements of sets of the bridge are compared by
the semantics. -/
theorem eqTy_field {ns : List Id} {D : List Data} {A : Ty} (hs : fieldTyN ns A = true)
    (hE : SetEl D A) : EqTy D A := by
  rcases hE with h | h
  · exact h
  · cases A <;> simp_all [IsFn, fieldTyN]

theorem fieldTyN_fields {ns : List Id} {D : List Data} {Ts : List Ty}
    (hs : fieldTyNL ns Ts = true) (hT : FragTy D (.TupleType Ts)) :
    ∀ T ∈ Ts, fieldTyN ns T = true ∧ FragTy D T :=
  fun T hT' => ⟨fieldTyNL_mem hs T hT', (fragTy_tuple hT).1 T hT'⟩

theorem values_of_forall₂N {D : List Data} : ∀ {as : List SmtValue} {Ts : List Ty},
    List.Forall₂ (fun a T => ∃ u, trV D u = a ∧ HasV D u T ∧ NodupV D u) as Ts →
    ∃ us, us.map (trV D) = as ∧ List.Forall₂ (HasV D) us Ts ∧ NodupVs D us
  | [], [], .nil => ⟨[], rfl, .nil, trivial⟩
  | _ :: _, _ :: _, .cons ⟨u, hu, hT, hn⟩ hs => by
    obtain ⟨us, rfl, hus, hns⟩ := values_of_forall₂N hs
    exact ⟨u :: us, by simp [hu], .cons hT hus, hn, hns⟩

/-- A canonical value of Logos of the sort of a type of `fieldTyN ns`, in datatypes whose fields
are of such types, is that of a value of Inox of the type whose elements' SMT values, at any
depth, are distinct. -/
theorem value_of_sort_k {ns : List Id} {D : List Data} (hD : DataOk D)
    (hsd : fieldDataN ns D = true) {uc : SmtUSortDom} :
    ∀ (k : Nat) (w : SmtValue) (T : Ty), sizeOf w < k → fieldTyN ns T = true → FragTy D T →
      smtNoReal (trT D T) = true →
      __smtx_typeof_value w = trT D T → __smtx_value_canonical uc w = true →
      ∃ u, trV D u = w ∧ HasV D u T ∧ NodupV D u
  | 0, _, _, h, _, _, _, _, _ => by omega
  | k + 1, w, T, hk, hs, hT, hR, h, hc => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | (cases hs; done))
    case RealType => simp [trT, smtNoReal] at hR
    case SetType A =>
      simp only [trT] at h
      obtain ⟨m, rfl⟩ := set_value_canonical h
      obtain ⟨hm, hks⟩ := set_inv uc h hc
      have hex : ∀ l : List SmtValue, (∀ j ∈ l, j ∈ keys m) →
          ∀ j ∈ l, ∃ v, (HasV D v A ∧ NodupV D v) ∧ j = trV D v :=
        fun l hl j hj => by
          obtain ⟨hjT, hjc, hjs⟩ := hks j (hl j hj)
          obtain ⟨v, hv, hvT, hvn⟩ := value_of_sort_k hD hsd k j A
            (by simp only [SmtValue.Set.sizeOf_spec] at hk; omega) hs hT.1
            (by simpa [trT, smtNoReal] using hR) hjT hjc
          exact ⟨v, ⟨hvT, hvn⟩, hv.symm⟩
      obtain ⟨ws, hws, hmem⟩ := exists_nodup (keys m)
      obtain ⟨xs, hxs, rfl⟩ := exists_allP (hex ws fun j hj => (hmem j).mp hj)
      obtain ⟨ys, hys, hkeys⟩ := exists_allP (hex (keys m) fun _ h => h)
      refine ⟨.SetV A xs, ?_, hasV_set_of hT.1 hT.2 fun x hx => (hxs x hx).1,
        ⟨hws, nodupVs_iff.mpr fun x hx => (hxs x hx).2⟩⟩
      rw [(trV_set_eq hD hT.1 (fun x hx => (hxs x hx).1) (fun y hy => (hys y hy).1)).mpr
        fun v => by rw [hmem v, hkeys]]
      simp only [trV, trVl_eq, erase_frag hT.1]
      rw [← hkeys]
      exact congrArg SmtValue.Set hm.symm
    case MapType A B =>
      obtain ⟨hsA, hsB⟩ := hs
      obtain ⟨hRA, hRB⟩ : smtNoReal (trT D A) = true ∧ smtNoReal (trT D B) = true := by
        simpa [trT, smtNoReal] using hR
      simp only [trT] at h
      obtain ⟨m, rfl⟩ := map_value_canonical h
      obtain ⟨hm, hdc, hdt, hks⟩ := map_inv uc h hc
      have hsz : sizeOf m < k := by simp only [SmtValue.Map.sizeOf_spec] at hk; omega
      have hdcan : __smtx_value_canonical uc (__smtx_map_get_default m) = true := by
        simp only [__smtx_map_canonical, native_and, Bool.and_eq_true] at hdc
        exact hdc.2
      obtain ⟨dv, hdv, hdT, hdn⟩ := value_of_sort_k hD hsd k _ B
        (Nat.lt_trans (sizeOf_get_default m) hsz) hsB hT.2.1 hRB hdt hdcan
      obtain ⟨ws, hwsN, hwsS, hwsL⟩ := exists_dedupE (entries m)
      have hex : ∀ p ∈ ws, ∃ e : MapEntry, (HasV D (entKey e) A ∧ NodupV D (entKey e) ∧
          HasV D (entVal e) B ∧ NodupV D (entVal e)) ∧
          p = (trV D (entKey e), trV D (entVal e)) := fun p hp => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hks p (hwsS p hp)
        obtain ⟨k', hk', hkA, hkn⟩ := value_of_sort_k hD hsd k _ A (by omega) hsA hT.1 hRA h1 h3
        obtain ⟨v, hv, hvB, hvn⟩ := value_of_sort_k hD hsd k _ B (by omega) hsB hT.2.1 hRB h2 h4
        exact ⟨.MapEntry k' v, ⟨hkA, hkn, hvB, hvn⟩, by simp [entKey, entVal, hk', hv]⟩
      obtain ⟨es, hes, rfl⟩ := exists_allP hex
      have hes' : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B :=
        fun e he => ⟨(hes e he).1, (hes e he).2.2.1⟩
      refine ⟨.MapV A B es dv, ?_,
        hasV_map_of hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2 hdT hes',
        ⟨?_, hdn, nodupEs_iff.mpr fun e he => ⟨(hes e he).2.1, (hes e he).2.2.2⟩⟩⟩
      · have : trV D (.MapV A B es dv) =
            .Map (mapOf (trT D A) (__smtx_map_get_default m) (entries m)) := by
          simp only [trV, erase_frag hT.1, hdv]
          congr 1
          apply mapOf_ext uc _ _ hdc (entries_canonical hD uc hes')
            (fun e he => ⟨(hks e he).2.2.1, (hks e he).2.2.2.1⟩)
          intro x
          rw [trEs_eq, ← hwsL]
        rw [this, ← hm]
      · rw [map_keys_eq]
        simpa [List.map_map, Function.comp_def] using hwsN
    · obtain ⟨i, rfl⟩ := int_of_typeof h
      exact ⟨.IntV i, rfl, trivial, by simp [NodupV]⟩
    · obtain ⟨b, rfl⟩ := bool_of_typeof h
      exact ⟨.BoolV b, rfl, trivial, by simp [NodupV]⟩
    · obtain ⟨u, rfl, hu⟩ := str_of_typeof (D := D) h
      exact ⟨u, rfl, hu, by cases u <;> simp_all [NodupV, HasV]⟩
    · rename_i sg wd
      have hw : 0 < wd := hT
      obtain ⟨x, rfl, h0, hx⟩ := bv_of_typeof hw h
      exact ⟨.BVV sg wd x, rfl, hasV_bv_of hw h0 hx, by simp [NodupV]⟩
    · rename_i Ts
      obtain ⟨hTs, d, hfd, hd, hts, htT⟩ := fragTy_tuple hT
      have hfs := fieldTyN_fields hs hT
      obtain ⟨htup, hcf0⟩ := tupSorts_spec hts
      rw [htT] at h
      obtain ⟨s', dd, i, as, Vs, rfl, hc', has⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) w [] h
      have hcas := (canonical_applyVs_inv uc as _ hc).2
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc'
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd) dd) i with
      | none =>
        rw [hcf] at hc'
        exact absurd hc'.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc'
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc'
        have hFR := fields_noReal (htT ▸ hR) hcf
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
        rw [trTs_eq] at has hFR
        have hall : List.Forall₂ (fun a T => ∃ u, trV D u = a ∧ HasV D u T ∧ NodupV D u) as Ts := by
          rw [List.forall₂_map_right_iff] at has
          refine forall₂_imp_mem2 has fun a ha T hT' hR => ?_
          have := sizeOf_lt_applyVs as (.DtCons (nm d.name) d.decl 0) ha
          exact value_of_sort_k hD hsd k a T (by omega) (hfs T hT').1 (hfs T hT').2
            (hFR _ (List.mem_map_of_mem hT')) hR (hcas a ha)
        obtain ⟨us, rfl, hus, hns⟩ := values_of_forall₂N hall
        have hty : List.Forall₂ (fun v T => __smtx_typeof_value (trV D v) = trT D T) us Ts := by
          rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff] at has
          exact has
        refine ⟨.TupleV us, trV_tuple_of hfd hty, ?_, hns⟩
        simp only [HasV]
        exact ⟨hT, hasVs_iff.mpr hus⟩
    · rename_i s
      simp only [FragTy, Option.isSome_iff_exists] at hT
      obtain ⟨d, hfd⟩ := hT
      obtain ⟨hd, rfl⟩ := findData_spec hfd
      rw [trT_data hD hd] at h hR
      obtain ⟨s', dd, i, as, Vs, rfl, hc', has⟩ :=
        spine_of_typeof (s0 := nm d.name) (dd0 := d.decl) w [] h
      have hcas := (canonical_applyVs_inv uc as _ hc).2
      simp only [List.append_nil, __smtx_typeof_value, cons_value_rec] at hc'
      cases hcf : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup s' dd) dd) i with
      | none =>
        rw [hcf] at hc'
        exact absurd hc'.symm (chainT_ne (by simp) Vs)
      | some Fs =>
        rw [hcf] at hc'
        obtain ⟨rfl, rfl, rfl⟩ := chainT_inj hc'
        have hFR := fields_noReal hR hcf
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
          have hall : List.Forall₂ (fun a T => ∃ u, trV D u = a ∧ HasV D u T ∧ NodupV D u) as
              (fs.map Prod.snd) := by
            rw [List.forall₂_map_right_iff] at has ⊢
            refine forall₂_imp_mem2 has fun a ha f hf hR => ?_
            have := sizeOf_lt_applyVs as (.DtCons (nm d.name) d.decl i) ha
            exact value_of_sort_k hD hsd k a f.2 (by omega) (fieldTyN_field hsd hd hs hmem hf)
              (hD.fields d hd _ hmem f hf)
              (by simpa using hFR _ (List.mem_map_of_mem (f := fun f : Id × Ty => trT D f.2) hf)) hR
              (hcas a ha)
          obtain ⟨us, rfl, hus, hns⟩ := values_of_forall₂N hall
          refine ⟨.ADTV c [] us, ?_, hasV_adt hcD hus, hns⟩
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
    (hsd : fieldDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | (cases hs; done))
    case RealType => wf_leaf
    case SetType A =>
      cases u
      case SetV B xs =>
        wf_of [wf_all_have_type_mem xs fun v hv =>
          has_type_wf_k hD hsd hPD hpl k v A env (set_sizes hk v hv) hs hT.1]
      all_goals wf_leaf
    case MapType A B =>
      obtain ⟨hsA, hsB⟩ := hs
      cases u
      case MapV A' B' es d =>
        obtain ⟨hdz, hesz⟩ := map_sizes hk
        wf_of [has_type_wf_k hD hsd hPD hpl k d B env hdz hsB hT.2.1,
          wf_map_has_type_mem es fun e he =>
            ⟨has_type_wf_k hD hsd hPD hpl k _ A env (hesz e he).1 hsA hT.1,
              has_type_wf_k hD hsd hPD hpl k _ B env (hesz e he).2 hsB hT.2.1⟩]
      all_goals wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · rename_i Ts
      cases u
      case TupleV vs =>
        exact wf_tuple_of (ht_wf (has_type_wf_k hD hsd hPD hpl k) vs Ts env (tup_sizes hk)
          (fieldTyN_fields hs hT))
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
        have hf : ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
          ⟨fieldTyN_field hsd hd (hss ▸ hs) hmem hf, hD.fields d hd _ hmem f hf⟩
        obtain ⟨w, hw⟩ := pht_wf (has_type_wf_k hD hsd hPD hpl k) vs fs
          (.Env (bind_types tparams _ (env_types _)) []) hv hf
        refine ⟨w, hw, fun _ f hf' => ?_⟩
        obtain ⟨_, hls⟩ := hPD.1 c d i fs hc
        by_cases hsn : s = d.name
        · subst hsn; rw [hls] at hsort; cases hsort; cases hf'
        · exact absurd ‹s = d.name› hsn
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

theorem ht_iffR {Q : Ty → Prop} {R : Value → Ty → Prop} {O : Oracle} (hO : O.Sound) {P : Program}
    {D : List Data} {k : Nat}
    (ihw : ∀ u T env, sizeOf u < k → Q T → FragTy D T → O.WF (.has_type P env u T))
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T → (O.has_type P env u T = true ↔ R u T)) :
    ∀ (vs : List Value) (Ts : List Ty) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ T ∈ Ts, Q T ∧ FragTy D T) → (O.have_types P env vs Ts = true ↔ List.Forall₂ R vs Ts)
  | [], [], _, _, _ => by simp (disch := wf_leaf) [hO.have_types]
  | [], _ :: _, _, _, _ => by simp (disch := wf_leaf) [hO.have_types]
  | _ :: _, [], _, _, _ => by simp (disch := wf_leaf) [hO.have_types]
  | v :: vs, T :: Ts, env, hv, hT => by
    rw [hO.have_types _ _ _ _ (ht_wf ihw (v :: vs) (T :: Ts) env hv hT)]
    simp only [List.forall₂_cons, Bool.and_eq_true]
    rw [ih v T env (hv v (.head _)) (hT T (.head _)).1 (hT T (.head _)).2,
      ht_iffR hO ihw ih vs Ts env (fun w hw => hv w (.tail _ hw)) (fun U hU => hT U (.tail _ hU))]

theorem pht_iffR {Q : Ty → Prop} {R : Value → Ty → Prop} {O : Oracle} (hO : O.Sound) {P : Program}
    {D : List Data} {k : Nat}
    (ihw : ∀ u T env, sizeOf u < k → Q T → FragTy D T → O.WF (.has_type P env u T))
    (ih : ∀ u T env, sizeOf u < k → Q T → FragTy D T → (O.has_type P env u T = true ↔ R u T)) :
    ∀ (vs : List Value) (fs : List (Id × Ty)) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ f ∈ fs, Q f.2 ∧ FragTy D f.2) →
      (O.params_have_types P env vs (fs.map fun f => .Param f.1 f.2) = true ↔
        List.Forall₂ R vs (fs.map Prod.snd))
  | [], [], _, _, _ => by simp (disch := wf_leaf) [hO.params_have_types]
  | [], _ :: _, _, _, _ => by simp (disch := wf_leaf) [hO.params_have_types]
  | _ :: _, [], _, _, _ => by simp (disch := wf_leaf) [hO.params_have_types]
  | v :: vs, f :: fs, env, hv, hf => by
    rw [hO.params_have_types _ _ _ _ (pht_wf ihw (v :: vs) (f :: fs) env hv hf)]
    simp only [List.map_cons, List.forall₂_cons, Bool.and_eq_true]
    rw [ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2,
      pht_iffR hO ihw ih vs fs _ (fun w hw => hv w (.tail _ hw)) (fun g hg => hf g (.tail _ hg))]

/-- The values of Inox of a type of `fieldTyN ns`, in datatypes whose fields are of such types,
are those that the bridge gives the type whose elements' SMT values, at any depth, are
distinct. -/
theorem has_type_iff_k {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : fieldDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → (O.has_type P env u T = true ↔ HasV D u T ∧ NodupV D u)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | (cases hs; done))
    case RealType =>
      rw [real_has_type_iff hO]
      exact ⟨fun h => ⟨h, by obtain ⟨q, rfl⟩ := hasV_real h; simp [NodupV]⟩, And.left⟩
    case SetType A =>
      cases u
      case SetV B xs =>
        have hxs := set_sizes hk
        have hwA : ∀ v ∈ xs, O.WF (.has_type P env v A) := fun v hv =>
          has_type_wf_k (O := O) hD hsd hPD hpl k v A env (hxs v hv) hs hT.1
        have ih : ∀ x ∈ xs, (O.has_type P env x A = true ↔ HasV D x A ∧ NodupV D x) :=
          fun x hx => has_type_iff_k hO hD hsd hPD hpl k x A env (hxs x hx) hs hT.1
        rw [hO.has_type _ _ _ _ (by wf_of [wf_all_have_type_mem xs hwA])]
        simp only [Bool.and_eq_true, decide_eq_true_eq, NodupV]
        rw [resolve_frag hO _ A hT.1, erase_frag hT.1, all_have_type_iff_mem hO xs hwA]
        constructor
        · rintro ⟨hB, hxs', fuel, hd⟩
          have hxs'' := fun x hx => (ih x hx).mp (hxs' x hx)
          have hd' := distinct_of_eq (fuel := fuel) (κ := trV D) hO (P := P)
            (fun a ha => no_closure_hasV (eqTy_field hs hT.2) (hxs'' a ha).1)
            fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_field hs hT.2) (hxs'' a ha).1
              (hxs'' b hb').1
          rw [hd'] at hd
          simp only [Result.Ok.injEq, decide_eq_true_eq] at hd
          exact ⟨hasV_set_of' hB hT.1 hT.2 fun x hx => (hxs'' x hx).1, hd,
            nodupVs_iff.mpr fun x hx => (hxs'' x hx).2⟩
        · rintro ⟨hv, hn, hns⟩
          obtain ⟨B', xs', he, hB, -, hxv⟩ := hasV_set hv
          cases he
          rw [nodupVs_iff] at hns
          refine ⟨hB, fun x hx => (ih x hx).mpr ⟨hxv x hx, hns x hx⟩, 0, ?_⟩
          rw [distinct_of_eq (κ := trV D) hO
            (fun a ha => no_closure_hasV (eqTy_field hs hT.2) (hxv a ha))
            fun a ha b hb' => value_eq_hasV hD hO P hPD (eqTy_field hs hT.2) (hxv a ha) (hxv b hb')]
          exact congrArg _ (decide_eq_true (p := ((xs.map (trV D)).Nodup)) hn)
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)]; simp [HasV]
    case MapType A B =>
      obtain ⟨hsA, hsB⟩ := hs
      cases u
      case MapV A' B' es d =>
        obtain ⟨hdz, hesz⟩ := map_sizes hk
        have hwd := has_type_wf_k (O := O) hD hsd hPD hpl k d B env hdz hsB hT.2.1
        have hwes : ∀ e ∈ es, O.WF (.has_type P env (entKey e) A) ∧
            O.WF (.has_type P env (entVal e) B) := fun e he =>
          ⟨has_type_wf_k (O := O) hD hsd hPD hpl k _ A env (hesz e he).1 hsA hT.1,
            has_type_wf_k (O := O) hD hsd hPD hpl k _ B env (hesz e he).2 hsB hT.2.1⟩
        have ihd := has_type_iff_k hO hD hsd hPD hpl k d B env hdz hsB hT.2.1
        have ihk : ∀ e ∈ es, (O.has_type P env (entKey e) A = true ↔
            HasV D (entKey e) A ∧ NodupV D (entKey e)) := fun e he =>
          has_type_iff_k hO hD hsd hPD hpl k _ A env (hesz e he).1 hsA hT.1
        have ihv : ∀ e ∈ es, (O.has_type P env (entVal e) B = true ↔
            HasV D (entVal e) B ∧ NodupV D (entVal e)) := fun e he =>
          has_type_iff_k hO hD hsd hPD hpl k _ B env (hesz e he).2 hsB hT.2.1
        rw [hO.has_type _ _ _ _ (by wf_of [hwd, wf_map_has_type_mem es hwes])]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1, erase_frag hT.2.1,
          map_has_type_iff_mem hO es hwes, ihd]
        simp only [NodupV, nodupEs_iff]
        constructor
        · rintro ⟨⟨hA', hB'⟩, ⟨hd, hdn⟩, hes, fuel, hdist⟩
          have hes2 : ∀ e ∈ es, (HasV D (entKey e) A ∧ NodupV D (entKey e)) ∧
              (HasV D (entVal e) B ∧ NodupV D (entVal e)) := fun e he =>
            ⟨(ihk e he).mp (hes e he).1, (ihv e he).mp (hes e he).2⟩
          have hes' : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B :=
            fun e he => ⟨(hes2 e he).1.1, (hes2 e he).2.1⟩
          have hk := keys_hasV hes'
          rw [distinct_of_eq (fuel := fuel) (κ := trV D) hO (P := P)
            (fun a ha' => no_closure_hasV hT.2.2.2.1 (hk a ha'))
            fun a ha' b hb' => value_eq_hasV hD hO P hPD hT.2.2.2.1 (hk a ha') (hk b hb')] at hdist
          simp only [Result.Ok.injEq, decide_eq_true_eq] at hdist
          exact ⟨hasV_map_of' hA' hB' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2 hd hes', hdist, hdn,
            fun e he => ⟨(hes2 e he).1.2, (hes2 e he).2.2⟩⟩
        · rintro ⟨hv, hn, hdn, hns⟩
          obtain ⟨A'', B'', es', d', he, hA', hB', -, -, -, hd, hes⟩ := hasV_map hv
          cases he
          have hk := keys_hasV hes
          refine ⟨⟨hA', hB'⟩, ⟨hd, hdn⟩, fun e he => ⟨(ihk e he).mpr ⟨(hes e he).1, (hns e he).1⟩,
            (ihv e he).mpr ⟨(hes e he).2, (hns e he).2⟩⟩, 0, ?_⟩
          rw [distinct_of_eq (κ := trV D) hO
            (fun a ha' => no_closure_hasV hT.2.2.2.1 (hk a ha'))
            fun a ha' b hb' => value_eq_hasV hD hO P hPD hT.2.2.2.1 (hk a ha') (hk b hb')]
          exact congrArg _ (decide_eq_true hn)
      all_goals rw [hO.has_type _ _ _ _ (by wf_leaf)]; simp [HasV]
    · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp [HasV, NodupV]
    · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp [HasV, NodupV]
    · rw [str_has_type_iff hO]
      exact ⟨fun h => ⟨h, by cases u <;> simp_all [NodupV, HasV]⟩, And.left⟩
    · exact ⟨fun h => have hv := hasV_bv_of_has_type hO hT h; ⟨hv, by cases u <;> simp_all [NodupV, HasV]⟩,
        fun h => has_type_bv_of_hasV hO h.1⟩
    · rename_i Ts
      cases u
      case TupleV vs =>
        rw [hO.has_type _ _ _ _ (wf_tuple_of (ht_wf (has_type_wf_k (O := O) hD hsd hPD hpl k) vs Ts env
          (tup_sizes hk) (fieldTyN_fields hs hT)))]
        simp only [HasV, NodupV, hT, true_and]
        rw [← forall₂_hasV_nodup]
        exact ht_iffR hO (has_type_wf_k (O := O) hD hsd hPD hpl k) (has_type_iff_k hO hD hsd hPD hpl k) vs Ts
          env (tup_sizes hk) (fieldTyN_fields hs hT)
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
        rw [hO.has_type _ _ _ _ (has_type_wf_k (O := O) hD hsd hPD hpl (k + 1) _ _ env hk
          (by simp only [fieldTyN, List.isEmpty_nil, Bool.true_and]; exact hs) hT)]
        simp only [HasV, NodupV]
        cases hl : lookup_ctor cs c with
        | Ok kc =>
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c kc hl
          obtain ⟨_, hls⟩ := hPD.1 c d i fs hc
          have hlc := hpl c d i fs hc
          obtain ⟨hd, hi⟩ := findCtor_spec hc
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
          have hf : ns.contains d.name = true → ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 :=
            fun hn f hf => ⟨fieldTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
          rw [hlc] at hl
          cases hl
          by_cases hsn : s = d.name
          · subst hsn
            simp only [hls, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, hO.resolve_all]
            rw [pht_iffR hO (has_type_wf_k (O := O) hD hsd hPD hpl k) (has_type_iff_k hO hD hsd hPD hpl k) vs
              fs _ hv (hf hs), forall₂_hasV_nodup]
            constructor
            · intro ⟨h1, h2, h3⟩
              exact ⟨⟨h1, d, i, fs, hc, rfl, h2⟩, h3⟩
            · intro ⟨⟨h1, d', i', fs', hc', _, h2⟩, h3⟩
              rw [hc] at hc'
              cases hc'
              exact ⟨h1, h2, h3⟩
          · constructor
            · intro h
              simp only at h
              split at h
              · simp only [hsn, decide_false, Bool.false_and] at h
                cases h
              · cases h
            · intro ⟨⟨_, d', i', fs', hc', hn, _⟩, _⟩
              rw [hc] at hc'
              cases hc'
              exact absurd hn.symm hsn
        | _ =>
          constructor
          · intro h; simp at h
          · intro ⟨⟨_, d', i', fs', hc', _, _⟩, _⟩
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
    (hsd : fieldDataN ns D = true) {P : Program} (hPD : ProgData D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T) → O.has_type P env u T = true → HasV D u T
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | (cases hs; done))
    case RealType => intro _ h; exact (real_has_type_iff hO).mp h
    case SetType A =>
      intro hw h
      cases u
      case SetV B xs =>
        have hxs := set_sizes hk
        have hwA := wf_set_all hO hw h
        have h' := h
        rw [hO.has_type _ _ _ _ hw] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        rw [resolve_frag hO _ A hT.1, erase_frag hT.1] at h'
        have hall := all_have_type_mem_w hO hwA h'.2.1
        exact hasV_set_of' h'.1 hT.1 hT.2 fun x hx =>
          hasV_of_has_type_k hO hD hsd hPD k x A env (hxs x hx) hs hT.1 (hall x hx).1 (hall x hx).2
      all_goals (rw [hO.has_type _ _ _ _ hw] at h; simp at h)
    case MapType A B =>
      obtain ⟨hsA, hsB⟩ := hs
      intro hw h
      cases u
      case MapV A' B' es d =>
        obtain ⟨hdz, hesz⟩ := map_sizes hk
        obtain ⟨hwd, hwes⟩ := wf_map_parts hO hw h
        have h' := h
        rw [hO.has_type _ _ _ _ hw] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1,
          erase_frag hT.2.1] at h'
        obtain ⟨⟨hA', hB'⟩, hd, hes, -⟩ := h'
        have hall := map_has_type_mem_w hO hwes hes
        exact hasV_map_of' hA' hB' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
          (hasV_of_has_type_k hO hD hsd hPD k d B env hdz hsB hT.2.1 hwd hd) fun e he =>
            ⟨hasV_of_has_type_k hO hD hsd hPD k _ A env (hesz e he).1 hsA hT.1 (hall e he).1.1
              (hall e he).1.2,
              hasV_of_has_type_k hO hD hsd hPD k _ B env (hesz e he).2 hsB hT.2.1 (hall e he).2.1
                (hall e he).2.2⟩
      all_goals (rw [hO.has_type _ _ _ _ hw] at h; simp at h)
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
            simp [Oracle.rhsWith, Oracle.answer, flipAt, h', h])
        rw [hO.has_type _ _ _ _ hw] at h
        simp only [HasV]
        exact ⟨hT, hasVs_iff.mpr (hasVs_iff.mp (ht_hasV hO (hasV_of_has_type_k hO hD hsd hPD k) vs Ts
          env (tup_sizes hk) (fieldTyN_fields hs hT) hw' h))⟩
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
          have hf : ns.contains d.name = true → ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 :=
            fun hn f hf => ⟨fieldTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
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


/-- The program gives a value a type of `QBaseTy`, whatever the environment, where it is a value of
the type for the bridge whose elements' SMT values, at any depth, are distinct. -/
theorem has_type_iff_base (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P) {env : Env} {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) (u : Value) :
    O.has_type P env u T = true ↔ HasV D u T ∧ NodupV D u := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp [HasV, NodupV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases u <;> simp [HasV, NodupV]
  · exact ⟨fun h => have hv := hasV_bv_of_has_type hO hT h; ⟨hv, by cases u <;> simp_all [NodupV, HasV]⟩,
      fun h => has_type_bv_of_hasV hO h.1⟩
  · rw [str_has_type_iff hO]
    exact ⟨fun h => ⟨h, by cases u <;> simp_all [NodupV, HasV]⟩, And.left⟩
  · exact has_type_iff_k hO hD hsd.2 hPD hpl _ u T env (Nat.lt_succ_self _)
      (fieldTyN_of_top hsd.1) hT

/-- The typing of values of a type of `QBaseTy` is well-founded. -/
theorem has_type_wf_base (hD : DataOk D) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P)
    {env : Env} {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) (u : Value) :
    O.WF (.has_type P env u T) := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨ns, hsd⟩
  · wf_leaf
  · wf_leaf
  · wf_leaf
  · wf_leaf
  · exact has_type_wf_k hD hsd.2 hPD hpl _ u T env (Nat.lt_succ_self _) (fieldTyN_of_top hsd.1) hT

/-- The value of Inox of a type of `QBaseTy` that the program gives it, in datatypes whose fields
are of such types and may be refined, is a value of the type for the bridge. -/
theorem hasV_of_has_type_w_base (hO : O.Sound) (hD : DataOk D) {P : Program}
    (hPD : ProgData D P) {env : Env} {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T) {u : Value}
    (hw : O.WF (.has_type P env u T)) (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · exact hasV_bv_of_has_type hO hT h
  · exact (str_has_type_iff hO).mp h
  · exact hasV_of_has_type_k hO hD hsd.2 hPD _ u T env (Nat.lt_succ_self _)
      (fieldTyN_of_top hsd.1) hT hw h

/-- A canonical value of Logos of the sort of a type of `QBaseTy` is that of a value of Inox of
the type whose elements' SMT values, at any depth, are distinct. -/
theorem value_of_typeof_base (hD : DataOk D) {T : Ty} (hT : FragTy D T) (hb : QBaseTy D T)
    (hR : smtNoReal (trT D T) = true) {uc : SmtUSortDom} {w : SmtValue}
    (h : __smtx_typeof_value w = trT D T) (hc : __smtx_value_canonical uc w = true) :
    ∃ u, trV D u = w ∧ HasV D u T ∧ NodupV D u := by
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨ns, hsd⟩
  · obtain ⟨i, rfl⟩ := int_of_typeof h
    exact ⟨.IntV i, rfl, trivial, by simp [NodupV]⟩
  · obtain ⟨b, rfl⟩ := bool_of_typeof h
    exact ⟨.BoolV b, rfl, trivial, by simp [NodupV]⟩
  · have hw : 0 < wd := hT
    obtain ⟨x, rfl, h0, hx⟩ := bv_of_typeof hw h
    exact ⟨.BVV sg wd x, rfl, hasV_bv_of hw h0 hx, by simp [NodupV]⟩
  · obtain ⟨u, rfl, hu⟩ := str_of_typeof (D := D) h
    exact ⟨u, rfl, hu, by cases u <;> simp_all [NodupV, HasV]⟩
  · exact value_of_sort_k hD hsd.2 _ w T (Nat.lt_succ_self _) (fieldTyN_of_top hsd.1) hT hR h hc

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
    (hsd : fieldDataN ns D = true) {P : Program} (hPD : ProgData D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → O.has_type P env u T = true → HasV D u T
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | (cases hs; done))
    case RealType => intro h; exact (real_has_type_iff hO).mp h
    case SetType A =>
      intro h
      cases u
      case SetV B xs =>
        have hxs := set_sizes hk
        have h' := h
        rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h)] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        rw [resolve_frag hO _ A hT.1, erase_frag hT.1] at h'
        have hall := all_have_type_memC hO hTW h'.2.1
        exact hasV_set_of' h'.1 hT.1 hT.2 fun x hx =>
          hasV_of_has_type_kC hO hTW hD hsd hPD k x A env (hxs x hx) hs hT.1 (hall x hx)
      all_goals (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h)
    case MapType A B =>
      obtain ⟨hsA, hsB⟩ := hs
      intro h
      cases u
      case MapV A' B' es d =>
        obtain ⟨hdz, hesz⟩ := map_sizes hk
        have h' := h
        rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) h)] at h'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
        rw [resolve_frag hO _ A hT.1, erase_frag hT.1, resolve_frag hO _ B hT.2.1,
          erase_frag hT.2.1] at h'
        obtain ⟨⟨hA', hB'⟩, hd, hes, -⟩ := h'
        have hall := map_has_type_memC hO hTW hes
        exact hasV_map_of' hA' hB' hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
          (hasV_of_has_type_kC hO hTW hD hsd hPD k d B env hdz hsB hT.2.1 hd) fun e he =>
            ⟨hasV_of_has_type_kC hO hTW hD hsd hPD k _ A env (hesz e he).1 hsA hT.1 (hall e he).1,
              hasV_of_has_type_kC hO hTW hD hsd hPD k _ B env (hesz e he).2 hsB hT.2.1
                (hall e he).2⟩
      all_goals (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; simp at h)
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
        simp only [HasV]
        exact ⟨hT, hasVs_iff.mpr (hasVs_iff.mp (ht_hasVC hO hTW (hasV_of_has_type_kC hO hTW hD hsd hPD k) vs Ts
          env (tup_sizes hk) (fieldTyN_fields hs hT) h))⟩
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
          have hf : ns.contains d.name = true → ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 :=
            fun hn f hf => ⟨fieldTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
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
  rcases hb with rfl | rfl | ⟨sg, wd, rfl⟩ | rfl | ⟨ns, hsd⟩
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases u <;> simp_all [HasV]
  · exact hasV_bv_of_has_type hO hT h
  · exact (str_has_type_iff hO).mp h
  · exact hasV_of_has_type_kC hO hTW hD hsd.2 hPD _ u T env (Nat.lt_succ_self _)
      (fieldTyN_of_top hsd.1) hT h

end Class

end Inox.Bridge
