/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reach

/-!
# Quantifiers in the query

The fragment of `HasTy` has no binders: the bodies of the functions are substituted into, which
`eval_subst` (`Inox/Unfold.lean`) proves only of terms without binders. The query may have
universal quantifiers, which Inox translates to the negation of the existential quantifier of the
negation of the body, whose constants of the parameters are the bound variables (`tr`). They
appear as assumptions, which the translation leaves out. This module adds them to the
expressions of the query (`QTy e e'`): the Booleans `e'` of the fragment with assumptions around
Booleans, under conjunctions, disjunctions, negations and the branches of conditionals, where an
assumption is a Boolean of the fragment or the universal quantifier of one parameter, an integer,
a Boolean or a datatype whose fields are such values, whose body is (`Formula`).

The term of such an expression is that of `e'`, and so is its value where it has one
(`tr_of_q`, `eval_of_q`), so what the theorems on the query use of the agreement and of the calls
that the terms reach is that of `e'`. What is left is that the assumptions that its evaluation
goes through hold (`q_holds_of_assumes`), which needs the agreement of the quantifiers
(`ev_forall`). A quantifier is true in a model where its body is true at every value of the type
of its parameter, in the model where the bound variable has that value (`native_eval_exists`),
which is, by `eval_subst`, the body where the constant of the parameter has that value: a model
where the calls and the variables agree, for the environment where the parameter has the value of
Inox of that value. Inox's quantifier is true where its body is true at every value of the type
of its parameter (`Oracle.Sound.forall_result`), and the values of integers and Booleans are
those of the values of Logos of their sorts, as are those of datatypes whose fields are integers,
Booleans or such datatypes: a value of Logos of such a datatype is a constructor applied to values
of the sorts of its fields (`value_of_sort_k`), and Inox gives its values the type exactly when
the bridge does (`has_type_iff_k`). No assumption that the evaluation of the body of a
quantifier goes through is taken to hold, since it is evaluated at values that are not those of
the query.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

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

variable {D : List Data}

/-- The term of an expression of the fragment has no binder. -/
theorem noBinder_tr {S : List Sig} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) : noBinder (tr D S Γ e) = true := by
  induction h with
  | var hx hT => simp [tr, hx, noBinder]
  | int i => rfl
  | bool b => rfl
  | @and es _ ih =>
    simp only [tr, trs_eq]
    exact noBinder_andT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @or es _ ih =>
    simp only [tr, trs_eq]
    exact noBinder_orT _ fun t ht => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      exact ih e he
  | @invoke s args hs hl _ ih =>
    simp only [tr, hs, trs_eq]
    refine noBinder_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noBinder (tr D S Γ a) = true) (by simpa using hl) ih e he
  | assume _ _ _ ihb => simpa [tr] using ihb
  | @adt c d i fs args hc hl _ ih =>
    simp only [tr, hc, trs_eq]
    refine noBinder_spine _ _ rfl fun t ht => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact all_of_zip (Q := fun a => noBinder (tr D S Γ a) = true) (by simpa using hl) ih e he
  | isCons hc _ ih => simpa [tr, hc, noBinder] using ih
  | sel hx _ ih => simpa [tr, hx, noBinder] using ih
  | frac _ => simp only [tr, lit, noBinder]; split <;> split <;> simp [noBinder]
  | setEmpty _ => simp [tr, trs, noBinder]
  | setOne _ ih => simpa [tr, trs, noBinder] using ih
  | _ => simp only [tr]; (try split) <;> (try split) <;> simp_all [noBinder]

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

/-- The types that a quantifier may range over, and the fields of the datatypes that it may range
over: integers, Booleans and datatypes. -/
def simpleTy : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType _ args => args.isEmpty
  | _ => false

/-- The fields of the datatypes `D` are of the types of `simpleTy`. -/
def simpleData (D : List Data) : Bool :=
  D.all fun d => d.ctors.all fun c => c.2.all fun f => simpleTy f.2

theorem simpleTy_field {D : List Data} (h : simpleData D = true) {d : Data} (hd : d ∈ D)
    {c : Id × List (Id × Ty)} (hc : c ∈ d.ctors) {f : Id × Ty} (hf : f ∈ c.2) :
    simpleTy f.2 = true := by
  simp only [simpleData, List.all_eq_true] at h
  exact h d hd c hc f hf

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

theorem callsOk_push {n : Int} {M : SmtModel} (hc : CallsOk G O P D S n M) (s : native_String)
    (T : SmtType) (w : SmtValue) : CallsOk G O P D S n (native_model_push M s T w) := by
  intro s' hs' tenv vs v hvs hcall
  have := hc s' hs' tenv vs v hvs hcall
  simp only [__smtx_model_eval] at this ⊢
  rw [applyAll_push, lookup_push]
  exact this

/-- What a quantifier asks of its parameter: an integer, a Boolean or a datatype whose fields, as
those of the datatypes they mention, are such values (`simpleTy`), not named after a function,
with a name that Logos doesn't reserve. -/
structure QBinder (D : List Data) (S : List Sig) (x : Id) (T : Ty) : Prop where
  ty : simpleTy T = true ∧ FragTy D T
  data : T = .IntegerType ∨ T = .BooleanType ∨ simpleData D = true
  fresh : ∀ s ∈ S, x ≠ s.name
  unreserved : Unreserved (nm x)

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
  intro s' hs' tenv vs v hvs hcall
  have := hc s' hs' tenv vs v hvs hcall
  simp only [__smtx_model_eval] at this ⊢
  rw [boundModel, applyAll_setConsts, applyAll_push, ← boundModel,
    lookup_bound_other (fun h => hB.fresh s' hs' (nm_inj h.1).symm)]
  exact this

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

/-- A value of Logos of the sort of a type of `simpleTy`, in datatypes whose fields are of such
types, is that of a value of Inox of the type. -/
theorem value_of_sort_k {D : List Data} (hD : DataOk D) (hsd : simpleData D = true) :
    ∀ (k : Nat) (w : SmtValue) (T : Ty), sizeOf w < k → simpleTy T = true → FragTy D T →
      __smtx_typeof_value w = trT D T → ∃ u, trV D u = w ∧ HasV D u T
  | 0, _, _, h, _, _, _ => by omega
  | k + 1, w, T, hk, hs, hT, h => by
    cases T <;> simp only [simpleTy, List.isEmpty_iff] at hs <;> try cases hs
    · obtain ⟨i, rfl⟩ := int_of_typeof h
      exact ⟨.IntV i, rfl, trivial⟩
    · obtain ⟨b, rfl⟩ := bool_of_typeof h
      exact ⟨.BoolV b, rfl, trivial⟩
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
            exact value_of_sort_k hD hsd k a f.2 (by omega) (simpleTy_field hsd hd hmem hf)
              (hD.fields d hd _ hmem f hf) hR
          obtain ⟨us, rfl, hus⟩ := values_of_forall₂ hall
          refine ⟨.ADTV c [] us, ?_, hasV_adt hcD hus⟩
          simp only [trV, hcD, trVs_eq]

theorem pht_iff {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → simpleTy T = true → FragTy D T →
      (O.has_type P env u T = true ↔ HasV D u T)) :
    ∀ (vs : List Value) (fs : List (Id × Ty)) (env : Env), (∀ v ∈ vs, sizeOf v < k) →
      (∀ f ∈ fs, simpleTy f.2 = true ∧ FragTy D f.2) →
      (O.params_have_types P env vs (fs.map fun f => .Param f.1 f.2) = true ↔
        HasVs D vs (fs.map Prod.snd))
  | [], [], _, _, _ => by simp [hO.params_have_types, HasVs]
  | [], _ :: _, _, _, _ => by simp [hO.params_have_types, HasVs]
  | _ :: _, [], _, _, _ => by simp [hO.params_have_types, HasVs]
  | v :: vs, f :: fs, env, hv, hf => by
    rw [hO.params_have_types]
    simp only [List.map_cons, HasVs, Bool.and_eq_true]
    rw [ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2,
      pht_iff hO ih vs fs _ (fun w hw => hv w (.tail _ hw)) (fun g hg => hf g (.tail _ hg))]

/-- The values of Inox of a type of `simpleTy`, in datatypes whose fields are of such types, are
those that the bridge gives the type. -/
theorem has_type_iff_k {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : simpleData D = true) {P : Program} (hPD : ProgData D P) (hpl : ProgPlain D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTy T = true →
      FragTy D T → (O.has_type P env u T = true ↔ HasV D u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTy, List.isEmpty_iff] at hs <;> try cases hs
    · rw [hO.has_type]; cases u <;> simp [HasV]
    · rw [hO.has_type]; cases u <;> simp [HasV]
    · rename_i s
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq =>
        rw [hO.has_type]
        simp only [HasV]
        cases hl : lookup_ctor cs c with
        | Ok kc =>
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c kc hl
          obtain ⟨_, hls⟩ := hPD.1 c d i fs hc
          have hlc := hpl c d i fs hc
          obtain ⟨hd, hi⟩ := findCtor_spec hc
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
          have hf : ∀ f ∈ fs, simpleTy f.2 = true ∧ FragTy D f.2 := fun f hf =>
            ⟨simpleTy_field hsd hd hmem hf, hD.fields d hd _ hmem f hf⟩
          rw [hlc] at hl
          cases hl
          by_cases hsn : s = d.name
          · subst hsn
            simp only [hls, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, hO.resolve_all]
            rw [pht_iff hO (has_type_iff_k hO hD hsd hPD hpl k) vs fs _ hv hf]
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
      all_goals rw [hO.has_type]; simp [HasV]

/-! ## The values of types with refined fields -/

theorem pht_hasV {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → simpleTy T = true → FragTy D T →
      O.has_type P env u T = true → HasV D u T) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, simpleTy f.2 = true ∧ FragTy D f.2) →
      List.Forall₂ FieldParam ps fs → O.params_have_types P env vs ps = true →
        HasVs D vs (fs.map Prod.snd)
  | [], [], [], _, _, _, _, _ => by simp [HasVs]
  | [], _ :: _, _, _, _, _, _, h => by simp [hO.params_have_types] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [hO.params_have_types] at h
  | v :: vs, .Param y T :: ps, f :: fs, env, hv, hf, .cons hp hps, h => by
    rw [hO.params_have_types] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, HasVs]
    refine ⟨?_, pht_hasV hO ih vs ps fs _ (fun w hw => hv w (.tail _ hw))
      (fun g hg => hf g (.tail _ hg)) hps h.2⟩
    have hT : O.has_type P env v f.2 = true := by
      rcases hp.2 with rfl | ⟨z, q, rfl⟩
      · exact h.1
      · have := h.1
        rw [hO.has_type] at this
        simp only [Bool.and_eq_true] at this
        exact this.1
    exact ih v f.2 env (hv v (.head _)) (hf f (.head _)).1 (hf f (.head _)).2 hT

/-- A value of Inox of a type of `simpleTy`, in datatypes whose fields are of such types and may
be refined in the program, is a value of the type for the bridge. -/
theorem hasV_of_has_type_k {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : simpleData D = true) {P : Program} (hPD : ProgData D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTy T = true →
      FragTy D T → O.has_type P env u T = true → HasV D u T
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTy, List.isEmpty_iff] at hs <;> try cases hs
    · intro h; rw [hO.has_type] at h; cases u <;> simp_all [HasV]
    · intro h; rw [hO.has_type] at h; cases u <;> simp_all [HasV]
    · rename_i s
      intro h
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq =>
        rw [hO.has_type] at h
        simp only [HasV]
        cases hl : lookup_ctor cs c with
        | Ok kc =>
          obtain ⟨d, i, fs, hc⟩ := hPD.2 c kc hl
          obtain ⟨⟨ps, hlc, hps⟩, hls⟩ := hPD.1 c d i fs hc
          obtain ⟨hd, hi⟩ := findCtor_spec hc
          have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
          have hf : ∀ f ∈ fs, simpleTy f.2 = true ∧ FragTy D f.2 := fun f hf =>
            ⟨simpleTy_field hsd hd hmem hf, hD.fields d hd _ hmem f hf⟩
          rw [hlc] at hl
          cases hl
          simp only [hlc] at h
          by_cases hsn : s = d.name
          · subst hsn
            simp only [hls, decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, hO.resolve_all] at h
            exact ⟨h.1, d, i, fs, hc, rfl, hasVs_iff.mpr (List.forall₂_map_right_iff.mp
              (hasVs_iff.mp (pht_hasV hO (hasV_of_has_type_k hO hD hsd hPD k) vs ps fs _ hv hf
                hps h.2)) |> List.forall₂_map_right_iff.mpr)⟩
          · split at h
            · simp only [hsn, decide_false, Bool.false_and] at h
              cases h
            · cases h
        | _ => simp [hl] at h
      all_goals rw [hO.has_type] at h; simp at h

/-! ## The agreement -/

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

theorem pht_one (hO : O.Sound) (P : Program) (env : Env) (x : Id) (T : Ty) (vs : List Value) :
    O.params_have_types P env vs [.Param x T] = true ↔
      ∃ u, vs = [u] ∧ O.has_type P env u T = true := by
  rw [hO.params_have_types]
  cases vs with
  | nil => simp
  | cons u rest =>
    cases rest with
    | nil => simp [hO.params_have_types]
    | cons _ _ => simp [hO.params_have_types]

theorem hasV_of_has_type (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hB.data with rfl | rfl | hsd
  · rw [hO.has_type] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type] at h; cases u <;> simp_all [HasV]
  · exact (has_type_iff_k hO hD hsd hPD hpl _ u T env (Nat.lt_succ_self _) hB.ty.1 hB.ty.2).mp h

/-- A value of Logos of the sort of the type of the parameter of a quantifier is that of a value
of Inox of its type. -/
theorem value_of_typeof (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    (env : Env) {x : Id} {T : Ty} (hB : QBinder D S x T) {w : SmtValue}
    (h : __smtx_typeof_value w = trT D T) :
    ∃ u, trV D u = w ∧ HasV D u T ∧ O.has_type P env u T = true := by
  rcases hB.data with rfl | rfl | hsd
  · obtain ⟨i, rfl⟩ := int_of_typeof h
    exact ⟨.IntV i, rfl, trivial, by rw [hO.has_type]⟩
  · obtain ⟨b, rfl⟩ := bool_of_typeof h
    exact ⟨.BoolV b, rfl, trivial, by rw [hO.has_type]⟩
  · obtain ⟨u, hu, hv⟩ := value_of_sort_k hD hsd _ w T (Nat.lt_succ_self _) hB.ty.1 hB.ty.2 h
    exact ⟨u, hu, hv,
      (has_type_iff_k hO hD hsd hPD hpl _ u T env (Nat.lt_succ_self _) hB.ty.1 hB.ty.2).mpr hv⟩

theorem instance_one (env : Env) (x : Id) (T : Ty) (u : Value) (b : Expr) (n : Int) :
    finstance G O P n env [.Param x T] [u] b =
      feval G O P n (.Env (env_types env) (.Binding x u :: env_vars env)) b := by
  cases env
  simp [finstance, param_ids, bind_all, append_env, env_types, env_vars]

theorem tr_forall (Γ : List (Id × Ty)) (x : Id) (T : Ty) (b : Expr) :
    tr D S Γ (.Forall [.Param x T] b) =
      .not (.exists (nm x) (trT D T) (.not (substSmt (boundSubst (ptys D [(x, T)]))
        (tr D S ((x, T) :: Γ) b)))) := by
  simp [tr, paramPairs, exs, ptys]

theorem eval_not_def (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (.not t) = __smtx_model_eval_not (__smtx_model_eval M t) := by
  simp only [__smtx_model_eval]

theorem eval_exists_true {M : SmtModel} {s : native_String} {T : SmtType} {body : SmtTerm}
    (w : SmtValue) (hT : __smtx_typeof_value w = T)
    (hc : __smtx_value_canonical M.usortDom w = true)
    (hv : __smtx_model_eval (native_model_push M s T w) body = .Boolean true) :
    __smtx_model_eval M (.exists s T body) = .Boolean true := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) body = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  rw [dite_eq_left ⟨w, hT, hc, hv⟩]

theorem eval_exists_false {M : SmtModel} {s : native_String} {T : SmtType} {body : SmtTerm}
    (h : ∀ w, __smtx_typeof_value w = T → __smtx_value_canonical M.usortDom w = true →
      __smtx_model_eval (native_model_push M s T w) body ≠ .Boolean true) :
    __smtx_model_eval M (.exists s T body) = .Boolean false := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) body = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  rw [dite_eq_right (fun ⟨w, hT, hc, hv⟩ => h w hT hc hv)]

/-- The agreement of a universal quantifier. -/
theorem ev_forall (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {n : Int}
    {Γ : List (Id × Ty)} {x : Id}
    {T : Ty} {b : Expr} (hB : QBinder D S x T) (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : Ev G O P D S n ((x, T) :: Γ) b .BooleanType) :
    Ev G O P D S n Γ (.Forall [.Param x T] b) .BooleanType := by
  intro env v hE he
  cases env with
  | Env tys vars =>
  rw [feval] at he
  split at he
  · next h1 =>
    simp only [decide_eq_true_eq] at h1
    obtain ⟨vs, hvs⟩ := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    obtain ⟨hp, hi⟩ := hvs
    obtain ⟨u, rfl, hu⟩ := (pht_one hO P _ x T vs).1 hp
    cases he
    have huT : HasV D u T := hasV_of_has_type hO hS.data hPD hpl hB hu
    rw [instance_one] at hi
    obtain ⟨_, hM⟩ := ih _ _ (envTy_bound hE huT) hi
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    have hty := typed_trV hS.data M (nm x) huT
    rw [tr_forall, eval_not_def, eval_exists_true (trV D u) hty.1 hty.2]
    · rfl
    rw [eval_not_def, eval_bound hB M _ hb, hM _ (wf_bound hw x T hty.1 hty.2)
      (callsOk_bound hB hc _) (varsOk_bound hV x T u)]
    rfl
  · split at he
    · cases he
    split at he
    · next h3 =>
      cases he
      refine ⟨trivial, fun M hw hc hV => ?_⟩
      rw [tr_forall, eval_not_def, eval_exists_false]
      · rfl
      intro w hwT hwc hwv
      obtain ⟨u, rfl, huT, hu⟩ := value_of_typeof hO hS.data hPD hpl (.Env tys vars) hB hwT
      simp only [decide_eq_true_eq] at h3
      have hi := h3 [u]
      rw [(pht_one hO P _ x T [u]).2 ⟨u, rfl, hu⟩] at hi
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
      rw [instance_one] at hi
      obtain ⟨_, hM⟩ := ih _ _ (envTy_bound hE huT) hi
      rw [eval_not_def, eval_bound hB M _ hb, hM _ (wf_bound hw x T hwT hwc) (callsOk_bound hB hc _)
        (varsOk_bound hV x T u)] at hwv
      simp [trV, __smtx_model_eval_not, native_not] at hwv
    · cases he

/-- The value of Inox of a type of `simpleTy` that the program gives it, in datatypes whose fields
are of such types and may be refined, is a value of the type for the bridge. -/
theorem hasV_of_has_type_w (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    {env : Env} {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value}
    (h : O.has_type P env u T = true) : HasV D u T := by
  rcases hB.data with rfl | rfl | hsd
  · rw [hO.has_type] at h; cases u <;> simp_all [HasV]
  · rw [hO.has_type] at h; cases u <;> simp_all [HasV]
  · exact hasV_of_has_type_k hO hD hsd hPD _ u T env (Nat.lt_succ_self _) hB.ty.1 hB.ty.2 h

/-- Where a universal quantifier is true, its body is true at each value of its type, in the
program, in the models where the calls and the variables agree: whether or not the fields of the
datatypes are refined, which `ev_forall` doesn't allow. -/
theorem forall_at (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {n : Int}
    {Γ : List (Id × Ty)} {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : Ev G O P D S n ((x, T) :: Γ) b .BooleanType) {env : Env} (hE : EnvTy D Γ env)
    (h : feval G O P n env (.Forall [.Param x T] b) = .Ok (.BoolV true)) {u : Value}
    (hu : O.has_type P env u T = true) {M : SmtModel} (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) :
    __smtx_model_eval (native_model_push M (nm x) (trT D T) (trV D u))
      (substSmt (boundSubst (ptys D [(x, T)])) (tr D S ((x, T) :: Γ) b)) =
        SmtValue.Boolean true := by
  cases env with
  | Env tys vars =>
  have huT : HasV D u T := hasV_of_has_type_w hO hS.data hPD hB hu
  rw [feval] at h
  split at h
  · cases h
  · split at h
    · cases h
    split at h
    · next h3 =>
      simp only [decide_eq_true_eq] at h3
      have hi := h3 [u]
      rw [(pht_one hO P _ x T [u]).2 ⟨u, rfl, hu⟩] at hi
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
      rw [instance_one] at hi
      obtain ⟨_, hM⟩ := ih _ _ (envTy_bound hE huT) hi
      have hty := typed_trV hS.data M (nm x) huT
      rw [eval_bound hB M _ hb, hM _ (wf_bound hw x T hty.1 hty.2) (callsOk_bound hB hc _)
        (varsOk_bound hV x T u)]
      rfl
    · cases h

/-! ## Quantifiers of several parameters -/

/-- The model `M` where the bound variables `ks` have the values `ws`, the first pushed first. -/
def pushAll (M : SmtModel) : List (native_String × SmtType) → List SmtValue → SmtModel
  | (s, T) :: ks, w :: ws => pushAll (native_model_push M s T w) ks ws
  | _, _ => M

/-- The bound variables `ks` with the values `ws`. -/
def triples : List (native_String × SmtType) → List SmtValue →
    List (native_String × SmtType × SmtValue)
  | (s, T) :: ks, w :: ws => (s, T, w) :: triples ks ws
  | _, _ => []

theorem usortDom_pushAll : ∀ (M : SmtModel) (ks : List (native_String × SmtType))
    (ws : List SmtValue), (pushAll M ks ws).usortDom = M.usortDom
  | _, (_, _) :: ks, _ :: ws => usortDom_pushAll _ ks ws
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

theorem lookup_pushAll (a : native_String) (A : SmtType) : ∀ (M : SmtModel)
    (ks : List (native_String × SmtType)) (ws : List SmtValue),
    native_model_lookup (pushAll M ks ws) a A = native_model_lookup M a A
  | M, (s, T) :: ks, w :: ws => by
    rw [pushAll, lookup_pushAll a A _ ks ws, lookup_push]
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

theorem model_eval_apply_pushAll : ∀ (M : SmtModel) (ks : List (native_String × SmtType))
    (ws : List SmtValue), __smtx_model_eval_apply (pushAll M ks ws) = __smtx_model_eval_apply M
  | M, (s, T) :: ks, w :: ws => by
    rw [pushAll, model_eval_apply_pushAll _ ks ws, model_eval_apply_push]
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

theorem applyAll_pushAll (M : SmtModel) (ks : List (native_String × SmtType))
    (ws : List SmtValue) : ∀ fv us, applyAll (pushAll M ks ws) fv us = applyAll M fv us
  | _, [] => rfl
  | fv, u :: us => by
    simp only [applyAll]
    rw [model_eval_apply_pushAll]
    exact applyAll_pushAll M ks ws _ us

theorem var_push_other (M : SmtModel) {s s' : native_String} (T T' : SmtType) (w : SmtValue)
    (h : s' ≠ s) : native_model_var_lookup (native_model_push M s T w) s' T' =
      native_model_var_lookup M s' T' := by
  simp [native_model_var_lookup, native_model_push, h]

theorem var_pushAll_other {s : native_String} (T : SmtType) : ∀ (M : SmtModel)
    (ks : List (native_String × SmtType)) (ws : List SmtValue), s ∉ ks.map Prod.fst →
    native_model_var_lookup (pushAll M ks ws) s T = native_model_var_lookup M s T
  | M, (s', T') :: ks, w :: ws, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [pushAll, var_pushAll_other T _ ks ws h.2, var_push_other _ _ _ _ h.1]
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl

theorem bindingValues_pushAll : ∀ (M : SmtModel) (ks : List (native_String × SmtType))
    (ws : List SmtValue), (ks.map Prod.fst).Nodup → ks.length = ws.length →
    bindingValues (pushAll M ks ws) (boundSubst ks) = triples ks ws
  | _, [], [], _, _ => rfl
  | M, (s, T) :: ks, w :: ws, hn, hl => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := bindingValues_pushAll (native_model_push M s T w) ks ws hn.2 (by simpa using hl)
    simp only [bindingValues, boundSubst, List.map_cons] at ih ⊢
    rw [pushAll, ih]
    simp only [triples, __smtx_model_eval, List.cons.injEq, and_true]
    rw [var_pushAll_other _ _ ks ws hn.1, var_push]
  | _, [], _ :: _, _, hl => by simp at hl
  | _, _ :: _, [], _, hl => by simp at hl

/-- The values `ws` are of the sorts of `ks`, and canonical. -/
def TypedAll (M : SmtModel) : List (native_String × SmtType) → List SmtValue → Prop
  | [], [] => True
  | (_, T) :: ks, w :: ws => (__smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true) ∧ TypedAll M ks ws
  | _, _ => False

theorem typedAll_length : ∀ {M : SmtModel} {ks : List (native_String × SmtType)}
    {ws : List SmtValue}, TypedAll M ks ws → ks.length = ws.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by simp [typedAll_length h.2]
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h

theorem typedAll_push {M : SmtModel} (s : native_String) (T : SmtType) (w : SmtValue) :
    ∀ {ks : List (native_String × SmtType)} {ws : List SmtValue}, TypedAll M ks ws →
      TypedAll (native_model_push M s T w) ks ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, typedAll_push s T w h.2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem typedAll_dom {M M' : SmtModel} (hd : M'.usortDom = M.usortDom) :
    ∀ {ks : List (native_String × SmtType)} {ws : List SmtValue}, TypedAll M' ks ws →
      TypedAll M ks ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.1.1, hd ▸ h.1.2⟩, typedAll_dom hd h.2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem wf_pushAll : ∀ {M : SmtModel} {ks : List (native_String × SmtType)}
    {ws : List SmtValue}, model_wf M → TypedAll M ks ws → model_wf (pushAll M ks ws)
  | _, [], [], hw, _ => hw
  | _, (s, _) :: _, _ :: _, hw, h => by
    rw [pushAll]
    exact wf_pushAll (wf_push hw s h.1.1 h.1.2) (typedAll_push _ _ _ h.2)
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h

theorem mem_triples : ∀ {ks : List (native_String × SmtType)} {ws : List SmtValue}
    {e : native_String × SmtType × SmtValue}, e ∈ triples ks ws →
      ∃ i : Nat, ks[i]? = some (e.1, e.2.1) ∧ ws[i]? = some e.2.2
  | [], _, _, h => by simp [triples] at h
  | _ :: _, [], _, h => by simp [triples] at h
  | (s, T) :: ks, w :: ws, e, h => by
    simp only [triples, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, rfl, rfl⟩
    · obtain ⟨i, h1, h2⟩ := mem_triples h
      exact ⟨i + 1, h1, h2⟩

theorem typed_triples : ∀ {M : SmtModel} {ks : List (native_String × SmtType)}
    {ws : List SmtValue}, TypedAll M ks ws → ∀ e ∈ triples ks ws,
      __smtx_typeof_value e.2.2 = e.2.1 ∧ __smtx_value_canonical M.usortDom e.2.2 = true
  | _, [], _, _, e, he => by simp [triples] at he
  | _, _ :: _, [], _, e, he => by simp [triples] at he
  | _, (s, T) :: ks, w :: ws, h, e, he => by
    simp only [triples, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact typed_triples h.2 e he

/-- An existential quantifier of the variables `ks` is true where its body is at some values of
their sorts. -/
theorem eval_exs_true : ∀ {M : SmtModel} {ks : List (native_String × SmtType)}
    {ws : List SmtValue} {body : SmtTerm}, TypedAll M ks ws →
    __smtx_model_eval (pushAll M ks ws) body = .Boolean true →
    __smtx_model_eval M (exs ks body) = .Boolean true
  | _, [], [], _, _, hv => hv
  | M, (s, T) :: ks, w :: ws, body, h, hv => by
    simp only [exs]
    exact eval_exists_true w h.1.1 h.1.2 (eval_exs_true (typedAll_push s T w h.2) hv)
  | _, [], _ :: _, _, h, _ => by cases h
  | _, _ :: _, [], _, h, _ => by cases h

/-- An existential quantifier of the variables `k :: ks` is false where its body is not true at
any values of their sorts. -/
theorem eval_exs_false : ∀ {M : SmtModel} {k : native_String × SmtType}
    {ks : List (native_String × SmtType)} {body : SmtTerm},
    (∀ ws, TypedAll M (k :: ks) ws → __smtx_model_eval (pushAll M (k :: ks) ws) body ≠
      .Boolean true) →
    __smtx_model_eval M (exs (k :: ks) body) = .Boolean false
  | M, (s, T), [], body, h => by
    simp only [exs]
    exact eval_exists_false fun w hT hc hv =>
      h [w] ⟨⟨hT, hc⟩, trivial⟩ (by simpa [pushAll] using hv)
  | M, (s, T), k' :: ks, body, h => by
    simp only [exs]
    refine eval_exists_false fun w hT hc hv => ?_
    have := eval_exs_false (M := native_model_push M s T w) (k := k') (ks := ks) (body := body)
      (fun ws hws => by
        have := h (w :: ws)
          ⟨⟨hT, hc⟩, typedAll_dom (M := M) (M' := native_model_push M s T w) rfl hws⟩
        simpa [pushAll] using this)
    simp only [exs] at this
    rw [this] at hv
    cases hv


/-- The model `M` where the bound variables and the constants of the parameters `ps` have the
values `ws`. -/
def boundModels (D : List Data) (M : SmtModel) (ps : List (Id × Ty)) (ws : List SmtValue) :
    SmtModel :=
  setConsts (pushAll M (ptys D ps) ws) (triples (ptys D ps) ws)

theorem names_ptys (ps : List (Id × Ty)) :
    (ptys D ps).map Prod.fst = ps.map fun p => nm p.1 := by
  simp [ptys]

theorem nodup_ptys {ps : List (Id × Ty)} (hn : (ps.map Prod.fst).Nodup) :
    ((ptys D ps).map Prod.fst).Nodup := by
  rw [names_ptys]
  have : (ps.map fun p => nm p.1) = (ps.map Prod.fst).map nm := by simp
  rw [this]
  exact hn.map (fun _ _ h => nm_inj h)

theorem length_ptys (ps : List (Id × Ty)) : (ptys D ps).length = ps.length := by simp [ptys]

/-- The term of the body of a quantifier, with the bound variables for the constants of its
parameters, has, where the bound variables have the values `ws`, the value of the term in the
model where the constants have them. -/
theorem eval_bounds {S : List Sig} {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (M : SmtModel) {ws : List SmtValue}
    (hl : ps.length = ws.length) {Γ : List (Id × Ty)} {b : Expr} {U : Ty}
    (hb : HasTy D S (ps ++ Γ) b U) :
    __smtx_model_eval (pushAll M (ptys D ps) ws)
        (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) b)) =
      __smtx_model_eval (boundModels D M ps ws) (tr D S (ps ++ Γ) b) := by
  rw [eval_subst _ _ _ (noBinder_tr hb),
    bindingValues_pushAll _ _ _ (nodup_ptys hn) (by rw [length_ptys]; exact hl)]
  · rfl
  · intro e he
    simp only [boundSubst, List.mem_map] at he
    obtain ⟨k, hk, rfl⟩ := he
    simp only [ptys, List.mem_map] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact ⟨(hB p hp).unreserved, rfl⟩

theorem wf_bounds {M : SmtModel} (hw : model_wf M) {ps : List (Id × Ty)} {ws : List SmtValue}
    (ht : TypedAll M (ptys D ps) ws) : model_wf (boundModels D M ps ws) := by
  refine wf_setConsts (wf_pushAll hw ht) fun e he => ?_
  rw [usortDom_pushAll]
  exact typed_triples ht e he

theorem bindingOf_none {α : Type} {σ : List (native_String × SmtType × α)} {a : native_String}
    (A : SmtType) (h : ∀ e ∈ σ, e.1 ≠ a) : bindingOf σ a A = none := by
  simp only [bindingOf, List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, not_and]
  exact fun e he h1 => absurd h1 (h e he)

theorem names_triples : ∀ {ks : List (native_String × SmtType)} {ws : List SmtValue}
    {e : native_String × SmtType × SmtValue}, e ∈ triples ks ws → e.1 ∈ ks.map Prod.fst
  | [], _, _, h => by simp [triples] at h
  | _ :: _, [], _, h => by simp [triples] at h
  | (s, T) :: ks, w :: ws, e, h => by
    simp only [triples, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (names_triples h)

theorem bindingOf_bounds_none {ps : List (Id × Ty)} {ws : List SmtValue} {a : native_String}
    (A : SmtType) (h : a ∉ ps.map fun p => nm p.1) :
    bindingOf (triples (ptys D ps) ws) a A = none :=
  bindingOf_none A fun e he hea => h (by
    have := names_triples he
    rw [names_ptys, hea] at this
    exact this)

theorem bindingOf_bounds_found {f : Value → SmtValue} : ∀ {ps : List (Id × Ty)}
    {us : List Value} {x : Id} {T : Ty} {u : Value}, (ps.map Prod.fst).Nodup →
    (ps.zip us).find? (·.1.1 == x) = some ((x, T), u) →
    bindingOf (triples (ptys D ps) (us.map f)) (nm x) (trT D T) = some (nm x, trT D T, f u)
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | (y, U) :: ps, v :: us, x, T, u, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.find?_cons] at h
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨_, rfl⟩, rfl⟩ := h
      simp [bindingOf, triples, ptys]
    · have hb : (y == x) = false := by simp [hyx]
      simp only [hb] at h
      have ih := bindingOf_bounds_found (f := f) hn.2 h
      have hne : (nm y == nm x) = false := by
        simpa using fun e => hyx (nm_inj e)
      simp only [bindingOf, List.map_cons, triples, ptys, List.find?_cons, hne,
        Bool.false_and] at ih ⊢
      exact ih

theorem lookup_bind_not : ∀ {ids : List Id} {us : List Value} {bs : List Binding}
    (vars : List Binding) {x : Id}, bind_all ids us = .Ok bs → x ∉ ids →
    lookup_var (append_env bs vars) x = lookup_var vars x
  | [], [], bs, vars, x, h, _ => by simp [bind_all] at h; subst h; simp [append_env]
  | [], _ :: _, _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h, _ => by simp [bind_all] at h
  | y :: ids, v :: us, bs, vars, x, h, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bind_all] at h
    cases hr : bind_all ids us with
    | Ok rest =>
      rw [hr] at h
      cases h
      simp only [append_env, lookup_var, hx.1, dite_false]
      exact lookup_bind_not vars hr hx.2
    | _ => rw [hr] at h; cases h

theorem lookup_bind_found : ∀ {ps : List (Id × Ty)} {us : List Value} {bs : List Binding}
    (vars : List Binding) {x : Id} {T : Ty} {u : Value},
    bind_all (ps.map Prod.fst) us = .Ok bs → (ps.zip us).find? (·.1.1 == x) = some ((x, T), u) →
    lookup_var (append_env bs vars) x = .Ok u
  | [], _, _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h => by simp at h
  | (y, U) :: ps, v :: us, bs, vars, x, T, u, hb, h => by
    simp only [List.map_cons, bind_all] at hb
    cases hr : bind_all (ps.map Prod.fst) us with
    | Ok rest =>
      rw [hr] at hb
      cases hb
      simp only [List.zip_cons_cons, List.find?_cons] at h
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        simp [append_env, lookup_var]
      · have hb' : (y == x) = false := by simp [hyx]
        simp only [hb'] at h
        simp only [append_env, lookup_var, Ne.symm hyx, dite_false]
        exact lookup_bind_found vars hr h
    | _ => rw [hr] at hb; cases hb

/-- A variable of `ps ++ Γ`: one of the parameters `ps`, at the position of its value of `us`,
or one of `Γ`. -/
theorem bound_cases {Q : Value → Ty → Prop} : ∀ {ps : List (Id × Ty)} {us : List Value},
    List.Forall₂ (fun u p => Q u p.2) us ps → ∀ x,
    (∃ T u, ps.lookup x = some T ∧ Q u T ∧ (ps.zip us).find? (·.1.1 == x) = some ((x, T), u)) ∨
    (ps.lookup x = none ∧ x ∉ ps.map Prod.fst)
  | [], [], _, x => .inr ⟨rfl, by simp⟩
  | (y, U) :: ps, v :: us, .cons hv hr, x => by
    by_cases hyx : y = x
    · subst hyx
      exact .inl ⟨U, v, by simp, hv, by simp⟩
    · have hb : (x == y) = false := by simp [Ne.symm hyx]
      have hb' : (y == x) = false := by simp [hyx]
      rcases bound_cases hr x with ⟨T, u, h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact .inl ⟨T, u, by simp [List.lookup, hb, h1], h2, by simp [hb', h3]⟩
      · exact .inr ⟨by simp [List.lookup, hb, h1], by simp [Ne.symm hyx, h2]⟩

theorem lookup_append_none {ps Γ : List (Id × Ty)} {x : Id} (h : ps.lookup x = none) :
    (ps ++ Γ).lookup x = Γ.lookup x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.lookup] at h ⊢
    simp only [List.cons_append, List.lookup]
    split at h
    · cases h
    · exact ih h

theorem lookup_append_some {ps Γ : List (Id × Ty)} {x : Id} {T : Ty}
    (h : ps.lookup x = some T) : (ps ++ Γ).lookup x = some T := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.cons_append, List.lookup] at h ⊢
    split at h
    · exact h
    · exact ih h

/-- The environment of the body of a quantifier, at the values `us` of its parameters. -/
theorem envTy_bounds {Γ ps : List (Id × Ty)} {tys : List TypeBinding} {vars bs : List Binding}
    (hE : EnvTy D Γ (.Env tys vars)) {us : List Value}
    (hus : List.Forall₂ (fun u p => HasV D u p.2) us ps)
    (hb : bind_all (ps.map Prod.fst) us = .Ok bs) :
    EnvTy D (ps ++ Γ) (.Env tys (append_env bs vars)) := by
  intro y U hy v hv
  simp only [env_vars] at hv
  rcases bound_cases hus y with ⟨T, u, h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [lookup_append_some h1] at hy
    cases hy
    rw [lookup_bind_found vars hb h3] at hv
    cases hv
    exact h2
  · rw [lookup_append_none h1] at hy
    rw [lookup_bind_not vars hb h2] at hv
    exact hE y U hy v hv

theorem varsOk_bounds {Γ ps : List (Id × Ty)} (hn : (ps.map Prod.fst).Nodup)
    {tys : List TypeBinding} {vars bs : List Binding} {M : SmtModel}
    (hV : VarsOk D Γ (.Env tys vars) M) {us : List Value}
    (hus : List.Forall₂ (fun u p => HasV D u p.2) us ps)
    (hb : bind_all (ps.map Prod.fst) us = .Ok bs) :
    VarsOk D (ps ++ Γ) (.Env tys (append_env bs vars))
      (boundModels D M ps (us.map (trV D))) := by
  intro y U hy v hv
  simp only [env_vars] at hv
  simp only [__smtx_model_eval, boundModels]
  rw [lookup_setConsts]
  rcases bound_cases hus y with ⟨T, u, h1, _, h3⟩ | ⟨h1, h2⟩
  · rw [lookup_append_some h1] at hy
    cases hy
    rw [lookup_bind_found vars hb h3] at hv
    cases hv
    rw [bindingOf_bounds_found hn h3]
  · rw [lookup_append_none h1] at hy
    rw [lookup_bind_not vars hb h2] at hv
    rw [bindingOf_bounds_none _ (fun h => h2 (by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨p, hp, nm_inj he⟩)), lookup_pushAll]
    have := hV y U hy v hv
    simpa only [__smtx_model_eval] using this

theorem callsOk_bounds {S : List Sig} {ps : List (Id × Ty)} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    {n : Int} {M : SmtModel} (hc : CallsOk G O P D S n M) (ws : List SmtValue) :
    CallsOk G O P D S n (boundModels D M ps ws) := by
  intro s' hs' tenv vs v hvs hcall
  have := hc s' hs' tenv vs v hvs hcall
  simp only [__smtx_model_eval] at this ⊢
  rw [boundModels, applyAll_setConsts, applyAll_pushAll, lookup_setConsts,
    bindingOf_bounds_none _ (fun h => by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      exact (hB p hp).fresh s' hs' (nm_inj he)), lookup_pushAll]
  exact this


theorem has_type_of_hasV (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    {x : Id} {T : Ty} (hB : QBinder D S x T) {u : Value} (h : HasV D u T) (env : Env) :
    O.has_type P env u T = true := by
  rcases hB.data with rfl | rfl | hsd
  · cases u <;> simp_all [HasV, hO.has_type]
  · cases u <;> simp_all [HasV, hO.has_type]
  · exact (has_type_iff_k hO hD hsd hPD hpl _ u T env (Nat.lt_succ_self _) hB.ty.1 hB.ty.2).mpr h

theorem params_map_ids : ∀ ps : List (Id × Ty),
    param_ids (ps.map fun p => Param.Param p.1 p.2) = ps.map Prod.fst
  | [] => rfl
  | _ :: ps => by simp [param_ids, params_map_ids ps]

theorem paramPairs_map : ∀ ps : List (Id × Ty),
    paramPairs (ps.map fun p => Param.Param p.1 p.2) = ps
  | [] => rfl
  | _ :: ps => by simp [paramPairs, paramPairs_map ps]

theorem pht_bounds (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P) :
    ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) → ∀ (vs : List Value) (env : Env),
      O.params_have_types P env vs (ps.map fun p => Param.Param p.1 p.2) = true ↔
        List.Forall₂ (fun u p => HasV D u p.2) vs ps
  | [], _, vs, env => by cases vs <;> simp [hO.params_have_types]
  | (x, T) :: ps, hB, vs, env => by
    cases vs with
    | nil => simp [hO.params_have_types]
    | cons v vs =>
      rw [hO.params_have_types]
      simp only [List.map_cons, Bool.and_eq_true, List.forall₂_cons]
      have hB0 := hB (x, T) List.mem_cons_self
      rw [pht_bounds hO hD hPD hpl (fun p hp => hB p (List.mem_cons_of_mem _ hp))]
      exact and_congr
        ⟨hasV_of_has_type hO hD hPD hpl hB0, fun h => has_type_of_hasV hO hD hPD hpl hB0 h _⟩
        Iff.rfl

theorem bind_all_ok : ∀ {ids : List Id} {vs : List Value}, ids.length = vs.length →
    ∃ bs, bind_all ids vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: ids, v :: vs, h => by
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ids) (vs := vs) (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp [bind_all, hbs]⟩

theorem typedAll_trV (hD : DataOk D) (M : SmtModel) : ∀ {us : List Value} {ps : List (Id × Ty)},
    List.Forall₂ (fun u p => HasV D u p.2) us ps → TypedAll M (ptys D ps) (us.map (trV D))
  | [], [], _ => trivial
  | _ :: _, (x, _) :: _, .cons h hs => ⟨typed_trV hD M (nm x) h, typedAll_trV hD M hs⟩

theorem values_of_typedAll (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    (M : SmtModel) : ∀ {ps : List (Id × Ty)} {ws : List SmtValue},
    (∀ p ∈ ps, QBinder D S p.1 p.2) → TypedAll M (ptys D ps) ws →
    ∃ us, us.map (trV D) = ws ∧ List.Forall₂ (fun u p => HasV D u p.2) us ps
  | [], [], _, _ => ⟨[], rfl, .nil⟩
  | (x, T) :: ps, w :: ws, hB, h => by
    obtain ⟨u, hu, huT, _⟩ := value_of_typeof hO hD hPD hpl (.Env [] []) (hB _ List.mem_cons_self)
      h.1.1
    obtain ⟨us, hus, hR⟩ := values_of_typedAll hO hD hPD hpl M
      (fun p hp => hB p (List.mem_cons_of_mem _ hp)) h.2
    exact ⟨u :: us, by simp [hu, hus], .cons huT hR⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → l.length = m.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [forall₂_length h]

/-- The agreement of a universal quantifier of several parameters. -/
theorem ev_foralls (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {n : Int}
    {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {b : Expr} (hne : ps ≠ [])
    (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hn : (ps.map Prod.fst).Nodup)
    (hb : HasTy D S (ps ++ Γ) b .BooleanType) (ih : Ev G O P D S n (ps ++ Γ) b .BooleanType) :
    Ev G O P D S n Γ (.Forall (ps.map fun p => .Param p.1 p.2) b) .BooleanType := by
  intro env v hE he
  cases env with
  | Env tys vars =>
  have htr : tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) b) =
      .not (exs (ptys D ps) (.not (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) b)))) := by
    simp [tr, paramPairs_map]
  rw [feval] at he
  split at he
  · next h1 =>
    simp only [decide_eq_true_eq] at h1
    obtain ⟨vs, hvs⟩ := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    obtain ⟨hp, hi⟩ := hvs
    have hus := (pht_bounds hO hS.data hPD hpl hB vs _).1 hp
    cases he
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
      (by simp [forall₂_length hus])
    simp only [finstance, params_map_ids, hbs] at hi
    obtain ⟨_, hM⟩ := ih _ _ (envTy_bounds hE hus hbs) hi
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    have ht := typedAll_trV hS.data M hus
    rw [htr, eval_not_def, eval_exs_true ht]
    · rfl
    rw [eval_not_def, eval_bounds hB hn M (by simp [forall₂_length hus]) hb,
      hM _ (wf_bounds hw ht) (callsOk_bounds hB hc _) (varsOk_bounds hn hV hus hbs)]
    rfl
  · split at he
    · cases he
    split at he
    · next h3 =>
      cases he
      refine ⟨trivial, fun M hw hc hV => ?_⟩
      obtain ⟨k, ks, hks⟩ : ∃ k ks, ptys D ps = k :: ks := by
        cases ps with
        | nil => exact absurd rfl hne
        | cons p ps => exact ⟨_, _, rfl⟩
      rw [htr, eval_not_def, hks, eval_exs_false]
      · rfl
      intro ws hws hwv
      rw [← hks] at hws hwv
      obtain ⟨us, rfl, hus⟩ := values_of_typedAll hO hS.data hPD hpl M hB hws
      simp only [decide_eq_true_eq] at h3
      have hi := h3 us
      rw [(pht_bounds hO hS.data hPD hpl hB us _).2 hus] at hi
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
      obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := us)
        (by simp [forall₂_length hus])
      simp only [finstance, params_map_ids, hbs] at hi
      obtain ⟨_, hM⟩ := ih _ _ (envTy_bounds hE hus hbs) hi
      rw [eval_not_def, eval_bounds hB hn M (by simp [forall₂_length hus]) hb,
        hM _ (wf_bounds hw hws) (callsOk_bounds hB hc _) (varsOk_bounds hn hV hus hbs)] at hwv
      simp [trV, __smtx_model_eval_not, native_not] at hwv
    · cases he

end Agree

/-! ## The expressions of the query -/

/-- The assumptions of the query: the Booleans of the fragment, and the universal quantifiers of
one parameter or more whose bodies are. -/
inductive Formula (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Prop where
  | leaf {p : Expr} : HasTy D S Γ p .BooleanType → Formula D S Γ p
  | forall_ {x : Id} {T : Ty} {b : Expr} : QBinder D S x T →
      HasTy D S ((x, T) :: Γ) b .BooleanType → Formula D S Γ (.Forall [.Param x T] b)
  | foralls {ps : List (Id × Ty)} {b : Expr} : ps ≠ [] → (∀ p ∈ ps, QBinder D S p.1 p.2) →
      (ps.map Prod.fst).Nodup → HasTy D S (ps ++ Γ) b .BooleanType →
      Formula D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) b)

/-- The expressions of the query: `QTy e e'` where `e` is the Boolean `e'` of the fragment with
assumptions (`Formula`) around Booleans, under conjunctions, disjunctions, negations and the
branches of conditionals. The term of `e` is that of `e'`, and so is its value where it has one. -/
inductive QTy (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) : Expr → Expr → Prop where
  | leaf {e : Expr} : HasTy D S Γ e .BooleanType → QTy D S Γ e e
  | assume {p b b' : Expr} : Formula D S Γ p → QTy D S Γ b b' → QTy D S Γ (.Assume p b) b'
  | ite {c a a' b b' : Expr} : HasTy D S Γ c .BooleanType → QTy D S Γ a a' → QTy D S Γ b b' →
      QTy D S Γ (.IfExpr c a b) (.IfExpr c a' b')
  | and {es es' : List Expr} : es.length = es'.length → (∀ q ∈ es.zip es', QTy D S Γ q.1 q.2) →
      QTy D S Γ (.And es) (.And es')
  | or {es es' : List Expr} : es.length = es'.length → (∀ q ∈ es.zip es', QTy D S Γ q.1 q.2) →
      QTy D S Γ (.Or es) (.Or es')
  | not {a a' : Expr} : QTy D S Γ a a' → QTy D S Γ (.Not a) (.Not a')

theorem exists_zip_right {α β : Type} :
    ∀ {l : List α} {m : List β}, l.length = m.length → ∀ {b : β}, b ∈ m → ∃ a, (a, b) ∈ l.zip m
  | [], [], _, _, hb => by simp at hb
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | a :: l, b' :: m, hl, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, by simp⟩
    · obtain ⟨a', ha'⟩ := exists_zip_right (l := l) (by simpa using hl) hb
      exact ⟨a', by simp [ha']⟩

theorem exists_zip_left {α β : Type} :
    ∀ {l : List α} {m : List β}, l.length = m.length → ∀ {a : α}, a ∈ l → ∃ b, (a, b) ∈ l.zip m
  | [], [], _, _, ha => by simp at ha
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | a' :: l, b :: m, hl, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, by simp⟩
    · obtain ⟨b', hb'⟩ := exists_zip_left (l := l) (m := m) (by simpa using hl) ha
      exact ⟨b', by simp [hb']⟩

theorem map_zip_eq {α β : Type} (f : α → β) :
    ∀ {l m : List α}, l.length = m.length → (∀ p ∈ l.zip m, f p.1 = f p.2) → l.map f = m.map f
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l, b :: m, hl, h => by
    simp only [List.map_cons, h (a, b) (by simp),
      map_zip_eq f (l := l) (m := m) (by simpa using hl) (fun p hp => h p (by simp [hp]))]

theorem hasTy_of_q {Γ : List (Id × Ty)} {e e' : Expr} (h : QTy D S Γ e e') :
    HasTy D S Γ e' .BooleanType := by
  induction h with
  | leaf h => exact h
  | assume _ _ ih => exact ih
  | ite hc _ _ iha ihb => exact .ite hc iha ihb
  | and hl _ ih =>
    exact .and fun e he => by
      obtain ⟨a, ha⟩ := exists_zip_right hl he
      exact ih _ ha
  | or hl _ ih =>
    exact .or fun e he => by
      obtain ⟨a, ha⟩ := exists_zip_right hl he
      exact ih _ ha
  | not _ ih => exact .not ih

theorem tr_of_q {Γ : List (Id × Ty)} {e e' : Expr} (h : QTy D S Γ e e') :
    tr D S Γ e = tr D S Γ e' := by
  induction h with
  | leaf => rfl
  | assume _ _ ih => simp only [tr]; exact ih
  | ite _ _ _ iha ihb => simp only [tr, iha, ihb]
  | and hl _ ih => simp only [tr, trs_eq]; rw [map_zip_eq _ hl ih]
  | or hl _ ih => simp only [tr, trs_eq]; rw [map_zip_eq _ hl ih]
  | not _ ih => simp only [tr, ih]

/-- The conditions of the assumptions of `q` that hold where `q` is true: those of the
assumptions around it, and of those of its conjuncts. -/
def condsE : Expr → List Expr
  | .Assume p b => p :: condsE b
  | .And es => es.attach.flatMap fun ⟨e, _⟩ => condsE e
  | _ => []

section Eval
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem and_true_mem {env : Env} : ∀ {es : List Expr},
    feval_and G O P n env es = .Ok (.BoolV true) →
      ∀ e ∈ es, feval G O P n env e = .Ok (.BoolV true)
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    rw [feval_and] at h
    ok_split h
    rename_i b hb
    split at h
    · next hbt =>
      subst hbt
      rcases List.mem_cons.mp he with rfl | he
      · exact eval_bool_ok hb
      · exact and_true_mem h e he
    · cases h

theorem cond_eval_lt {env : Env} : ∀ (k : Nat) (q : Expr), sizeOf q < k →
    feval G O P n env q = .Ok (.BoolV true) →
      ∀ p ∈ condsE q, feval G O P n env p = .Ok (.BoolV true)
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h, p, hp => by
    cases q
    all_goals first | (simp [condsE] at hp; done) | skip
    case Assume a b =>
      simp only [condsE] at hp
      simp only [Expr.Assume.sizeOf_spec] at hk
      rw [feval] at h
      ok_split h
      rename_i c hc
      split at h
      · next hct =>
        subst hct
        rcases List.mem_cons.mp hp with rfl | hp
        · exact eval_bool_ok hc
        · exact cond_eval_lt k b (by omega) h p hp
      · cases h
    case And es =>
      simp only [condsE, List.mem_flatMap] at hp
      simp only [Expr.And.sizeOf_spec] at hk
      rw [feval] at h
      obtain ⟨⟨e, he⟩, _, hpe⟩ := hp
      have := List.sizeOf_lt_of_mem he
      exact cond_eval_lt k e (by omega) (and_true_mem h e he) p hpe

/-- Where `q` is true, so are the conditions of its assumptions. -/
theorem cond_eval {env : Env} (q : Expr) (h : feval G O P n env q = .Ok (.BoolV true)) :
    ∀ p ∈ condsE q, feval G O P n env p = .Ok (.BoolV true) :=
  cond_eval_lt _ q (Nat.lt_succ_self _) h

theorem eval_bool_of {env : Env} {e e' : Expr}
    (h : ∀ v, feval G O P n env e = .Ok v → feval G O P n env e' = .Ok v) {b : Bool}
    (hb : feval_bool G O P n env e = .Ok b) : feval_bool G O P n env e' = .Ok b := by
  rw [Semantics.feval_bool, h _ (eval_bool_ok hb)]

theorem eval_and_of {env : Env} :
    ∀ {es es' : List Expr}, es.length = es'.length →
      (∀ q ∈ es.zip es', ∀ v, feval G O P n env q.1 = .Ok v → feval G O P n env q.2 = .Ok v) →
      ∀ {v}, feval_and G O P n env es = .Ok v → feval_and G O P n env es' = .Ok v
  | [], [], _, _, _, h => h
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | e :: es, e' :: es', hl, hq, v, h => by
    rw [feval_and] at h ⊢
    ok_split h
    rename_i b hb
    rw [eval_bool_of (hq (e, e') (by simp)) hb]
    dsimp only
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h ⊢
      exact h
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h ⊢
      exact eval_and_of (by simpa using hl) (fun q hq' => hq q (by simp [hq'])) h

theorem eval_or_of {env : Env} :
    ∀ {es es' : List Expr}, es.length = es'.length →
      (∀ q ∈ es.zip es', ∀ v, feval G O P n env q.1 = .Ok v → feval G O P n env q.2 = .Ok v) →
      ∀ {v}, feval_or G O P n env es = .Ok v → feval_or G O P n env es' = .Ok v
  | [], [], _, _, _, h => h
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | e :: es, e' :: es', hl, hq, v, h => by
    rw [feval_or] at h ⊢
    ok_split h
    rename_i b hb
    rw [eval_bool_of (hq (e, e') (by simp)) hb]
    dsimp only
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h ⊢
      exact eval_or_of (by simpa using hl) (fun q hq' => hq q (by simp [hq'])) h
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at h ⊢
      exact h

/-- An expression of the query has the value of its expression of the fragment. -/
theorem eval_of_q {Γ : List (Id × Ty)} {e e' : Expr} (h : QTy D S Γ e e') :
    ∀ env v, feval G O P n env e = .Ok v → feval G O P n env e' = .Ok v := by
  induction h with
  | leaf => exact fun _ _ h => h
  | assume _ _ ih =>
    intro env v he
    rw [feval] at he
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact ih env v he
  | ite _ _ _ iha ihb =>
    intro env v he
    rw [feval] at he ⊢
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he ⊢
      exact ihb env v he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he ⊢
      exact iha env v he
  | and hl _ ih =>
    intro env v he
    rw [feval] at he ⊢
    exact eval_and_of hl (fun q hq => ih q hq env) he
  | or hl _ ih =>
    intro env v he
    rw [feval] at he ⊢
    exact eval_or_of hl (fun q hq => ih q hq env) he
  | not _ ih =>
    intro env v he
    rw [feval] at he ⊢
    ok_split he
    rename_i b hb
    rw [eval_bool_of (ih env) hb]
    exact he

end Eval

section Assumed
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

/-- The agreement of an assumption of the query. -/
theorem ev_formula (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {p : Expr} (h : Formula D S Γ p) :
    Ev G O P D S n Γ p .BooleanType := by
  cases h with
  | leaf h => exact ev hO hty hS hPD hct h
  | forall_ hB hb => exact ev_forall hO hS hPD hpl hB hb (ev hO hty hS hPD hct hb)
  | foralls hne hB hn hb => exact ev_foralls hO hS hPD hpl hne hB hn hb (ev hO hty hS hPD hct hb)

/-- The term of a universal quantifier. -/
def isQuant : SmtTerm → Bool
  | .not (.exists _ _ _) => true
  | _ => false

/-- What an assumption `φ` of an expression of the query gives: it is true, or it is the term of
a universal quantifier of the query that is true, whose agreement needs the program without
refinements (`ev_formula`). -/
def QHolds (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int)
    (Γ : List (Id × Ty)) (env : Env) (M : SmtModel) (φ : SmtTerm) : Prop :=
  __smtx_model_eval M φ = SmtValue.Boolean true ∨
    ∃ p, Formula D S Γ p ∧ tr D S Γ p = φ ∧
      feval G O P n env p = .Ok (.BoolV true) ∧ isQuant φ = true

/-- What `q_assumes` says of `e`: `Assumed` with the terms as they are. -/
def QAssumed (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int)
    (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ env v, EnvTy D Γ env → feval G O P n env e = .Ok v →
    ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M → ∀ K, KSound M K →
      ∀ φ, assumesW D S Γ (fun t => t) K φ e = true → QHolds G O P D S n Γ env M φ

theorem qAssumed_of (h : Assumed G O P D S n Γ e) : QAssumed G O P D S n Γ e :=
  fun env v hE he M hw hc hV K hK φ hr =>
    .inl (h env v hE he M hw hc hV M (fun t => t) hw (fun _ _ _ => rfl) K hK φ hr)

/-- The term of an expression of the query is that of a value of its expression of the fragment,
where it has one. -/
theorem q_agrees (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e e' : Expr} (h : QTy D S Γ e e')
    {env : Env} (hE : EnvTy D Γ env) {b : Bool} (hb : feval_bool G O P n env e = .Ok b)
    {M : SmtModel}
    (hw : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) :
    __smtx_model_eval M (tr D S Γ e) = trV D (.BoolV b) := by
  rw [tr_of_q h]
  exact (ev hO hty hS hPD hct (hasTy_of_q h) env _ hE
    (eval_of_q h env _ (eval_bool_ok hb))).2 M hw hc hV

section Lists
variable {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel}
  (hw : model_wf M) (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M)
  {K : List (SmtTerm × Bool)} (hK : KSound M K) {φ : SmtTerm}
include hE hw hc hV hK

theorem q_assumed_and (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) :
    ∀ (es es' : List Expr) (v : Value), es.length = es'.length →
      (∀ q ∈ es.zip es', QTy D S Γ q.1 q.2) → (∀ q ∈ es.zip es', QAssumed G O P D S n Γ q.1) →
      feval_and G O P n env es = .Ok v →
      assumesAnd D S Γ (fun t => t) K φ es = true → QHolds G O P D S n Γ env M φ
  | [], _, _, _, _, _, _, hr => by simp [assumesAnd] at hr
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | e :: es, e' :: es', v, hl, hq, ih, h, hr => by
    rw [feval_and] at h
    ok_split h
    rename_i b hb
    simp only [assumesAnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | ⟨hred, hr⟩
    · exact ih (e, e') (by simp) env _ hE (eval_bool_ok hb) M hw hc hV K hK φ hr
    · have hb' := red_agrees hty hw hK
        (q_agrees hO hty hS hPD hct (hq (e, e') (by simp)) hE hb hw hc hV) hred
      subst hb'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
      exact q_assumed_and hO hty hS hPD hct es es' v (by simpa using hl)
        (fun q hq' => hq q (by simp [hq'])) (fun q hq' => ih q (by simp [hq'])) h hr

theorem q_assumed_or (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hct : CallTy G O P D S n) :
    ∀ (es es' : List Expr) (v : Value), es.length = es'.length →
      (∀ q ∈ es.zip es', QTy D S Γ q.1 q.2) → (∀ q ∈ es.zip es', QAssumed G O P D S n Γ q.1) →
      feval_or G O P n env es = .Ok v →
      assumesOr D S Γ (fun t => t) K φ es = true → QHolds G O P D S n Γ env M φ
  | [], _, _, _, _, _, _, hr => by simp [assumesOr] at hr
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | e :: es, e' :: es', v, hl, hq, ih, h, hr => by
    rw [feval_or] at h
    ok_split h
    rename_i b hb
    simp only [assumesOr, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | ⟨hred, hr⟩
    · exact ih (e, e') (by simp) env _ hE (eval_bool_ok hb) M hw hc hV K hK φ hr
    · have hb' := red_agrees hty hw hK
        (q_agrees hO hty hS hPD hct (hq (e, e') (by simp)) hE hb hw hc hV) hred
      subst hb'
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at h
      exact q_assumed_or hO hty hS hPD hct es es' v (by simpa using hl)
        (fun q hq' => hq q (by simp [hq'])) (fun q hq' => ih q (by simp [hq'])) h hr

end Lists

/-- The assumptions that the evaluation of an expression of the query goes through hold, where it
has a value, in the models where the calls and the variables agree: those of its expressions of
the fragment (`holds_of_assumesW`), and its assumptions, which are true there, by the agreement of
their quantifiers. -/
theorem q_assumes (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) (hct : CallTy G O P D S n) {Γ : List (Id × Ty)} {e e' : Expr}
    (h : QTy D S Γ e e') : QAssumed G O P D S n Γ e := by
  induction h with
  | leaf h => exact qAssumed_of (holds_of_assumesW hO hty hS hPD hct h)
  | @assume p b b' hp _ ih =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [feval] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    simp only [assumesW, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with (hr | hr) | hr
    · subst hr
      cases hp with
      | leaf hp' =>
        exact .inl ((ev hO hty hS hPD hct hp' env _ hE (eval_bool_ok hx)).2 M hw hc hV)
      | forall_ hB hb =>
        exact .inr ⟨_, .forall_ hB hb, rfl, eval_bool_ok hx, by simp [tr, isQuant, exs, ptys,
          paramPairs]⟩
      | foralls hne hB hn hb =>
        refine .inr ⟨_, .foralls hne hB hn hb, rfl, eval_bool_ok hx, ?_⟩
        obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp [tr, isQuant, exs, ptys, paramPairs]
    · cases hp with
      | leaf hp =>
        exact .inl <| holds_of_assumesW hO hty hS hPD hct hp env _ hE (eval_bool_ok hx) M hw hc hV M
          (fun t => t) hw (fun _ _ _ => rfl) K hK φ hr
      | forall_ => simp [assumesW] at hr
      | foralls => simp [assumesW] at hr
    · exact ih env v hE he M hw hc hV K hK φ hr
  | ite htc _ _ iha ihb =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [feval] at he
    ok_split he
    rename_i b hb
    have hcM := (ev hO hty hS hPD hct htc env _ hE (eval_bool_ok hb)).2 M hw hc hV
    simp only [assumesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ((hr | ⟨hred, hr⟩) | ⟨hred, hr⟩) | ⟨hra, hrb⟩
    · exact .inl <| holds_of_assumesW hO hty hS hPD hct htc env _ hE (eval_bool_ok hb) M hw hc hV
        M (fun t => t) hw (fun _ _ _ => rfl) K hK φ hr
    · have hb' := red_agrees hty hw hK hcM hred
      subst hb'
      rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact iha env v hE he M hw hc hV K hK φ hr
    · have hb' := red_agrees hty hw hK hcM hred
      subst hb'
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      exact ihb env v hE he M hw hc hV K hK φ hr
    · cases b
      · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
        exact ihb env v hE he M hw hc hV K hK φ hrb
      · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
        exact iha env v hE he M hw hc hV K hK φ hra
  | @and es es' hl hq ih =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [feval] at he
    simp only [assumesW] at hr
    exact q_assumed_and hE hw hc hV hK hO hty hS hPD hct es es' v hl hq ih he hr
  | @or es es' hl hq ih =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [feval] at he
    simp only [assumesW] at hr
    exact q_assumed_or hE hw hc hV hK hO hty hS hPD hct es es' v hl hq ih he hr
  | not _ ih =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [feval] at he
    ok_split he
    rename_i b hb
    simp only [assumesW] at hr
    exact ih env _ hE (eval_bool_ok hb) M hw hc hV K hK φ hr

/-- The assumptions that the evaluation of an expression of the query goes through hold, where it
has a value, in the models where the calls and the variables agree, in a program without
refinements (`ProgPlain`), where its quantifiers agree. -/
theorem q_holds_of_assumes (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) (hpl : ProgPlain D P) (hct : CallTy G O P D S n) {Γ : List (Id × Ty)}
    {e e' : Expr} (h : QTy D S Γ e e') (env : Env) (v : Value) (hE : EnvTy D Γ env)
    (he : feval G O P n env e = .Ok v) (M : SmtModel) (hw : model_wf M)
    (hc : CallsOk G O P D S n M) (hV : VarsOk D Γ env M) (K : List (SmtTerm × Bool))
    (hK : KSound M K) (φ : SmtTerm) (hr : assumesW D S Γ (fun t => t) K φ e = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  rcases q_assumes hO hty hS hPD hct h env v hE he M hw hc hV K hK φ hr with
    h | ⟨p, hp, rfl, hp', _⟩
  · exact h
  · exact (ev_formula hO hty hS hPD hpl hct hp env _ hE hp').2 M hw hc hV

end Assumed

end Inox.Bridge
