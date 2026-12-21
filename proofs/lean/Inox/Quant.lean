/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FLocal
import Inox.Reach
import Inox.Bridge.SetBinders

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

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

variable {D : List Data}

/-! ## The agreement -/

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

theorem instance_one (env : Env) (x : Id) (T : Ty) (u : Value) (b : Expr) (n : Int) :
    finstance G O P n env [.Param x T] [u] b =
      feval G O P n (.Env (env_types env) (.Binding x u :: env_vars env)) b := by
  cases env
  simp [finstanceA, param_ids, bind_all, append_env, env_types, env_vars]

/-- The values of a Boolean expression are Booleans. -/
theorem bool_of_ev {D : List Data} {m : Int} {Γ : List (Id × Ty)} {env : Env} {b : Expr}
    (ih : Ev G O P D S m Γ b .BooleanType) (hE : EnvTy D Γ env) :
    ∀ v, feval G O P m env b = .Ok v → ∃ c, v = .BoolV c := fun v hv => by
  exact hasV_bool (ih _ _ hE hv).1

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

/-- The agreement of a quantifier: where it holds or fails, its term is true or false, in the
models where the calls agree with every fuel, as the instances of a quantifier are evaluated
each with its own fuel. -/
def QAll (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) : Prop :=
  ∀ env r, EnvTy D Γ env → asmC G O P env ps b = some r →
    ∀ M, model_wf M → (∀ m, CallsOk G O P D S m M) → VarsOk D Γ env M →
      __smtx_model_eval M (tr D S Γ (.Forall ps b)) = SmtValue.Boolean r

/-- The agreement of a universal quantifier. -/
theorem ev_forall (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {x : Id}
    {T : Ty} {b : Expr} (hB : QBinder D S x T) (hR : smtNoReal (trT D T) = true)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : ∀ m, Ev G O P D S m ((x, T) :: Γ) b .BooleanType) :
    QAll G O P D S Γ [.Param x T] b := by
  intro env r hE he M hw hc hV
  cases env with
  | Env tys vars =>
  rcases Inox.FLocal.asmC_inv hO he with ⟨rfl, vs, -, hp, m, hi⟩ | ⟨rfl, h3⟩
  · obtain ⟨u, rfl, hu⟩ := (pht_one hO P _ x T vs (qbinder_wf hS.data hPD hpl hB)).1 hp
    have huT : HasV D u T := hasV_of_has_type hO hS.data hPD hpl hB hu
    replace hi := Inox.FMono.ftinstance_bool hi
      (by rw [instance_one]; exact bool_of_ev (ih m) (envTy_bound hE huT))
    rw [instance_one] at hi
    obtain ⟨_, hM⟩ := ih m _ _ (envTy_bound hE huT) hi
    have hty := typed_trV hS.data M (nm x) huT
    rw [tr_forall, eval_not_def, eval_exists_true (trV D u) hty.1 hty.2]
    · rfl
    rw [eval_not_def, eval_bound hB M _ hb, hM _ (wf_bound hw x T hty.1 hty.2)
      (callsOk_bound hB (hc m) _) (varsOk_bound hV x T u)]
    rfl
  · rw [tr_forall, eval_not_def, eval_exists_false]
    · rfl
    intro w hwT hwc hwv
    obtain ⟨u, rfl, huT, hun⟩ := value_of_typeof hS.data hB hR hwT hwc
    have hu := (has_type_iff hO hS.data hPD hpl hB
      (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) u).mpr ⟨huT, hun⟩
    have hpu := (pht_one hO P (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true)))
      x T [u] (qbinder_wf hS.data hPD hpl hB)).2 ⟨u, rfl, hu⟩
    obtain ⟨m, hi⟩ := h3 [u] fun _ => hpu
    replace hi := Inox.FMono.ftinstance_bool hi
      (by rw [instance_one]; exact bool_of_ev (ih m) (envTy_bound hE huT))
    rw [instance_one] at hi
    obtain ⟨_, hM⟩ := ih m _ _ (envTy_bound hE huT) hi
    rw [eval_not_def, eval_bound hB M _ hb, hM _ (wf_bound hw x T hwT hwc) (callsOk_bound hB (hc m) _)
      (varsOk_bound hV x T u)] at hwv
    simp [trV, __smtx_model_eval_not, native_not] at hwv

/-- Where a universal quantifier is true, its body is true at each value of its type, in the
program, in the models where the calls and the variables agree: whether or not the fields of the
datatypes are refined, which `ev_forall` doesn't allow. -/
theorem forall_at (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hS : SigOk D S) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : ∀ m, Ev G O P D S m ((x, T) :: Γ) b .BooleanType) {env : Env} (hE : EnvTy D Γ env)
    (h : asmC G O P env [.Param x T] b = some true) {u : Value}
    (hu : O.has_type P (capture env (.Forall [.Param x T] (.BooleanLiteral true))) u T = true)
    {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    __smtx_model_eval (native_model_push M (nm x) (trT D T) (trV D u))
      (substSmt (boundSubst (ptys D [(x, T)])) (tr D S ((x, T) :: Γ) b)) =
        SmtValue.Boolean true := by
  cases env with
  | Env tys vars =>
  rcases Inox.FLocal.asmC_inv hO h with ⟨e, -⟩ | ⟨-, h3⟩
  · cases e
  have hpu : O.WFC (.params_have_types P
      (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) [u] [.Param x T]) →
      O.params_have_types P
      (capture (.Env tys vars) (.Forall [.Param x T] (.BooleanLiteral true))) [u] [.Param x T]
      = true := fun hwp => by
    rw [(hTW.so hO).params_have_types _ _ _ _ hwp]
    simp only [hu, Bool.true_and]
    rw [hO.params_have_types _ _ _ _ (by wf_leaf)]
  have huT : HasV D u T := hasV_of_has_typeC hO hTW hS.data hPD hB hu
  obtain ⟨m, hi⟩ := h3 [u] hpu
  replace hi := Inox.FMono.ftinstance_bool hi
    (by rw [instance_one]; exact bool_of_ev (ih m) (envTy_bound hE huT))
  rw [instance_one] at hi
  obtain ⟨_, hM⟩ := ih m _ _ (envTy_bound hE huT) hi
  have hty := typed_trV hS.data M (nm x) huT
  rw [eval_bound hB M _ hb, hM _ (wf_bound hw x T hty.1 hty.2) (callsOk_bound hB (hc m) _)
    (varsOk_bound hV x T u)]
  rfl

/-- `forall_at` for a body that may get stuck: at each value of its type, the body is true, or
its instance gets stuck, which the quantifier skips where the functions are partial. -/
theorem forall_at_or_stuck (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hS : SigOk D S)
    (hPD : ProgData D P) {Γ : List (Id × Ty)} {x : Id} {T : Ty} {b : Expr} (hB : QBinder D S x T)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : ∀ m, Ev G O P D S m ((x, T) :: Γ) b .BooleanType) {env : Env}
    (hE : EnvTy D Γ env)
    (h : asmC G O P env [.Param x T] b = some true) {u : Value}
    (hu : O.has_type P (capture env (.Forall [.Param x T] (.BooleanLiteral true))) u T = true)
    {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    __smtx_model_eval (native_model_push M (nm x) (trT D T) (trV D u))
      (substSmt (boundSubst (ptys D [(x, T)])) (tr D S ((x, T) :: Γ) b)) =
        SmtValue.Boolean true ∨
      ∃ m, feval G O P m (.Env (env_types env) (.Binding x u :: env_vars env)) b = .Stuck :=
  .inl (forall_at hO hTW hS hPD hB hb ih hE h hu hw hc hV)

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
  refine hc.of_same fun s' hs' ws => ?_
  simp only [__smtx_model_eval]
  rw [boundModels, applyAll_setConsts, applyAll_pushAll, lookup_setConsts,
    bindingOf_bounds_none _ (fun h => by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      exact (hB p hp).fresh s' hs' (nm_inj he)), lookup_pushAll]


theorem params_map_ids : ∀ ps : List (Id × Ty),
    param_ids (ps.map fun p => Param.Param p.1 p.2) = ps.map Prod.fst
  | [] => rfl
  | _ :: ps => by simp [param_ids, params_map_ids ps]

theorem paramPairs_map : ∀ ps : List (Id × Ty),
    paramPairs (ps.map fun p => Param.Param p.1 p.2) = ps
  | [] => rfl
  | _ :: ps => by simp [paramPairs, paramPairs_map ps]

theorem pht_bounds_wf (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P) :
    ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) → ∀ (vs : List Value) (env : Env),
      O.WF (.params_have_types P env vs (ps.map fun p => Param.Param p.1 p.2))
  | [], _, vs, env => by cases vs <;> wf_leaf
  | (x, T) :: ps, hB, vs, env => by
    cases vs with
    | nil => wf_leaf
    | cons v vs =>
      obtain ⟨β, h1⟩ := qbinder_wf (env := env) hD hPD hpl (hB (x, T) List.mem_cons_self) v
      exact wf_params_cons h1 fun _ =>
        pht_bounds_wf hD hPD hpl (fun p hp => hB p (List.mem_cons_of_mem _ hp)) vs _

theorem pht_bounds (hO : O.Sound) (hD : DataOk D) {P : Program} (hPD : ProgData D P)
    (hpl : ProgPlain D P) :
    ∀ {ps : List (Id × Ty)}, (∀ p ∈ ps, QBinder D S p.1 p.2) → ∀ (vs : List Value) (env : Env),
      O.params_have_types P env vs (ps.map fun p => Param.Param p.1 p.2) = true ↔
        List.Forall₂ (fun u p => HasV D u p.2 ∧ NodupV D u) vs ps
  | [], _, vs, env => by cases vs <;> simp (disch := wf_leaf) [hO.params_have_types]
  | (x, T) :: ps, hB, vs, env => by
    cases vs with
    | nil => simp (disch := wf_leaf) [hO.params_have_types]
    | cons v vs =>
      rw [hO.params_have_types _ _ _ _ (pht_bounds_wf hD hPD hpl hB _ _)]
      simp only [List.map_cons, Bool.and_eq_true, List.forall₂_cons]
      have hB0 := hB (x, T) List.mem_cons_self
      rw [pht_bounds hO hD hPD hpl (fun p hp => hB p (List.mem_cons_of_mem _ hp))]
      exact and_congr (has_type_iff hO hD hPD hpl hB0 _ v) Iff.rfl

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
    (∀ p ∈ ps, QBinder D S p.1 p.2) → (∀ p ∈ ps, smtNoReal (trT D p.2) = true) →
    TypedAll M (ptys D ps) ws →
    ∃ us, us.map (trV D) = ws ∧ List.Forall₂ (fun u p => HasV D u p.2 ∧ NodupV D u) us ps
  | [], [], _, _, _ => ⟨[], rfl, .nil⟩
  | (x, T) :: ps, w :: ws, hB, hR, h => by
    obtain ⟨u, hu, huT⟩ := value_of_typeof hD (hB _ List.mem_cons_self) (hR _ List.mem_cons_self)
      h.1.1 h.1.2
    obtain ⟨us, hus, hR'⟩ := values_of_typedAll hO hD hPD hpl M
      (fun p hp => hB p (List.mem_cons_of_mem _ hp)) (fun p hp => hR p (List.mem_cons_of_mem _ hp)) h.2
    exact ⟨u :: us, by simp [hu, hus], .cons huT hR'⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → l.length = m.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [forall₂_length h]

/-- The agreement of a universal quantifier of several parameters. -/
theorem ev_foralls (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    {Γ : List (Id × Ty)} {ps : List (Id × Ty)} {b : Expr} (hne : ps ≠ [])
    (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hR : ∀ p ∈ ps, smtNoReal (trT D p.2) = true)
    (hn : (ps.map Prod.fst).Nodup)
    (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (ih : ∀ m, Ev G O P D S m (ps ++ Γ) b .BooleanType) :
    QAll G O P D S Γ (ps.map fun p => .Param p.1 p.2) b := by
  intro env r hE he M hw hc hV
  cases env with
  | Env tys vars =>
  have htr : tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) b) =
      .not (exs (ptys D ps) (.not (substSmt (boundSubst (ptys D ps)) (tr D S (ps ++ Γ) b)))) := by
    simp [tr, paramPairs_map]
  rcases Inox.FLocal.asmC_inv hO he with ⟨rfl, vs, -, hp, m, hi⟩ | ⟨rfl, h3⟩
  · have hus := ((pht_bounds hO hS.data hPD hpl hB vs _).1 hp).imp fun _ _ h => h.1
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
      (by simp [forall₂_length hus])
    replace hi := Inox.FMono.ftinstance_bool hi
      (by simp only [finstanceA, params_map_ids, hbs]; exact bool_of_ev (ih m) (envTy_bounds hE hus hbs))
    simp only [finstanceA, params_map_ids, hbs] at hi
    obtain ⟨_, hM⟩ := ih m _ _ (envTy_bounds hE hus hbs) hi
    have ht := typedAll_trV hS.data M hus
    rw [htr, eval_not_def, eval_exs_true ht]
    · rfl
    rw [eval_not_def, eval_bounds hB hn M (by simp [forall₂_length hus]) hb,
      hM _ (wf_bounds hw ht) (callsOk_bounds hB (hc m) _) (varsOk_bounds hn hV hus hbs)]
    rfl
  · obtain ⟨k, ks, hks⟩ : ∃ k ks, ptys D ps = k :: ks := by
      cases ps with
      | nil => exact absurd rfl hne
      | cons p ps => exact ⟨_, _, rfl⟩
    rw [htr, eval_not_def, hks, eval_exs_false]
    · rfl
    intro ws hws hwv
    rw [← hks] at hws hwv
    obtain ⟨us, rfl, hus'⟩ := values_of_typedAll hO hS.data hPD hpl M hB hR hws
    have hpu := (pht_bounds hO hS.data hPD hpl hB us
      (capture (.Env tys vars) (.Forall (ps.map fun p => .Param p.1 p.2) (.BooleanLiteral true)))).2 hus'
    have hus := hus'.imp fun _ _ h => h.1
    obtain ⟨m, hi⟩ := h3 us fun _ => hpu
    obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := us)
      (by simp [forall₂_length hus])
    replace hi := Inox.FMono.ftinstance_bool hi
      (by simp only [finstanceA, params_map_ids, hbs]; exact bool_of_ev (ih m) (envTy_bounds hE hus hbs))
    simp only [finstanceA, params_map_ids, hbs] at hi
    obtain ⟨_, hM⟩ := ih m _ _ (envTy_bounds hE hus hbs) hi
    rw [eval_not_def, eval_bounds hB hn M (by simp [forall₂_length hus]) hb,
      hM _ (wf_bounds hw hws) (callsOk_bounds hB (hc m) _) (varsOk_bounds hn hV hus hbs)] at hwv
    simp [trV, __smtx_model_eval_not, native_not] at hwv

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
  | assume {p b b' : Expr} : HasTy D S Γ p .BooleanType → QTy D S Γ b b' →
      QTy D S Γ (.Assume p b) b'
  | assumeQ {ps : List Param} {q b b' : Expr} : Formula D S Γ (.Forall ps q) → QTy D S Γ b b' →
      QTy D S Γ (.PropAssume (.Forall ps q) b) b'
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
  | assumeQ _ _ ih => exact ih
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
  | assumeQ _ _ ih => simp only [tr]; exact ih
  | ite _ _ _ iha ihb => simp only [tr, iha, ihb]
  | and hl _ ih => simp only [tr, trs_eq]; rw [map_zip_eq _ hl ih]
  | or hl _ ih => simp only [tr, trs_eq]; rw [map_zip_eq _ hl ih]
  | not _ ih => simp only [tr, ih]

/-- The conditions of the assumptions of `q` that hold where `q` is true: those of the
assumptions around it, and of those of its conjuncts. -/
def condsE : Expr → List Expr
  | .Assume p b => p :: condsE b
  | .PropAssume (.Forall ps q) b => .Forall ps q :: condsE b
  | .And es => es.attach.flatMap fun ⟨e, _⟩ => condsE e
  | _ => []

section Eval
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

theorem and_true_mem {env : Env} : ∀ {es : List Expr},
    feval_and G O P n env es = .Ok (.BoolV true) →
      ∀ e ∈ es, feval G O P n env e = .Ok (.BoolV true)
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
    rw [feval_andA] at h
    ok_split h
    rename_i b hb
    split at h
    · next hbt =>
      subst hbt
      rcases List.mem_cons.mp he with rfl | he
      · exact eval_bool_ok hb
      · exact and_true_mem h e he
    · cases h

/-- An assumption holds: a quantifier as the truth of quantifiers says, and a Boolean when it
evaluates to `true`. -/
def PHolds (G : Graph) (O : Oracle) (P : Program) (n : Int) (env : Env) : Expr → Prop
  | .Forall ps b => asmC G O P env ps b = some true
  | p => feval G O P n env p = .Ok (.BoolV true)

theorem pHolds_of_eval {env : Env} {p : Expr} (h : feval G O P n env p = .Ok (.BoolV true)) :
    PHolds G O P n env p := by
  cases p <;> first
    | exact h
    | (rw [fevalA] at h; cases h)

/-- A Boolean of the fragment that holds evaluates to `true`. -/
theorem eval_of_pHolds {Γ : List (Id × Ty)} {env : Env} {p : Expr}
    (h : HasTy D S Γ p .BooleanType) (hp : PHolds G O P n env p) :
    feval G O P n env p = .Ok (.BoolV true) := by
  cases p <;> first
    | exact hp
    | (cases h)

theorem cond_eval_lt (hO : O.Sound) {env : Env} : ∀ (k : Nat) (q : Expr), sizeOf q < k →
    feval G O P n env q = .Ok (.BoolV true) →
      ∀ p ∈ condsE q, PHolds G O P n env p
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h, p, hp => by
    cases q
    all_goals try (simp [condsE] at hp)
    case Assume a b =>
      simp only [Expr.Assume.sizeOf_spec] at hk
      rw [fevalA] at h
      ok_split h
      rename_i c hc
      split at h
      · next hct =>
        subst hct
        rcases hp with rfl | hp
        · exact pHolds_of_eval (eval_bool_ok hc)
        · exact cond_eval_lt hO k b (by omega) h p hp
      · cases h
    case And es =>
      simp only [Expr.And.sizeOf_spec] at hk
      rw [fevalA] at h
      obtain ⟨e, he, hpe⟩ := hp
      have := List.sizeOf_lt_of_mem he
      exact cond_eval_lt hO k e (by omega) (and_true_mem h e he) p hpe
    case PropAssume a b =>
      cases a
      all_goals try (simp [condsE] at hp; done)
      case Forall ps q =>
        simp only [condsE] at hp
        simp only [Expr.PropAssume.sizeOf_spec] at hk
        obtain ⟨hq, hb⟩ := Inox.FMono.feval_assume_inv hO h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hq
        · exact cond_eval_lt hO k b (by omega) hb p hp

/-- Where `q` is true, the conditions of its assumptions hold. -/
theorem cond_eval (hO : O.Sound) {env : Env} (q : Expr) (h : feval G O P n env q = .Ok (.BoolV true)) :
    ∀ p ∈ condsE q, PHolds G O P n env p :=
  cond_eval_lt hO _ q (Nat.lt_succ_self _) h

theorem eval_bool_of {env : Env} {e e' : Expr}
    (h : ∀ v, feval G O P n env e = .Ok v → feval G O P n env e' = .Ok v) {b : Bool}
    (hb : feval_bool G O P n env e = .Ok b) : feval_bool G O P n env e' = .Ok b := by
  rw [Semantics.feval_boolA, h _ (eval_bool_ok hb)]

theorem eval_and_of {env : Env} :
    ∀ {es es' : List Expr}, es.length = es'.length →
      (∀ q ∈ es.zip es', ∀ v, feval G O P n env q.1 = .Ok v → feval G O P n env q.2 = .Ok v) →
      ∀ {v}, feval_and G O P n env es = .Ok v → feval_and G O P n env es' = .Ok v
  | [], [], _, _, _, h => h
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | e :: es, e' :: es', hl, hq, v, h => by
    rw [feval_andA] at h ⊢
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
    rw [feval_orA] at h ⊢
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
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
      exact ih env v he
  | assumeQ _ _ ih =>
    intro env v he
    exact ih env v (Inox.FMono.feval_propAssume_body he)
  | ite _ _ _ iha ihb =>
    intro env v he
    rw [fevalA] at he ⊢
    ok_split he
    rename_i b hb
    cases b
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he ⊢
      exact ihb env v he
    · rw [dite_eq_left_of_eq_true (eq_true rfl)] at he ⊢
      exact iha env v he
  | and hl _ ih =>
    intro env v he
    rw [fevalA] at he ⊢
    exact eval_and_of hl (fun q hq => ih q hq env) he
  | or hl _ ih =>
    intro env v he
    rw [fevalA] at he ⊢
    exact eval_or_of hl (fun q hq => ih q hq env) he
  | not _ ih =>
    intro env v he
    rw [fevalA] at he ⊢
    ok_split he
    rename_i b hb
    rw [eval_bool_of (ih env) hb]
    exact he

end Eval

/-- The sorts of the variables of a chain of existential quantifiers have no reals. -/
def exsNoReal : SmtTerm → Bool
  | .exists _ T t => smtNoReal T && exsNoReal t
  | _ => true

/-- The term of a universal quantifier, `not (exists …)`, quantifies over sorts without reals:
where it is true for Inox, it is true in the models, whose values of those sorts are all values of
Inox (`ev_formula`). Any other term passes. -/
def qNoReal : SmtTerm → Bool
  | .not t => exsNoReal t
  | _ => true

theorem exsNoReal_exs : ∀ (ks : List (native_String × SmtType)) (t : SmtTerm),
    exsNoReal (exs ks t) = true → ∀ k ∈ ks, smtNoReal k.2 = true
  | [], _, _, _, hk => nomatch hk
  | (s, T) :: ks, t, h, k, hk => by
    simp only [exs, exsNoReal, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h.1
    · exact exsNoReal_exs ks t h.2 k hk

theorem exsNoReal_cases (t : SmtTerm) :
    (∃ s T u, t = .exists s T u) ∨ exsNoReal t = true := by
  unfold exsNoReal
  split
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr rfl

theorem exsNoReal_substSmt (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    (h : exsNoReal (substSmt σ t) = true) : exsNoReal t = true := by
  rcases exsNoReal_cases t with ⟨s, T, u, rfl⟩ | ht
  · simp only [substSmt, exsNoReal, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exsNoReal_substSmt σ u h.2⟩
  · exact ht
termination_by sizeOf t

/-- A substitution keeps the sorts of the variables of quantifiers. -/
theorem qNoReal_substSmt (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    (h : qNoReal (substSmt σ t) = true) : qNoReal t = true := by
  have hc : (∃ u, t = .not u) ∨ qNoReal t = true := by
    unfold qNoReal
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr rfl
  rcases hc with ⟨u, rfl⟩ | ht
  · simp only [substSmt, qNoReal] at h ⊢
    exact exsNoReal_substSmt σ u h
  · exact ht

/-- The parameters of a universal quantifier whose term is of `qNoReal` are of sorts without
reals. -/
theorem qNoReal_forall {S : List Sig} {Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : qNoReal (tr D S Γ (.Forall ps b)) = true) :
    ∀ p ∈ paramPairs ps, smtNoReal (trT D p.2) = true := by
  intro p hp
  simp only [tr, qNoReal] at h
  exact exsNoReal_exs _ _ h (nm p.1, trT D p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)

section Assumed
variable {G : Graph} {O : Oracle} {P : Program} {n : Int}

/-- The agreement of an assumption of the query: where it holds, its term is true, in the
models where the calls agree with every fuel. -/
theorem ev_formula (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P)
    (hct : ∀ m, CallTy G O P D S m) {Γ : List (Id × Ty)} {p : Expr} (h : Formula D S Γ p)
    (hR : qNoReal (tr D S Γ p) = true)
    {env : Env} (hE : EnvTy D Γ env) (hp : PHolds G O P n env p) {M : SmtModel}
    (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    __smtx_model_eval M (tr D S Γ p) = SmtValue.Boolean true := by
  cases h with
  | leaf h =>
    have he : feval G O P n env p = .Ok (.BoolV true) := by
      cases p <;> first
        | exact hp
        | (cases h)
    exact (ev hO hty hS hPD (hct n) h env _ hE he).2 M hw (hc n) hV
  | forall_ hB hb =>
    have hR' := qNoReal_forall hR
    exact ev_forall hO hS hPD hpl hB (hR' (_, _) (List.mem_singleton_self _)) hb
      (fun m => ev hO hty hS hPD (hct m) hb) env _ hE hp M hw hc hV
  | foralls hne hB hn hb =>
    have hR' := qNoReal_forall hR
    exact ev_foralls hO hS hPD hpl hne hB (fun p hp => hR' p (by simpa [paramPairs_map] using hp))
      hn hb (fun m => ev hO hty hS hPD (hct m) hb) env _ hE hp M hw hc hV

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
      PHolds G O P n env p ∧ isQuant φ = true

/-- What `q_assumes` says of `e`: `Assumed` with the terms as they are. -/
def QAssumed (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (n : Int)
    (Γ : List (Id × Ty)) (e : Expr) : Prop :=
  ∀ env v, EnvTy D Γ env → feval G O P n env e = .Ok v →
    ∀ M, model_wf M → CallsOk G O P D S n M → VarsOk D Γ env M → ∀ K, KSound M K →
      ∀ φ, assumesW D S Γ (fun t => t) K φ e = true → QHolds G O P D S n Γ env M φ

/-- An assumption of an expression of the fragment holds, or is a quantifier that is true for
Inox (`HasTy.assumeAll`), which is an assumption of the query (`Formula`). -/
theorem qHolds_of_aHolds {env : Env} {M : SmtModel} {φ : SmtTerm}
    (h : AHolds G O P D S n Γ env (fun t => t) M φ) : QHolds G O P D S n Γ env M φ := by
  rcases h with h | ⟨x, T, q, hB, hq, hr, he⟩ | ⟨ps, q, hne, hB, hn, hq, hr, he⟩
  · exact .inl h.2
  · refine .inr ⟨_, .forall_ hB hq, hr, he, ?_⟩
    rw [← hr]
    simp [tr, isQuant, exs, ptys, paramPairs]
  · have hne' : ps ≠ [] := fun h => by simp [h] at hne
    refine .inr ⟨_, .foralls hne' hB hn hq, hr, he, ?_⟩
    rw [← hr]
    obtain ⟨p, ps', rfl⟩ := List.exists_cons_of_ne_nil hne'
    simp [tr, isQuant, exs, ptys, paramPairs]

theorem qAssumed_of (h : Assumed G O P D S n Γ e) : QAssumed G O P D S n Γ e :=
  fun env v hE he M hw hc hV K hK φ hr =>
    qHolds_of_aHolds (h env v hE he M hw hc hV M (fun t => t) hw (fun _ _ _ => rfl) K hK φ hr)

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
    rw [feval_andA] at h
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
    rw [feval_orA] at h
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
    rw [fevalA] at he
    ok_split he
    rename_i x hx
    cases x
    · rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)] at he
      cases he
    rw [dite_eq_left_of_eq_true (eq_true rfl)] at he
    simp only [assumesW, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with (hr | hr) | hr
    · subst hr
      exact .inl ((ev hO hty hS hPD hct hp env _ hE (eval_bool_ok hx)).2 M hw hc hV)
    · exact qHolds_of_aHolds <| holds_of_assumesW hO hty hS hPD hct hp env _ hE (eval_bool_ok hx) M hw hc hV M
        (fun t => t) hw (fun _ _ _ => rfl) K hK φ hr
    · exact ih env v hE he M hw hc hV K hK φ hr
  | @assumeQ ps q b b' hp _ ih =>
    intro env v hE he M hw hc hV K hK φ hr
    obtain ⟨hq, he⟩ := Inox.FMono.feval_assume_inv hO he
    simp only [assumesW, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with (hr | hr) | hr
    · subst hr
      refine .inr ⟨_, hp, rfl, hq, ?_⟩
      cases hp with
      | leaf hp' => cases hp'
      | forall_ hB hb => simp [tr, isQuant, exs, ptys, paramPairs]
      | foralls hne hB hn hb =>
        obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hne
        simp [tr, isQuant, exs, ptys, paramPairs]
    · simp at hr
    · exact ih env v hE he M hw hc hV K hK φ hr
  | ite htc _ _ iha ihb =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    have hcM := (ev hO hty hS hPD hct htc env _ hE (eval_bool_ok hb)).2 M hw hc hV
    simp only [assumesW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ((hr | ⟨hred, hr⟩) | ⟨hred, hr⟩) | ⟨hra, hrb⟩
    · exact qHolds_of_aHolds <| holds_of_assumesW hO hty hS hPD hct htc env _ hE (eval_bool_ok hb) M hw hc hV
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
    rw [fevalA] at he
    simp only [assumesW] at hr
    exact q_assumed_and hE hw hc hV hK hO hty hS hPD hct es es' v hl hq ih he hr
  | @or es es' hl hq ih =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [fevalA] at he
    simp only [assumesW] at hr
    exact q_assumed_or hE hw hc hV hK hO hty hS hPD hct es es' v hl hq ih he hr
  | not _ ih =>
    intro env v hE he M hw hc hV K hK φ hr
    rw [fevalA] at he
    ok_split he
    rename_i b hb
    simp only [assumesW] at hr
    exact ih env _ hE (eval_bool_ok hb) M hw hc hV K hK φ hr

/-- The assumptions that the evaluation of an expression of the query goes through hold, where it
has a value, in the models where the calls and the variables agree, in a program without
refinements (`ProgPlain`), where its quantifiers agree. -/
theorem q_holds_of_assumes (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) (hpl : ProgPlain D P) (hct : ∀ m, CallTy G O P D S m)
    {Γ : List (Id × Ty)}
    {e e' : Expr} (h : QTy D S Γ e e') (env : Env) (v : Value) (hE : EnvTy D Γ env)
    (he : feval G O P n env e = .Ok v) (M : SmtModel) (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) (K : List (SmtTerm × Bool))
    (hK : KSound M K) (φ : SmtTerm) (hr : assumesW D S Γ (fun t => t) K φ e = true)
    (hRφ : qNoReal φ = true) :
    __smtx_model_eval M φ = SmtValue.Boolean true := by
  rcases q_assumes hO hty hS hPD (hct n) h env v hE he M hw (hc n) hV K hK φ hr with
    h | ⟨p, hp, rfl, hp', _⟩
  · exact h
  · exact ev_formula hO hty hS hPD hpl hct hp hRφ hE hp' hw hc hV

end Assumed

end Inox.Bridge
