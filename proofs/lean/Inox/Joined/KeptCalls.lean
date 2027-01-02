/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChainRuns
public import Inox.Joined.Contracts
public import Inox.Joined.ExtFo
public import Inox.Joined.FreeVars
public import Inox.Joined.Read
public import Inox.TypedTerms.Clauses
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
# Calls that have values by their contracts, where the classes go by results

Where functions are total, the contracts of the input say that its functions have values at arguments of the
types of their parameters (`InputRead.ContractsHold`), recursive functions too. Where the classes go by
results, the semantics gives the types of `toldTy` exactly to the values that are the same as themselves as
functions (`ResTold`). So a function whose parameters are of these types has a value at such arguments
(`InputRead.keepsCalls`, `keepsCalls_ok`), function values included. This also holds in any type environment
where the type arguments mention no type parameters (`closedErased`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.TypedTerms

/-- The type has no refinements and mentions no type parameters. -/
def closedErased (T : Ty) : Bool := Inox.Lowered.closedTy T && ebeq (erase T) T

theorem closedTys_mem : ∀ {ts : List Ty}, Inox.Lowered.closedTys ts = true → ∀ t ∈ ts, Inox.Lowered.closedTy t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [Inox.Lowered.closedTys, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact closedTys_mem h.2 u hu

theorem closed_list : ∀ (ts : List Ty), (∀ t ∈ ts, Inox.QEquiv.Closed t) →
    ∀ ta tb rho, pair_types ta tb rho ts ts = some []
  | [], _, _, _, _ => by simp [pair_types]
  | t :: ts, h, ta, tb, rho => by
    simp [pair_types, h t List.mem_cons_self ta tb rho,
      closed_list ts (fun a ha => h a (List.mem_cons_of_mem _ ha)) ta tb rho]

/-- A type without refinements that mentions no type parameters reads no variable, in any type environments. -/
theorem closed_erase_k : ∀ s : Nat, ∀ t : Ty, sizeOf t < s → Inox.Lowered.closedTy (erase t) = true →
    Inox.QEquiv.Closed (erase t) := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs hc ta tb rho
    have hall : ∀ ts : List Ty, sizeOf ts < s + 1 → Inox.Lowered.closedTys (erase_all ts) = true →
        ∀ t ∈ erase_all ts, Inox.QEquiv.Closed t := fun ts hts hc t ht => by
      obtain ⟨a, ha, rfl⟩ := Inox.QEquiv.mem_erase_all ht
      exact ih a (by have := List.sizeOf_lt_of_mem ha; omega) (closedTys_mem hc _ ht)
    have hpar : ∀ ps : List Param, sizeOf ps < s + 1 → Inox.Lowered.closedTys (erase_params ps) = true →
        ∀ t ∈ erase_params ps, Inox.QEquiv.Closed t := fun ps hps hc t ht => by
      obtain ⟨x, a, ha, rfl⟩ := Inox.QEquiv.mem_erase_params' ht
      exact ih a (by have := Inox.Equivalent.param_size ha; omega) (closedTys_mem hc _ ht)
    by_cases hr : ∃ x a p, t = .RefinementType x a p
    · obtain ⟨x, a, p, rfl⟩ := hr
      simp only [erase] at hc ⊢
      exact ih a (by simp at hs; omega) hc ta tb rho
    have hp : ∀ x, erase t ≠ .TypeParameter x := fun x h => by rw [h] at hc; simp [Inox.Lowered.closedTy] at hc
    rw [Inox.Equivalent.pair_type_shape hp (by cases he : erase t <;> first | rfl | exact absurd he (hp _))]
    cases t <;> (simp at hs)
    case RefinementType x a p => exact absurd ⟨_, _, _, rfl⟩ hr
    all_goals simp only [erase, Inox.Lowered.closedTy, Bool.and_eq_true] at hc
    all_goals simp only [erase, pair_shape]
    case TupleType ts => exact closed_list _ (hall ts (by omega) hc) _ _ _
    case SetType a => exact ih a (by omega) hc _ _ _
    case BagType a => exact ih a (by omega) hc _ _ _
    case MapType a b => simp [ih a (by omega) hc.1 ta tb rho, ih b (by omega) hc.2 ta tb rho]
    case FunctionType ts a =>
      simp [closed_list _ (hall ts (by omega) hc.1) ta tb rho, ih a (by omega) hc.2 ta tb rho]
    case ADTType n ts => simp [closed_list _ (hall ts (by omega) hc) ta tb rho, pairs_if]
    case «PiType» ps a =>
      simp [closed_list _ (hpar ps (by omega) hc.1) ta tb rho, ih a (by omega) hc.2 ta tb rho]
    case SigmaType ps a =>
      refine closed_list _ (fun t ht => ?_) _ _ _
      have h1 := closedTys_mem hc t ht
      rcases Inox.QEquiv.mem_append_types ht with h | h
      · obtain ⟨x, a, ha, rfl⟩ := Inox.QEquiv.mem_erase_params' h
        exact ih a (by have := Inox.Equivalent.param_size ha; omega) h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact ih a (by omega) h1
    all_goals simp [pairs_if]

theorem closed_of_closedErased {T : Ty} (h : closedErased T = true) : Inox.QEquiv.Closed T := by
  simp only [closedErased, Bool.and_eq_true] at h
  have he := ebeq_sound h.2
  rw [← he] at h ⊢
  exact closed_erase_k _ T (Nat.lt_succ_self _) (by simpa only [erase_erase] using h.1)

/-- An expression that has a value in an environment has one in those whose type bindings are the same. -/
theorem eval_tys {O : Oracle} {P P' : Program} (hS : O.Sound) (hTW : O.TypingWF P') (hO : EvalOk O P) {tys tys' : List TypeBinding}
    (hT : Inox.Equivalent.TEq tys tys') {vs : List Binding} {e : Expr} {n : Int} {v : Value}
    (hv : eval O P true n (.Env tys vs) e = .Ok v) : ∃ m v', eval O P true m (.Env tys' vs) e = .Ok v' := by
  have hc : Inox.Equivalent.EV (.ClosureV [] e (.Env tys vs)) (.ClosureV [] e (.Env tys' vs)) := by
    obtain ⟨xs, hx, hd⟩ := Inox.Equivalent.refl_expr hT Inox.Equivalent.Diag.nil (Expr.Lambda [] e)
    refine Inox.Equivalent.ev_closure (pairs := xs) (by have h := hx; unfold pair_expr at h; exact h) ?_
    rw [Inox.Equivalent.captures_iff]
    intro x y hm
    obtain rfl := hd x y hm
    rw [Inox.Equivalent.lookup_eq]
    cases h1 : lookup_var vs x with
    | Ok => simp [Inox.Equivalent.lk, Inox.Equivalent.eqv_refl]
    | Stuck => simp [Inox.Equivalent.lk]
    | OutOfFuel => exact absurd h1 (Inox.Equivalent.lookup_not_oof _ _)
  have h1 : apply O P true (max n 0 + 1) (.ClosureV [] e (.Env tys vs)) [] = .Ok v := by
    rw [apply.eq_def]
    simp only [param_ids, bind_all, append_env]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    exact eval_up hO (by omega) hv
  obtain ⟨v', h2, -⟩ := (apply_ev hS.toSoundRest hTW hc (Inox.Equivalent.values_refl' [])).ok h1
  rw [apply.eq_def] at h2
  simp only [param_ids, bind_all, append_env] at h2
  split at h2
  · cases h2
  · exact ⟨_, v', h2⟩

/-- The type of the expression `e`, whose free variables `Γ` types. -/
def tcEIn (R : InputRead) (σ Γ : List (Id × Ty)) (e : Expr) : Option Ty :=
  if (fvE e).all fun x => (ibVarTy Γ x).isSome then tcE R.ctors R.sorts (R.stepGt e) σ Γ e else none

/-- The checks of `postBody U` are of propositions, or of predicates whose values are Booleans, where the body
is of the type `V` and `ty` types expressions. -/
def postBools (ty : List (Id × Ty) → Expr → Option Ty) (Γ : List (Id × Ty)) (V : Option Ty) : Ty → Bool
  | .RefinementType y T q =>
    (Inox.Input.isProp q || boolOp q || (match V with
      | some V => (match ty ((y, V) :: Γ) q with
        | some .BooleanType => true
        | _ => false)
      | none => false)) && postBools ty Γ V T
  | _ => true

/-- The contract `d`, at the type arguments `θ`, is of parameters of the types `As`, of `toldTy`: its function
has a value at arguments that are the same as themselves as functions. -/
def contractKept [ByResults] (R : InputRead) (d : Contract) (θ As : List Ty) : Bool :=
  let σ := d.tparams.zip θ
  let Γ := (param_ids d.ps).zip As
  (match lookup_fun R.funs d.f with
    | .Ok (.FunDef _ tps ps _ _ b) => decide (tps = d.tparams) && decide (ps = param_ids d.ps) &&
        Inox.Lowered.exprEq 1000 b (postBody d.U d.body)
    | _ => false) &&
  decide (d.tparams.length = θ.length) && R.contractArgs θ &&
  (decide ((param_types d.ps).length = As.length) && ((param_types d.ps).zip As).all fun p =>
    toldTy ByResults.looses true true R.ctors R.sorts p.2 && sameClosed (bind_types d.tparams θ []) p.1 p.2) &&
  postBools (tcEIn R σ) Γ (tcEIn R σ Γ d.body) d.U

/-- The function `f`, at the type arguments `θ`, has a value at arguments of the types `As` that are the same as
themselves as functions, by its contract. -/
def InputRead.keepsCalls [ByResults] (R : InputRead) (f : Id) (θ As : List Ty) : Bool :=
  R.total && R.contracts.any fun d => decide (d.f = f) && contractKept R d θ As

variable {O : Oracle} {R : InputRead}

theorem tcEIn_ok (hO : O.Sound) (hG : ∀ e, GTSub R.program (R.stepGt e)) {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : tcEIn R σ Γ e = some T) {tys : List TypeBinding} (hag : TyAgree σ tys) {vs : List Binding}
    (hV : CtxW O R.program Γ vs) (hB : ∀ x, (ibVarTy Γ x).isSome = true → ∃ a, lookup_var vs x = .Ok a)
    {n : Int} {v : Value} (hv : eval O R.program true n (.Env tys vs) e = .Ok v) : TCW O R.program (erase T) v := by
  unfold tcEIn at h
  split at h
  swap
  · cases h
  next hc =>
  obtain ⟨GT, hGT, hA⟩ := hG e
  refine eval_with_tcv hO O.answer hGT (tcE_mono hA _ _ _ h) (tys := tys) (vs := vs) (n := n) hV (fun x hx => ?_) hag
    (by rwa [eval_with_answer])
  have hs := List.all_eq_true.mp hc x (fvE_sound _ hx)
  exact ⟨fun _ => hB x hs, fun _ => hs⟩

theorem postBools_ok (hO : O.Sound) (hG : ∀ e, GTSub R.program (R.stepGt e)) {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs : List Binding}
    (hV : CtxW O R.program Γ vs) (hB : ∀ x, (ibVarTy Γ x).isSome = true → ∃ a, lookup_var vs x = .Ok a)
    {V : Option Ty} {v : Value} (hv : ∀ T, V = some T → TCW O R.program (erase T) v) :
    ∀ U : Ty, postBools (tcEIn R σ) Γ V U = true → BoolPosts O R.program (.Env tys vs) v U := by
  intro U h
  fun_induction postBools (tcEIn R σ) Γ V U with
  | case1 y T q ih =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, ih h.2⟩
    rcases h.1 with (hp | hp) | hp
    · exact .inl hp
    · exact .inr fun _ _ hw => boolOp_val hp hw
    · refine .inr fun k w hw => ?_
      split at hp
      swap
      · cases hp
      next V' =>
      split at hp
      swap
      · cases hp
      next hq =>
      have := tcEIn_ok hO hG hq hag (vs := .Binding y v :: vs) (fun x T' a hx ha => ?_) (fun x hx => ?_) hw
      · cases this; rename_i hb
        cases w <;> simp [baseV] at hb
        exact ⟨_, rfl⟩
      · by_cases hxy : x = y
        · subst hxy
          simp only [ibVarTy, lookup_var, dite_true, ite_true, Option.some.injEq, Result.Ok.injEq] at hx ha
          subst hx; subst ha
          exact hv _ rfl
        · exact hV x T' a (by simpa [ibVarTy, hxy, Ne.symm hxy] using hx) (by simpa [lookup_var, hxy] using ha)
      · by_cases hxy : x = y
        · subst hxy; exact ⟨v, by simp [lookup_var]⟩
        · obtain ⟨a, ha⟩ := hB x (by simpa [ibVarTy, hxy, Ne.symm hxy] using hx)
          exact ⟨a, by simpa [lookup_var, hxy] using ha⟩
  | case2 U hU => cases U <;> first | trivial | exact absurd rfl (hU _ _ _)

theorem paramsTyped_told [ByResults] (hTW : O.Answered) (on : ByResults.on) (hT : ResTold O R.program)
    {tenv : List TypeBinding} : ∀ {ps : List Param} {As : List Ty} {xs : List Value} {bs : List Binding},
      ((param_types ps).zip As).all (fun p => toldTy ByResults.looses true true R.ctors R.sorts p.2 &&
        sameClosed tenv p.1 p.2) = true → (param_types ps).length = As.length →
      List.Forall₂ (fun T v => PerS O R.program T v v) As xs → ParamsTyped O R.program (.Env tenv bs) xs ps
  | [], [], _, _, _, _, .nil => trivial
  | [], _ :: _, _, _, _, h, _ => by simp [param_types] at h
  | .Param x T :: ps, [], _, _, _, h, _ => by simp [param_types] at h
  | .Param x T :: ps, A :: As, _ :: _, bs, h, hl, .cons hx hxs => by
    simp only [param_types, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, paramsTyped_told hTW on hT h.2 (by simpa [param_types] using hl) hxs⟩
    rw [has_type_sameClosed hTW h.1.2 bs []]
    exact (hT.1 A h.1.1 [] _).2 ⟨perT_tcv _ _ _ hx, fun _ => hx⟩

/-- **The functions of `InputRead.keepsCalls` have values** at arguments that are the same as themselves as
functions. -/
theorem keepsCalls_ok [ByResults] (hO : O.Sound) (hTW : O.TypingWF R.program) (on : ByResults.on)
    (hT : ResTold O R.program) (hC : R.ContractsHold O) (hG : ∀ e, GTSub R.program (R.stepGt e))
    {f : Id} {θ As : List Ty} (h : R.keepsCalls f θ As = true) {tys : List TypeBinding}
    (hθ : tys = [] ∨ θ.all closedErased = true) {xs : List Value}
    (hx : List.Forall₂ (fun T v => PerS O R.program T v v) As xs) :
    ∃ n r, call O R.program true n f θ tys xs = .Ok r := by
  simp only [InputRead.keepsCalls, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨htot, d, hd, rfl, h⟩ := h
  simp only [contractKept, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hf, hl⟩, ha⟩, hlp, hp⟩, hpost⟩ := h
  split at hf
  swap
  · cases hf
  next g tps ps pts rt b hlk =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨rfl, rfl⟩, hb⟩ := hf
  obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hb
  have hids : (param_ids d.ps).length = As.length := by
    rw [Inox.Typing.param_ids_length', ← hlp, Inox.QEquiv.param_types_length]
  have hlx := hx.length_eq
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hids.trans hlx)
  have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
  obtain ⟨hty, hval⟩ := hC d hd θ hl ha xs bs (paramsTyped_told hTW.toAnswered on hT hp hlp hx) hbs
  obtain ⟨n, r, hr⟩ := hval htot
  have hres := hty n r hr
  have hag : TyAgree (d.tparams.zip θ) (bind_types d.tparams θ []) := by
    refine tyAgree_zip_erase ?_
    have := tyAgree_bind tyAgree_nil d.tparams θ
    rwa [show erase_all (θ.map (esubst fun y => ([] : List (Id × Ty)).lookup y)) = erase_all θ from
      esubsts_nil θ] at this
  have heA : erase_all As = As := by
    have : ∀ A ∈ As, erase A = A := fun A hA => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      have hi' : i < (param_types d.ps).length := by omega
      have := List.all_eq_true.mp hp ((param_types d.ps)[i], As[i]) (by
        rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hi'], by simp⟩)
      exact toldTy_erase (P := R.program) (Bool.and_eq_true_iff.1 this).1
    clear hids hlx hbs hp hlp hpost hx
    induction As with
    | nil => rfl
    | cons A As ih =>
      rw [erase_all, this A List.mem_cons_self, ih fun B hB => this B (List.mem_cons_of_mem _ hB)]
  have hV : CtxW O R.program ((param_ids d.ps).zip As) bs := by
    have := ctxV_bind (A := .none O) (P := R.program) (ctxV_nil (vs := [])) (ids := param_ids d.ps) (Ts := As)
      (heA.symm ▸ TCVLA.weak (tcvl_iff_forall₂.2 (hx.imp fun _ _ h => perT_tcv _ _ _ h).flip)) hbs
    rwa [List.append_nil, hap] at this
  have hB : ∀ x, (ibVarTy ((param_ids d.ps).zip As) x).isSome = true → ∃ a, lookup_var bs x = .Ok a := fun x hx => by
    have := CtxBound.bind (Γ := []) (vs := []) (b := .Variable x) hids hbs fun x _ _ => by
      simp [ibVarTy, lookup_var]
    rw [List.append_nil, hap] at this
    exact (this x (by simp [occurs_free])).1 hx
  obtain ⟨m, hm⟩ := eval_postBody hO hTW.toAnswered hr (postBools_ok hO hG hag hV hB
    (fun T hT => tcEIn_ok hO hG hT hag hV hB hr) d.U hpost) hres
  have key : ∃ m r, eval O R.program true m (.Env (bind_types d.tparams θ tys) bs) (postBody d.U d.body) = .Ok r := by
    rcases hθ with rfl | hθ
    · exact ⟨m, r, hm⟩
    · exact eval_tys hO hTW (evalOk_of_sound hO) (Inox.Equivalent.TEq.bind d.tparams
        (closed_list θ (fun T hT => closed_of_closedErased (List.all_eq_true.mp hθ T hT)) [] tys [])) hm
  obtain ⟨m, r, hm⟩ := key
  refine ⟨max m 0 + 1, r, ?_⟩
  have hn : ¬ (max m 0 + 1 ≤ 0) := by omega
  simp only [call, InputRead.program, hn, hlk, hbs, dite_false]
  exact eval_up (evalOk_of_sound hO) (by omega) hm

end Inox.Joined
