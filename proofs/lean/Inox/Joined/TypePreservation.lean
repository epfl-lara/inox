/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTREval
import Inox.Joined.Admissible
import Inox.QEquiv
import Inox.MonoWith

/-!
# Evaluation with any answers keeps types

A body that type checks (`tcE`) in environments whose variables have related values (`TEnv`)
eventually has related values (`TR`) in both (`tr_congr`), for every oracle that gives its
functions that aren't questions as the semantics defines them (`Oracle.SoundRest`) and whose calls
are monotone in the fuel (`CallMono`). Evaluation
with the answers `qa` is evaluation with the oracle of these answers (`QEquiv.eval_with_eq`),
which is such an oracle whatever the answers are (`Oracle.soundRest_withAnswers`,
`callMono_withAnswers`): evaluation reads them only at the assumptions of propositions, which
evaluate their body or have no value.

So, with any answers, at every type:

* a body that type checks, in an environment whose variables have values of their types, has,
  where it has a value, a value of its type, related to itself by `TR` (`eval_with_tr`, and
  `eval_with_type_of` for the type check of `semantics.md`, `type_of`, with instances whose
  bodies type check, `instances_ok`);
* a function value of a function type applied to arguments of the types of its parameters has
  values of the type of its result (`apply_with_tr`), and so has a closure whose body type checks
  (`apply_with_type_of`), in particular with all the answers that agree with determination
  (`resAll_type_of`).

The answers need not be consistent. The values related to themselves are of the shape of their type
(`tr_valTy`), which doesn't read the oracle, so that the values of such a closure with all the
answers that agree with determination are of the shape of its type (`resAll_valTy`), and integers
or Booleans at the integer or Boolean type (`resAll_ofTy`).
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Values of type-checked closures, whatever the oracle -/

section
variable {O O' : Oracle} {P : Program}

mutual
/-- `TCV` doesn't read the oracle. -/
theorem tcv_oracle : ∀ {T : Ty} {v : Value}, TCV O P T v → TCV O' P T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_oracle h)
  | _, _, .adt hF h => .adt hF (tcvl_oracle h)
  | _, _, .prop Γ hfv hval => .prop Γ hfv fun x T a hx ha => tcv_oracle (hval x T a hx ha)
  | _, _, .set h => .set (tcve_oracle h)
  | _, _, .bag h => .bag (tcvb_oracle h)
  | _, _, .map h hd => .map (tcvm_oracle h) (tcv_oracle hd)
  | _, _, .refine h => .refine (tcv_oracle h)
  | _, _, .clo GT hGT σ Γ hb hval => .clo GT hGT σ Γ hb fun x T a hx ha => tcv_oracle (hval x T a hx ha)
theorem tcvl_oracle : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → TCVL O' P Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcvl_oracle t)
theorem tcve_oracle : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → TCVE O' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcve_oracle t)
theorem tcvb_oracle : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs → TCVB O' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_oracle h) (tcvb_oracle t)
theorem tcvm_oracle : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → TCVM O' P K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_oracle h) (tcv_oracle hv) (tcvm_oracle t)
end

/-- Variables of `Γ` with values of `TCV` at their erased types relate their environment to
itself. -/
theorem tenv_of_tcv {Γ : List (Id × Ty)} {vs : List Binding}
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
    TEnv O' P Γ vs vs :=
  ⟨fun _ _ _ _ ha => by simp [ha],
    fun x T a a' hx ha ha' => by
      rw [ha] at ha'; cases ha'; exact tcv_tr (tcv_oracle (h x T a hx ha)),
    fun _ _ _ h => h⟩

end

/-! ## Evaluation with any answers -/

section
variable {O : Oracle} {P : Program}

/-- The calls of the oracle of any answers are monotone in the fuel, where those of the oracle are:
they are its calls with these answers. -/
theorem callMono_withAnswers (hO : O.Sound) (qa : Question → Bool) :
    CallMono (O.withAnswers qa) P := fun g _ _ hnm f tps tenv vs => by
  rw [← Inox.QEquiv.call_with_eq]
  exact Inox.BridgeWith.call_mono_all hO hnm f tps tenv vs

/-- A body that type checks, in an environment whose variables have values of their types (related
to themselves), has with any answers, where it has a value, a value of its type: related to itself
by `TR`, of the oracle of these answers. -/
theorem eval_with_tr (hO : O.Sound) (qa : Question → Bool)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) {tys : List TypeBinding}
    {vs : List Binding} (hE : TEnv (O.withAnswers qa) P Γ vs vs) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) :
    TR (O.withAnswers qa) P (erase T) v v := by
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest qa
  have hv' := hv
  rw [Inox.QEquiv.eval_with_eq] at hv'
  obtain ⟨N, w, hvw, hN⟩ := tr_congr hS (callMono_withAnswers hO qa) n GT hGT σ Γ e T tys vs vs hT hE v hv'
  have h1 : eval (O.withAnswers qa) P true (max N n) (.Env tys vs) e = .Ok w :=
    hN (max N n) (Int.le_max_left _ _)
  rw [← Inox.QEquiv.eval_with_eq] at h1
  have h2 := (Inox.BridgeWith.eval_mono_all hO (Int.le_max_right N n) e (.Env tys vs)).ok hv
  rw [h1] at h2
  cases h2
  exact hvw

/-- A function value of a function type, applied with any answers to arguments of the types of its
parameters, has values of the type of its result. -/
theorem apply_with_tr (hO : O.Sound) (qa : Question → Bool) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TR (O.withAnswers qa) P (.FunctionType Ts U) f f) {xs : List Value}
    (hxs : TRL (O.withAnswers qa) P Ts xs xs) {n : Int} {r : Value}
    (hr : apply_with O qa P true n f xs = .Ok r) :
    TR (O.withAnswers qa) P U r r := by
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest qa
  have hr' := hr
  rw [Inox.QEquiv.apply_with_eq] at hr'
  obtain ⟨N, w, hrw, hN⟩ := tr_apply (fun _ => tr_congr hS (callMono_withAnswers hO qa) (n - 1)) hf hxs r hr'
  have h1 : apply (O.withAnswers qa) P true (max N n) f xs = .Ok w :=
    hN (max N n) (Int.le_max_left _ _)
  rw [← Inox.QEquiv.apply_with_eq] at h1
  have hw := Inox.BridgeWith.apply_ok_unique hO hr h1
  subst hw
  exact hrw

/-- `eval_with_tr` for the type check of `semantics.md`, with instances whose bodies type check, in
an environment whose variables have values that the semantics admits at their types (`TCV`, see
`tcv_of_admissible`). -/
theorem eval_with_type_of (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {e : Expr} {U : Ty} (hU : type_of P gt sub ctx e = some U)
    {tys : List TypeBinding} {vs : List Binding}
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    (qa : Question → Bool) {n : Int} {v : Value}
    (hv : eval_with O qa P true n (.Env tys vs) e = .Ok v) :
    TR (O.withAnswers qa) P (erase U) v v := by
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  rw [type_of_eq fs cs ss is eqs x gt _ e (Nat.lt_succ_self _)] at hU
  exact eval_with_tr hO qa (gtOk_of_instances_ok hgt) hU
    (tenv_of_tcv fun z T a hz ha => hE z T a (by rw [ctx_type_eq]; exact hz) ha) hv

/-- A closure whose body type checks at `U` (`type_of`, at the types `ts` of its parameters, as
`value_type` types closures), with instances whose bodies type check, whose variables have values
that the semantics admits at their types, applied with any answers to arguments of the erased
types of its parameters, has values of `U`. -/
theorem apply_with_type_of (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding}
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs)
    (qa : Question → Bool) {n : Int} {r : Value}
    (hr : apply_with O qa P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r) :
    TR (O.withAnswers qa) P (erase U) r r := by
  obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
  rw [type_of_eq fs cs ss is eqs x gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip] at hU
  rw [apply_with] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    have hE0 : TEnv (O.withAnswers qa) _ (ctxL ctx) vs vs :=
      tenv_of_tcv fun z T a hz ha => hE z T a (by rw [ctx_type_eq]; exact hz) ha
    obtain ⟨bs', hbs', hE1⟩ := tenv_bind hE0 (tcvl_tr (tcvl_oracle hxs)) hbs
    rw [hbs] at hbs'
    cases hbs'
    exact eval_with_tr hO qa (gtOk_of_instances_ok hgt) hU hE1 hr
  · cases hr
  · cases hr

/-- `apply_with_type_of`, with all the answers that agree with determination. -/
theorem resAll_type_of (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding}
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs) {C : Value → Prop}
    (hC : ∀ qa r, TR (O.withAnswers qa) P (erase U) r r → C r) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs C :=
  fun qa _ _ r hr => hC qa r (apply_with_type_of hO hgt hU hE hxs qa hr)

end

/-! ## Results of the shape of their types -/

section
variable {O : Oracle} {P : Program}

/-- `resAll_type_of` at every type: the values of the closure, with all the answers that agree with
determination, are of the shape of `U` (`valTy`, which doesn't read the oracle). -/
theorem resAll_valTy (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some U)
    {tys : List TypeBinding} {vs : List Binding}
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs fun r => valTy (pCs P) (pSs P) (erase U) r = true :=
  resAll_type_of hO hgt hU hE hxs fun _ _ h => tr_valTy h

/-- A value related to itself at the integer or the Boolean type is a value of that type. -/
theorem ofTy_of_tr {T : Ty} (hT : intOrBool T = true) {v : Value} (h : TR O P T v v)
    (cs : List Constructor) (ss : List ADTSort) : Inox.Simplified.OfTy cs ss T v := by
  cases T <;> simp [intOrBool] at hT <;> cases h with
  | base h =>
    cases v <;> simp [baseV] at h
    constructor

/-- `resAll_type_of` where the type of the body is the integer or the Boolean type, up to its
refinements: the values of the closure are integers or Booleans of that type. -/
theorem resAll_ofTy (hO : O.Sound) {gt : List Instance} (hgt : instances_ok P gt gt = true)
    {sub ctx : List Param} {ps : List Param} {ts : List Ty} {b : Expr} {U : Ty}
    (hU : type_of P gt sub (append_params (zip_params (param_ids ps) ts) ctx) b = some (erase U))
    (hIB : intOrBool (baseTy U) = true) {tys : List TypeBinding} {vs : List Binding}
    (hE : ∀ x T a, ctx_type ctx x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a)
    {xs : List Value} (hxs : TCVL O P (erase_all ts) xs) (cs : List Constructor)
    (ss : List ADTSort) :
    ResAll O P (.ClosureV ps b (.Env tys vs)) xs (Inox.Simplified.OfTy cs ss (baseTy U)) := by
  have hB : erase (erase U) = baseTy U := by
    rw [erase_erase, erase_baseTy]
    revert hIB
    cases baseTy U <;> simp [intOrBool, erase]
  refine resAll_type_of hO hgt hU hE hxs fun _ r h => ?_
  rw [hB] at h
  exact ofTy_of_tr hIB h cs ss

end

end Inox.Joined
