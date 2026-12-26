/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.Joined.InterpReads
public import Inox.Joined.InterpFalse
import all Inox.Semantics

@[expose] public section

/-!
# Typings of a closure moved to another closure of another program

Of two programs that differ in their interpretations, a closure `f` of the first and a closure `f'`
of the second with the same results at the arguments of the erased types of their parameters (with
any answers) have their typings determined alike, at the types of the class: the definitions of the
typings of `f` and of `f'` read the same questions about the results and the arguments, which
`Oracle.DetC.interps` moves from the first program to the second (`Oracle.DetC.transfer_top`).

So a closure that Inox types in the first program has a closure with its results, such as one that
checks a property that its results have, typed in the second (`has_type_swap_fn`,
`has_type_swap_pi`), where the second closure is admitted.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The closures `f` of `P` and `f'` of `P'` have the same results at the arguments of the types
`Ts`, with any answers. -/
def AppAgree (O : Oracle) (A : Ask) (P P' : Program) (Ts : List Ty) (f f' : Value) : Prop :=
  ∀ (qa qa' : Question → Bool) vs r, TCVLA A P Ts vs →
    ((∃ n, apply_with O qa P true n f vs = .Ok r) ↔ ∃ n, apply_with O qa' P' true n f' vs = .Ok r)

/-- The results of `f` at the arguments of the types `Ts` are values of type-checked closures at `U`. -/
def AppTyped (O : Oracle) (A : Ask) (P : Program) (Ts : List Ty) (U : Ty) (f : Value) : Prop :=
  ∀ (qa : Question → Bool) vs n r, TCVLA A P Ts vs → apply_with O qa P true n f vs = .Ok r → TCVA A P U r

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {A : Ask}
  (hH : InterpsHyps O fs cs ss is is' eq ft A) (hTW : O.Answered)
include hH hTW

/-- A question of `P'` whose definition reads answers that agree with those of `P` as that of a
determined question of `P` does is determined alike. -/
theorem Oracle.DetC.swap_top {q q' : Question} {β : Bool} (h : O.DetC QEquiv.SQ q β)
    (htop : ∀ qa qa', Respecting QEquiv.SQ qa → Respecting QEquiv.SQ qa' →
      AgreeVia O QEquiv.SQ (Question.setProgram (.Program fs cs ss is' eq ft))
        (SClosure QEquiv.SQ (Asks O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A)) qa qa' →
      O.rhsWith qa q = O.rhsWith qa' q') :
    O.DetC QEquiv.SQ q' β :=
  Oracle.DetC.transfer_top QEquiv.sq_equivalence hTW.rhs_sq (fun _ _ => sq_setProgram _)
    (fun _ _ h hr => SClosure.closed QEquiv.sq_equivalence h hr)
    ((asks_readsAlike hH).closure hTW.rhs_sq (fun _ _ => sq_setProgram _)) h htop

theorem Oracle.DetC.swap_function_has_type {env : Env} {f f' : Value} {ts : List Ty} {t : Ty} {β : Bool}
    (hF : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t)
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_all (Intended.resolveA (env_types env) ts)) f f')
    (hapt : AppTyped O A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts))
      (erase (Intended.resolveT (env_types env) t)) f)
    (h : O.DetC QEquiv.SQ (.function_has_type (.Program fs cs ss is eq ft) env f ts t) β) :
    O.DetC QEquiv.SQ (.function_has_type (.Program fs cs ss is' eq ft) env f' ts t) β :=
  Oracle.DetC.swap_top hH hTW h fun qa qa' _ _ hag =>
    readsAlike_function_has_type' hH hag hF (hap qa qa') (hapt qa)

theorem Oracle.DetC.swap_function_terminates {env : Env} {f f' : Value} {ts : List Ty} {β : Bool}
    (hts : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts)
    (hE : tcbTys cs ss (erase_all (Intended.resolveA (env_types env) ts)) = true)
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_all (Intended.resolveA (env_types env) ts)) f f')
    (h : O.DetC QEquiv.SQ (.function_terminates (.Program fs cs ss is eq ft) env f ts) β) :
    O.DetC QEquiv.SQ (.function_terminates (.Program fs cs ss is' eq ft) env f' ts) β :=
  Oracle.DetC.swap_top hH hTW h fun qa qa' _ _ hag =>
    readsAlike_function_terminates' hH hag hts hE (hap qa qa')

theorem Oracle.DetC.swap_pi_has_type {env : Env} {f f' : Value} {ps : List Param} {t : Ty} {β : Bool}
    (hF : PiC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps t)
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_params (Intended.resolveP (env_types env) ps)) f f')
    (hapt : AppTyped O A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) ps))
      (erase (Intended.resolveT (env_types env) t)) f)
    (h : O.DetC QEquiv.SQ (.pi_has_type (.Program fs cs ss is eq ft) env f ps t) β) :
    O.DetC QEquiv.SQ (.pi_has_type (.Program fs cs ss is' eq ft) env f' ps t) β :=
  Oracle.DetC.swap_top hH hTW h fun qa qa' _ _ hag =>
    readsAlike_pi_has_type' hH hag hF (hap qa qa') (hapt qa)

theorem Oracle.DetC.swap_pi_terminates {env : Env} {f f' : Value} {ps : List Param} {β : Bool}
    (hps : ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ps)
    (hE : tcbTys cs ss (erase_params (Intended.resolveP (env_types env) ps)) = true)
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_params (Intended.resolveP (env_types env) ps)) f f')
    (h : O.DetC QEquiv.SQ (.pi_terminates (.Program fs cs ss is eq ft) env f ps) β) :
    O.DetC QEquiv.SQ (.pi_terminates (.Program fs cs ss is' eq ft) env f' ps) β :=
  Oracle.DetC.swap_top hH hTW h fun qa qa' _ _ hag =>
    readsAlike_pi_terminates' hH hag hps hE (hap qa qa')

theorem Oracle.DetC.swap_congruent {ps ps' : List Param} {b b' : Expr} {cenv cenv' : Env} {U : Ty} {β : Bool}
    (hE : cgTys ss (foSorts cs ss) (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) = true)
    (hU : foTy ss (foSorts cs ss) U = true)
    (hTs : TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env [] [])
      (erase_all (Intended.resolveA (env_types cenv) (param_types ps))))
    (hEt : tcbTys cs ss (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) = true)
    (hps : erase_all (Intended.resolveA (env_types cenv') (param_types ps')) =
      erase_all (Intended.resolveA (env_types cenv) (param_types ps)))
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_all (Intended.resolveA (env_types cenv) (param_types ps))) (.ClosureV ps b cenv) (.ClosureV ps' b' cenv'))
    (hapt : AppTyped O A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types cenv) (param_types ps)))
      U (.ClosureV ps b cenv))
    (h : O.DetC QEquiv.SQ (.congruent (.Program fs cs ss is eq ft) (.ClosureV ps b cenv)) β) :
    O.DetC QEquiv.SQ (.congruent (.Program fs cs ss is' eq ft) (.ClosureV ps' b' cenv')) β :=
  Oracle.DetC.swap_top hH hTW h fun qa qa' _ _ hag =>
    readsAlike_congruent' hH hag hE hU hTs hEt hps (hap qa qa') (hapt qa)

/-- **A closure with the results of a typed one, at a type of functions of the class.** A closure
`f'` of `P'` with the parameter types of a closure `f` that `P` types at a type of `TyC`, and its
results at the arguments of these types, is typed at it in `P'`, where `P'` admits it. -/
theorem has_type_swap_fn {env : Env} {ts : List Ty} {t : Ty} {ps ps' : List Param} {b b' : Expr}
    {cenv cenv' : Env}
    (hT : O.has_type (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) (.FunctionType ts t) = true)
    (hty : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env (.FunctionType ts t))
    (hps : erase_all (Intended.resolveA (env_types cenv') (param_types ps')) =
      erase_all (Intended.resolveA (env_types cenv) (param_types ps)))
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_all (Intended.resolveA (env_types env) ts)) (.ClosureV ps b cenv) (.ClosureV ps' b' cenv'))
    (hapt : AppTyped O A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts))
      (erase (Intended.resolveT (env_types env) t)) (.ClosureV ps b cenv))
    (hadm : admitted O (.Program fs cs ss is' eq ft) (O.resolve (env_types env) (.FunctionType ts t))
      (.ClosureV ps' b' cenv') = true) :
    O.has_type (.Program fs cs ss is' eq ft) env (.ClosureV ps' b' cenv') (.FunctionType ts t) = true := by
  have hO := hH.sound
  have hw := hTW.has_type hT
  rw [(hTW.so hO).has_type _ _ _ _ hw] at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨hsh, hfn⟩, ⟨hter, hcg⟩, -⟩ := hT
  rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at hsh
  obtain ⟨hF, ⟨hc1, hc2⟩, hcs⟩ : FnC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env ts t ∧
      CongTy (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA (env_types env) ts))
        (erase (Intended.resolveT (env_types env) t)) ∧
      TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env [] [])
        (erase_all (Intended.resolveA (env_types env) ts)) := by
    cases hty with
    | prim h => simp [primTyC] at h
    | fn hF hc hcs => exact ⟨hF, hc, hcs⟩
  have hF0 := hF
  obtain ⟨hts, -, hE, -, -⟩ := hF0
  have e1 := Oracle.DetC.swap_function_has_type hH hTW hF hap hapt
    (hTW.true_detC (.function_has_type (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) ts t)
      (by simp [Question.IsExt]) hfn)
  have e2 := Oracle.DetC.swap_function_terminates hH hTW hts hE hap
    (hTW.true_detC (.function_terminates (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) ts)
      (by simp [Question.IsExt]) hter)
  have e3 := Oracle.DetC.swap_congruent hH hTW (ps' := ps') (b' := b') (cenv' := cenv')
    (by rw [hsh]; exact hc1) hc2 (by rw [hsh]; exact hcs) (by rw [hsh]; exact hE) hps
    (by rw [hsh]; exact hap) (by rw [hsh]; exact hapt)
    (hTW.true_detC (.congruent (.Program fs cs ss is eq ft) (.ClosureV ps b cenv))
      (by simp [Question.IsExt]) hcg)
  refine hTW.detC (.has_type (.Program fs cs ss is' eq ft) env (.ClosureV ps' b' cenv') (.FunctionType ts t)) true
    (Oracle.DetC.closed ⟨O.DetC QEquiv.SQ, fun _ _ h => h,
      fun r r' γ γ' hr e e' => Oracle.DetC.classFun QEquiv.sq_equivalence hTW.rhs_sq e hr e', fun qa' _ he' => ?_⟩)
  simp only [Oracle.rhsWith, he' _ _ e1, he' _ _ e2, he' _ _ e3, hadm, Bool.and_true,
    decide_eq_true_eq]
  rw [Intended.soundRest_resolve_all_eq hO.toSoundRest, hps, hsh]

/-- **A closure with the results of a typed one, at a dependent type of functions of the class.** -/
theorem has_type_swap_pi {env : Env} {qs : List Param} {t : Ty} {ps ps' : List Param} {b b' : Expr}
    {cenv cenv' : Env}
    (hT : O.has_type (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) (.PiType qs t) = true)
    (hty : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env (.PiType qs t))
    (hps : erase_all (Intended.resolveA (env_types cenv') (param_types ps')) =
      erase_all (Intended.resolveA (env_types cenv) (param_types ps)))
    (hap : AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft)
      (erase_params (Intended.resolveP (env_types env) qs)) (.ClosureV ps b cenv) (.ClosureV ps' b' cenv'))
    (hapt : AppTyped O A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) qs))
      (erase (Intended.resolveT (env_types env) t)) (.ClosureV ps b cenv))
    (hadm : admitted O (.Program fs cs ss is' eq ft) (O.resolve (env_types env) (.PiType qs t))
      (.ClosureV ps' b' cenv') = true) :
    O.has_type (.Program fs cs ss is' eq ft) env (.ClosureV ps' b' cenv') (.PiType qs t) = true := by
  have hO := hH.sound
  have hw := hTW.has_type hT
  rw [(hTW.so hO).has_type _ _ _ _ hw] at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨hsh, hfn⟩, ⟨hter, hcg⟩, -⟩ := hT
  rw [Intended.soundRest_resolve_all_eq hO.toSoundRest, Intended.soundRest_resolve_params_eq hO.toSoundRest] at hsh
  obtain ⟨hF, ⟨hc1, hc2⟩, hcs⟩ : PiC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A env qs t ∧
      CongTy (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP (env_types env) qs))
        (erase (Intended.resolveT (env_types env) t)) ∧
      TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env [] [])
        (erase_params (Intended.resolveP (env_types env) qs)) := by
    cases hty with
    | prim h => simp [primTyC] at h
    | pi hF hc hcs => exact ⟨hF, hc, hcs⟩
  have hF0 := hF
  obtain ⟨hqs, -, hE, -, -⟩ := hF0
  have e1 := Oracle.DetC.swap_pi_has_type hH hTW hF hap hapt
    (hTW.true_detC (.pi_has_type (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) qs t)
      (by simp [Question.IsExt]) hfn)
  have e2 := Oracle.DetC.swap_pi_terminates hH hTW hqs hE hap
    (hTW.true_detC (.pi_terminates (.Program fs cs ss is eq ft) env (.ClosureV ps b cenv) qs)
      (by simp [Question.IsExt]) hter)
  have e3 := Oracle.DetC.swap_congruent hH hTW (ps' := ps') (b' := b') (cenv' := cenv')
    (by rw [hsh]; exact hc1) hc2 (by rw [hsh]; exact hcs)
    (by rw [hsh]; exact hE) hps
    (by rw [hsh]; exact hap) (by rw [hsh]; exact hapt)
    (hTW.true_detC (.congruent (.Program fs cs ss is eq ft) (.ClosureV ps b cenv))
      (by simp [Question.IsExt]) hcg)
  refine hTW.detC (.has_type (.Program fs cs ss is' eq ft) env (.ClosureV ps' b' cenv') (.PiType qs t)) true
    (Oracle.DetC.closed ⟨O.DetC QEquiv.SQ, fun _ _ h => h,
      fun r r' γ γ' hr e e' => Oracle.DetC.classFun QEquiv.sq_equivalence hTW.rhs_sq e hr e', fun qa' _ he' => ?_⟩)
  simp only [Oracle.rhsWith, he' _ _ e1, he' _ _ e2, he' _ _ e3, hadm, Bool.and_true,
    decide_eq_true_eq]
  rw [Intended.soundRest_resolve_all_eq hO.toSoundRest, Intended.soundRest_resolve_params_eq hO.toSoundRest, hps, hsh]

/-- **Typings across interpretations.** A value that `P` types at a type of the class, whose erasure
is of `tcvTy`, is typed at it in `P'`, where the tables that `P'` accepts agree with ones that `P` accepts. -/
theorem has_type_interps_agree {A' : Ask} [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)]
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT → ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is eq ft) GT')
    (hA' : ∀ T v, A' T v → A T v) {tenv : List TypeBinding} {vars : List Binding} {v : Value} {T : Ty}
    (hty : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv vars) T)
    (hT : tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv T)) = true)
    (h : O.has_type (.Program fs cs ss is eq ft) (.Env tenv vars) v T = true) :
    O.has_type (.Program fs cs ss is' eq ft) (.Env tenv vars) v T = true := by
  have hd := hTW.true_detC (.has_type (.Program fs cs ss is eq ft) (.Env tenv vars) v T)
    (by simp [Question.IsExt]) h
  by_cases hv : TCVA A (.Program fs cs ss is eq ft) (erase (Intended.resolveT tenv T)) v
  · exact hTW.detC _ _ (Oracle.DetC.interps hH hTW hd
      ⟨_, QEquiv.sq_equivalence.refl _, rfl, hty, hv⟩)
  · have hf := (bothFalse_has_type hH.sound hTW hGT' hA' (vars := vars) hT hv).1
    exact absurd (Oracle.DetC.classFun QEquiv.sq_equivalence hTW.rhs_sq hd
      (QEquiv.sq_equivalence.refl _) hf) (by simp)

/-- **Typings across interpretations.** A value that `P` types at a type of the class, whose erasure
is of `tcvTy`, is typed at it in `P'`. -/
theorem has_type_interps {A' : Ask} [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)]
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT → GTOk (.Program fs cs ss is eq ft) GT)
    (hA' : ∀ T v, A' T v → A T v) {tenv : List TypeBinding} {vars : List Binding} {v : Value} {T : Ty}
    (hty : TyC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv vars) T)
    (hT : tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv T)) = true)
    (h : O.has_type (.Program fs cs ss is eq ft) (.Env tenv vars) v T = true) :
    O.has_type (.Program fs cs ss is' eq ft) (.Env tenv vars) v T = true :=
  has_type_interps_agree hH hTW (fun GT h => ⟨GT, instAgree_refl GT, hGT' GT h⟩) hA' hty hT h

/-- A closure that `P` types at a type of functions has the same results in `P'` at the arguments of the
erased types of its parameters, its results are of type-checked closures, and `P'` admits it. -/
theorem appAgree_of_has_type_fn [AdmitsCaptured A O (.Program fs cs ss is eq ft)] {ts : List Ty} {U : Ty}
    {v : Value} (h : O.has_type (.Program fs cs ss is eq ft) (.Env [] []) v (.FunctionType ts U) = true) :
    AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) (erase_all (Intended.resolveA [] ts)) v v ∧
      AppTyped O A (.Program fs cs ss is eq ft) (erase_all (Intended.resolveA [] ts)) (erase (Intended.resolveT [] U)) v ∧
      admitted O (.Program fs cs ss is' eq ft) (O.resolve [] (.FunctionType ts U)) v = true := by
  have hO := hH.sound
  have hw := hTW.has_type h
  rw [(hTW.so hO).has_type _ _ _ _ hw] at h
  cases v with
  | ClosureV ps b cenv =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, -, hadm⟩ := h
    have htc := AdmitsCaptured.tcv (A := A) hO.toSoundRest hadm
    simp only [env_types] at htc hadm
    rw [Intended.soundRest_resolve_eq hO.toSoundRest, erase_resolve_fn] at htc
    exact ⟨fun qa qa' xs r hxs => hH.apply qa qa' _ _ _ xs r htc hxs,
      fun qa xs n r hxs hr => hH.apply_typed qa _ _ _ xs n r htc hxs hr, by rw [← hH.admitted]; exact hadm⟩
  | _ => simp at h

/-- `appAgree_of_has_type_fn` at a dependent type of functions. -/
theorem appAgree_of_has_type_pi [AdmitsCaptured A O (.Program fs cs ss is eq ft)] {qs : List Param} {U : Ty}
    {v : Value} (h : O.has_type (.Program fs cs ss is eq ft) (.Env [] []) v (.PiType qs U) = true) :
    AppAgree O A (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) (erase_params (Intended.resolveP [] qs)) v v ∧
      AppTyped O A (.Program fs cs ss is eq ft) (erase_params (Intended.resolveP [] qs)) (erase (Intended.resolveT [] U)) v ∧
      admitted O (.Program fs cs ss is' eq ft) (O.resolve [] (.PiType qs U)) v = true := by
  have hO := hH.sound
  have hw := hTW.has_type h
  rw [(hTW.so hO).has_type _ _ _ _ hw] at h
  cases v with
  | ClosureV ps b cenv =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, -, hadm⟩ := h
    have htc := AdmitsCaptured.tcv (A := A) hO.toSoundRest hadm
    simp only [env_types] at htc hadm
    rw [Intended.soundRest_resolve_eq hO.toSoundRest, erase_resolve_pi] at htc
    exact ⟨fun qa qa' xs r hxs => hH.apply qa qa' _ _ _ xs r htc hxs,
      fun qa xs n r hxs hr => hH.apply_typed qa _ _ _ xs n r htc hxs hr, by rw [← hH.admitted]; exact hadm⟩
  | _ => simp at h

end

end Inox.Joined
