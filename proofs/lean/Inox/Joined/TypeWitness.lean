module

public import Inox.Joined.FnTyErase
public import Inox.Joined.TcvOfTyped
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
# Arguments where a function value is not of a type

A function value of the erasure of a type of function values that is not of the type itself has
arguments of the types of the parameters where the type fails: the application has no value, or
its value isn't of the type of the results. The solver names these arguments (`contract-domain`
typings), and the model that `certify` builds takes these ones.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

variable {O : Oracle}

/-- The arguments `vs` where the function value `f` fails to have results: `Q` is not true of the
value of the application, or there is none, under total functions only. -/
def FailsAt (O : Oracle) (P : Program) (f : Value) (vs : List Value) (Q : Value → Prop) : Prop :=
  (partialFns P = true → ∃ fuel r, apply O P true fuel f vs = .Ok r) ∧
    ∀ fuel r, apply O P true fuel f vs = .Ok r → ¬ Q r

/-- The applications of `v` to arguments that aren't determined not to be of the types `Ts` have values
in the evaluator of the proofs. -/
def AppsDet (O : Oracle) (P : Program) (v : Value) (Ts : List Ty) : Prop :=
  ∀ E vs, openAns O (.have_types P (.Env [] E) vs Ts) = true →
    ∃ n r, fapply noGraph O P n v vs = .Ok r

/-- Typed arguments are as many as the parameters, so the names of these bind them. -/
theorem bind_all_of_paramsTyped {P : Program} : ∀ {env : Env} {vs : List Value} {ps : List Param},
    ParamsTyped O P env vs ps → ∃ bs, bind_all (param_ids ps) vs = .Ok bs
  | _, [], [], _ => ⟨[], by simp [param_ids, bind_all]⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [ParamsTyped] at h
  | _, v :: vs, .Param x t :: ps, h => by
    obtain ⟨bs, hb⟩ := bind_all_of_paramsTyped h.2
    exact ⟨.Binding x v :: bs, by simp only [param_ids, bind_all, hb]⟩

section
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

/-- A function value of the erasure of `As → B` that is determined not to be of `As → B` has
arguments of the types `As` where the application has no value of the type `B`. -/
theorem fun_type_witness {P : Program} {E : List Binding} {f : Value} {As : List Ty} {B : Ty}
    (he : O.has_type P (.Env [] E) f (erase (.FunctionType As B)) = true)
    (hn : O.DetC QEquiv.SQ (.has_type P (.Env [] E) f (.FunctionType As B)) false) :
    ∃ vs, List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs As ∧
      FailsAt O P f vs fun r => O.has_type P (.Env [] E) r B = true := by
  simp only [erase] at he
  obtain ⟨ps, body, cenv, rfl, h1, h2, -, hc, h4⟩ := (has_type_fn hO hTW).mp he
  simp only [env_types, resolve_all_empty hO, erase_all_erase_all] at h1
  rw [show env_types (.Env [] E) = [] from rfl, resolve_empty hO, admitted_erase
    (u := .FunctionType As B) (by simp only [erase, erase_all_erase_all, erase_erase])] at h4
  have hr := hn.rhs hTW.consistentC_notFalse
  simp only [Oracle.rhsWith, env_types, resolve_all_empty hO, resolve_empty hO, h1, h4,
    decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_not] at hr
  rcases hr with hr | hr | hr
  · have hf := hr.rhs hTW.consistentC
    (rw [(hTW.so hO).function_has_type] at h2 <;> try twf)
    simp only [Oracle.rhsWith, decide_eq_true_eq, decide_eq_false_iff_not, not_forall] at h2 hf
    obtain ⟨vs, fuel, r, hx⟩ := hf
    have h := h2 vs fuel r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, erase_all_erase_all,
      erase_erase, apply_with_answer', Oracle.answer] at h hx
    by_cases ha : apply O P true fuel (.ClosureV ps body cenv) vs = .Ok r
    · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h hx
      by_cases hv : O.have_types P (.Env [] E) vs As = true
      · refine ⟨vs, (have_types_iff hO hTW).mp hv, fun _ => ⟨fuel, r, ha⟩, fun fuel' r' ha' hr' => hx (by
          rw [← Inox.Bridge.apply_ok_unique hO ha ha'] at hr'
          refine Bool.or_eq_true_iff.mpr (.inr ?_)
          rw [Bool.and_eq_true]
          exact ⟨h.1, Bool.or_eq_true_iff.mpr (.inr hr')⟩)⟩
      · exact absurd (Bool.or_eq_true_iff.mpr (.inr (by
          rw [Bool.and_eq_true]; exact ⟨h.1, by simp [hv]⟩))) hx
    · simp [ha] at hx
  · have hf := hr.rhs hTW.consistentC
    simp only [Oracle.rhsWith] at hf
    split at hf
    · cases hf
    · simp only [decide_eq_false_iff_not, not_forall] at hf
      obtain ⟨vs, hx⟩ := hf
      simp only [apply_with_answer', Oracle.answer, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, not_or, Bool.not_eq_false, not_exists] at hx
      exact ⟨vs, (have_types_iff hO hTW).mp hx.1, (fun h => by simp [partialFns] at h),
        fun fuel r ha => absurd ha (hx.2 fuel r)⟩
  · exact absurd (hc.symm.trans (hTW.detC _ _ hr)) (by simp)

/-- A function value of the erasure of the dependent type `qs → B` that is determined not to be of
`qs → B` has arguments of the types of `qs` where the application has no value of the type `B`,
where the names of `qs` are bound to the arguments. -/
theorem pi_type_witness {P : Program} {E : List Binding} {f : Value} {qs : List Param} {B : Ty}
    (he : O.has_type P (.Env [] E) f (erase (.PiType qs B)) = true)
    (hn : O.DetC QEquiv.SQ (.has_type P (.Env [] E) f (.PiType qs B)) false) :
    ∃ vs bs, ParamsTyped O P (.Env [] E) vs qs ∧ bind_all (param_ids qs) vs = .Ok bs ∧
      FailsAt O P f vs fun r => O.has_type P (.Env [] (append_env bs E)) r B = true := by
  simp only [erase] at he
  obtain ⟨ps, body, cenv, rfl, h1, h2, -, hc, h4⟩ := (has_type_fn hO hTW).mp he
  simp only [env_types, resolve_all_empty hO, erase_all_erase_params] at h1
  rw [show env_types (.Env [] E) = [] from rfl, resolve_empty hO, admitted_erase
    (u := .PiType qs B) (by simp only [erase, erase_all_erase_params, erase_erase])] at h4
  have hr := hn.rhs hTW.consistentC_notFalse
  simp only [Oracle.rhsWith, env_types, resolve_params_empty hO, resolve_empty hO, h1, h4,
    decide_true, Bool.true_and, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_not] at hr
  rcases hr with hr | hr | hr
  · have hf := hr.rhs hTW.consistentC
    (rw [(hTW.so hO).function_has_type] at h2 <;> try twf)
    simp only [Oracle.rhsWith, decide_eq_true_eq, decide_eq_false_iff_not, not_forall] at h2 hf
    obtain ⟨vs, fuel, r, bs, hx⟩ := hf
    have h := h2 vs fuel r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, resolve_params_empty hO,
      erase_all_erase_params, erase_erase, apply_with_answer', Oracle.answer] at h hx
    by_cases ha : bind_all (param_ids qs) vs = .Ok bs ∧
        apply O P true fuel (.ClosureV ps body cenv) vs = .Ok r
    · simp only [ha.1, ha.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h hx
      by_cases hv : O.params_have_types P (.Env [] E) vs qs = true
      · refine ⟨vs, bs, (params_have_types_iff hO hTW).mp hv, ha.1,
          fun _ => ⟨fuel, r, ha.2⟩, fun fuel' r' ha' hr' => hx (by
          rw [← Inox.Bridge.apply_ok_unique hO ha.2 ha'] at hr'
          refine Bool.or_eq_true_iff.mpr (.inr ?_)
          rw [Bool.and_eq_true]
          exact ⟨h, Bool.or_eq_true_iff.mpr (.inr hr')⟩)⟩
      · exact absurd (Bool.or_eq_true_iff.mpr (.inr (by
          rw [Bool.and_eq_true]; exact ⟨h, by simp [hv]⟩))) hx
    · refine absurd (Bool.or_eq_true_iff.mpr (.inl ?_)) hx
      rw [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      simpa only [apply_with_answer', not_and_or] using ha
  · have hf := hr.rhs hTW.consistentC
    simp only [Oracle.rhsWith] at hf
    split at hf
    · cases hf
    · simp only [decide_eq_false_iff_not, not_forall] at hf
      obtain ⟨vs, hx⟩ := hf
      simp only [apply_with_answer', Oracle.answer, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, not_or, Bool.not_eq_false, not_exists] at hx
      have hp := (params_have_types_iff hO hTW).mp hx.1
      obtain ⟨bs, hb⟩ := bind_all_of_paramsTyped hp
      exact ⟨vs, bs, hp, hb, (fun h => by simp [partialFns] at h), fun fuel r ha => absurd ha (hx.2 fuel r)⟩
  · exact absurd (hc.symm.trans (hTW.detC _ _ hr)) (by simp)

end

end Inox.Joined
