/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypingClass
public import Inox.Guarded
import all Inox.Semantics

@[expose] public section


/-!
# The typing of the values of functions

A function value that is typed has, on arguments of the types of its parameters, values of the type
of its result (`fht_with`, `pht_with`), with any answers that agree with determination: what the
definition of a determined question needs of these values is determined (`det_of_apply_with`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- A question that the definition of a question determined to hold needs to hold, at the values
that a function value has with answers that agree with determination, is determined to hold:
answering it otherwise changes none of these values. -/
theorem det_of_apply_with {O : Oracle} (hT : O.Answered) {P : Program}
    {q q' : Question} (hd : O.DetC QEquiv.SQ q true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {f : Value} {vs : List Value} {fuel : Int}
    {r : Value} (ha : apply_with O qa P true fuel f vs = .Ok r)
    (hne : ¬q'.IsAsm)
    (hk : ∀ qa' : Question → Bool, O.ConsistentC qa' → O.rhsWith qa' q = true →
      apply_with O qa' P true fuel f vs = .Ok r → qa' q' = true) : O.DetC QEquiv.SQ q' true :=
  hT.flip hd hqa fun qa' hqa' hag hrhs => hk qa' hqa' hrhs (by
    have hn : ∀ a, a.IsAsm → ¬QEquiv.SQ q' a := fun a ha h => hne ((sq_isAsm h).2 ha)
    rw [apply_with_congr' (qa' := qa) (fun _ =>
      ⟨fun P e p => hag _ (hn _ (by simp [Question.IsAsm])),
        fun P e p => hag _ (hn _ (by simp [Question.IsAsm]))⟩)]
    exact ha)

/-- `fht_erased` and `fht_typed` at the values of a function value with answers that agree with
determination. -/
theorem fht_with {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {env : Env}
    {f : Value} {Ts : List Ty} {U : Ty} (h : O.function_has_type P env f Ts U = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {vs : List Value} {fuel : Int} {r : Value}
    (ha : apply_with O qa P true fuel f vs = .Ok r) :
    (O.have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)) = true → O.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true) ∧
    (O.have_types P env vs Ts = true → O.has_type P env r U = true) := by
  have hd : O.DetC QEquiv.SQ (.function_has_type P env f Ts U) true := hTW.det hO h
  have inst : ∀ qa' : Question → Bool, O.rhsWith qa' (.function_has_type P env f Ts U) = true →
      apply_with O qa' P true fuel f vs = .Ok r →
      ((!qa' (.have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts)))) || qa' (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)))) &&
        ((!qa' (.have_types P env vs Ts)) || qa' (.has_type P env r U)) = true := by
    intro qa' hr ha'
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
    have := hr vs fuel r
    simpa [ha'] using this
  refine ⟨fun hv => hTW.detC (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_),
    fun hv => hTW.detC (.has_type P env r U) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_)⟩
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_types P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) Ts))) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.1
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_types P env vs Ts) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.2

/-- `pht_erased` and `pht_typed` at the values of a function value with answers that agree with
determination. -/
theorem pht_with {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {env : Env}
    {f : Value} {ps : List Param} {U : Ty} (h : O.pi_has_type P env f ps U = true)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) {vs : List Value} {fuel : Int} {r : Value}
    {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs)
    (ha : apply_with O qa P true fuel f vs = .Ok r) :
    (O.have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)) = true → O.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)) = true) ∧
    (O.params_have_types P env vs ps = true →
      O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U = true) := by
  have hd : O.DetC QEquiv.SQ (.pi_has_type P env f ps U) true := hTW.det hO h
  have inst : ∀ qa' : Question → Bool, O.rhsWith qa' (.pi_has_type P env f ps U) = true →
      apply_with O qa' P true fuel f vs = .Ok r →
      ((!qa' (.have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)))) || qa' (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U)))) &&
        ((!qa' (.params_have_types P env vs ps)) ||
          qa' (.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U)) = true := by
    intro qa' hr ha'
    simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
    have := hr vs fuel r bs
    simpa [ha', hbs] using this
  refine ⟨fun hv => hTW.detC (.has_type P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) U))) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_),
    fun hv => hTW.detC (.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r U) true
      (det_of_apply_with hTW hd hqa ha (by simp [Question.IsAsm]) fun qa' hqa' hr ha' => ?_)⟩
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .have_types P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps))) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.1
  · have := inst qa' hr ha'
    rw [hqa'.2 _ _ (hTW.det hO (q := .params_have_types P env vs ps) hv)] at this
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this.2

end Inox.Joined
