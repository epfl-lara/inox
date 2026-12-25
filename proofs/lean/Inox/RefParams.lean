/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefColl
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The parameters of functions as the components of tuples

The arguments of a type of functions are the components of a tuple of the types of its parameters, and those of a
dependent type of functions are the components of a dependent tuple (`teleTy`), as the type of a parameter may mention
those before it. `TeleQ` says so of a type of tuples and of the question that typing functions asks of their
arguments, so that what `Inox/RefColl.lean` says of tuples applies to arguments (`ArgsEnc`).
-/

namespace Inox.Encoded
open Inox.Semantics

/-- The parameter `x` of the type `A` and those after it, as the ones before the last, and the type of the last. -/
def splitLast (x : Id) (A : Ty) : List Param → List Param × Ty
  | [] => ([], A)
  | .Param y B :: ps => (.Param x A :: (splitLast y B ps).1, (splitLast y B ps).2)

/-- The type of the tuples of arguments of the parameters. -/
def teleTy : List Param → Ty
  | [] => .TupleType []
  | .Param x A :: ps => .SigmaType (splitLast x A ps).1 (splitLast x A ps).2

theorem erase_splitLast : ∀ (x : Id) (A : Ty) (ps : List Param),
    append_types (erase_params (splitLast x A ps).1) [erase (splitLast x A ps).2] = erase A :: erase_params ps
  | _, _, [] => by simp only [splitLast, erase_params, append_types]
  | x, A, .Param y B :: ps => by
    simp only [splitLast, erase_params, append_types, erase_splitLast y B ps]

theorem erase_teleTy (ps : List Param) : erase (teleTy ps) = .TupleType (erase_params ps) := by
  cases ps with
  | nil => simp only [teleTy, erase, erase_all, erase_params]
  | cons p ps => cases p; simp only [teleTy, erase, erase_splitLast, erase_params]

/-- The question `q` of the values of tuples asks whether the tuples are of the type `T`, and is determined where this
is. -/
structure TeleQ (O : Oracle) (Q : Program) (T : Ty) (q : List Binding → List Value → Question) : Prop where
  iff : ∀ vars vs, O.has_type Q (.Env [] vars) (.TupleV vs) T = true ↔ O.answer (q vars vs) = true
  wfc : ∀ vars vs, O.WFC (.has_type Q (.Env [] vars) (.TupleV vs) T) → O.WFC (q vars vs)

section
variable {O : Oracle} (hO : O.Sound) (hT : O.Answered) {Q : Program}
include hO hT

theorem teleQ_tuple (ts : List Ty) : TeleQ O Q (.TupleType ts) (HaveQ Q ts) :=
  ⟨fun _ _ => tupleV_iff hO hT, fun _ _ h => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) h⟩

omit hO in
/-- Typing arguments of parameters is determined as typing the components of a dependent tuple is. -/
theorem pht_of_sigma : ∀ (ps : List Param) (x : Id) (A : Ty) (vars : List Binding) (vs : List Value) (β : Bool),
    O.DetC QEquiv.SQ (.sigma_has_type Q (.Env [] vars) vs (splitLast x A ps).1 (splitLast x A ps).2) β →
      O.DetC QEquiv.SQ (.params_have_types Q (.Env [] vars) vs (.Param x A :: ps)) β
  | [], x, A, vars, [], β, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, splitLast] at this
    subst this
    exact hT.step fun qa _ => by simp only [Oracle.rhsWith]
  | [], x, A, vars, [v], β, h => by
    obtain ⟨γ, d⟩ := hT.wfc_asked (r := .has_type Q (.Env [] vars) v A) (fun qa => by
      simp only [Oracle.rhsWith, splitLast]) ⟨β, h⟩
    have e : γ = β := by
      have := h.rhs hT.consistentC
      simp only [Oracle.rhsWith, splitLast] at this
      rw [← this]
      exact (hT.detC _ _ d).symm
    subst e
    have dn : O.DetC QEquiv.SQ (.params_have_types Q (env_bind (.Env [] vars) x v) [] []) true :=
      hT.step fun qa _ => by simp only [Oracle.rhsWith]
    exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d, hqa.2 _ _ dn, Bool.and_true]
  | [], x, A, vars, v :: w :: vs, β, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, splitLast] at this
    subst this
    have dn : O.DetC QEquiv.SQ (.params_have_types Q (env_bind (.Env [] vars) x v) (w :: vs) []) false :=
      hT.step fun qa _ => by simp only [Oracle.rhsWith]
    exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ dn, Bool.and_false]
  | .Param y B :: ps, x, A, vars, [], β, h => by
    have := h.rhs hT.consistentC
    simp only [Oracle.rhsWith, splitLast] at this
    subst this
    exact hT.step fun qa _ => by simp only [Oracle.rhsWith]
  | .Param y B :: ps, x, A, vars, v :: vs, β, h => by
    simp only [splitLast] at h
    cases β with
    | true =>
      have hd := h.rhs hT.doubtful_consistentC
      simp only [Oracle.rhsWith, Oracle.doubtful, env_bind, Bool.and_eq_true, decide_eq_true_eq] at hd
      have d2 := pht_of_sigma ps y B (.Binding x v :: vars) vs true (by classical exact of_decide_eq_true hd.2)
      exact hT.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ hd.1, hqa.2 _ _ d2, Bool.and_self]
    | false =>
      by_cases d1 : O.DetC QEquiv.SQ (.has_type Q (.Env [] vars) v A) false
      · exact hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d1, Bool.false_and]
      · have hd := h.rhs hT.consistentC_notFalse
        simp only [Oracle.rhsWith, d1, not_false_eq_true, decide_true, Bool.true_and, env_bind] at hd
        exact hT.params_cons_false_tail (pht_of_sigma ps y B (.Binding x v :: vars) vs false
          (by classical exact Classical.not_not.1 (of_decide_eq_false hd)))

omit hO hT in
theorem params_sigma_iff : ∀ (ps : List Param) (x : Id) (A : Ty) (env : Env) (vs : List Value),
    Inox.Lowered.SigmaTyped O Q env vs (splitLast x A ps).1 (splitLast x A ps).2 ↔
      Inox.Lowered.ParamsTyped O Q env vs (.Param x A :: ps)
  | [], x, A, env, [] => by simp [Inox.Lowered.SigmaTyped, Inox.Lowered.ParamsTyped]
  | [], x, A, env, [v] => by simp [splitLast, Inox.Lowered.SigmaTyped, Inox.Lowered.ParamsTyped]
  | [], x, A, env, v :: w :: vs => by simp [splitLast, Inox.Lowered.SigmaTyped, Inox.Lowered.ParamsTyped]
  | .Param y B :: ps, x, A, env, [] => by
    simp [Inox.Lowered.SigmaTyped, Inox.Lowered.ParamsTyped]
  | .Param y B :: ps, x, A, env, v :: vs => by
    simp only [splitLast, Inox.Lowered.SigmaTyped]
    rw [Inox.Lowered.ParamsTyped, params_sigma_iff ps y B (env_bind env x v) vs]

/-- The arguments of a dependent type of functions are the components of the dependent tuples of `teleTy`. -/
theorem teleQ_params (ps : List Param) : TeleQ O Q (teleTy ps) (ParamsQ Q ps) := by
  cases ps with
  | nil =>
    refine ⟨fun vars vs => ?_, fun vars vs _ => ?_⟩
    · constructor
      · intro h
        cases (nil_typed hO _ _ _).2.1 h
        exact hT.detC (.params_have_types Q (.Env [] vars) [] []) true (hT.step fun qa _ => by simp only [Oracle.rhsWith])
      · intro h
        cases vs with
        | nil => exact (nil_typed hO _ _ _).2.2 rfl
        | cons v vs =>
          have := (hT.det hO (q := .params_have_types Q (.Env [] vars) (v :: vs) []) h).rhs hT.consistentC
          simp only [Oracle.rhsWith, Bool.false_eq_true] at this
    · cases vs <;> exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
  | cons p ps =>
    cases p with
    | Param x A =>
    refine ⟨fun vars vs => ?_, fun vars vs h => ?_⟩
    · rw [teleTy, Inox.Lowered.has_type_sigma hO hT]
      constructor
      · rintro ⟨_, e, h⟩
        cases e
        exact (Inox.Lowered.params_have_types_iff hO hT).2 ((params_sigma_iff ps x A _ vs).1 h)
      · intro h
        exact ⟨vs, rfl, (params_sigma_iff ps x A _ vs).2 ((Inox.Lowered.params_have_types_iff hO hT).1 h)⟩
    · obtain ⟨β, d⟩ := hT.wfc_asked (r := .sigma_has_type Q (.Env [] vars) vs (splitLast x A ps).1 (splitLast x A ps).2)
        (fun qa => by simp only [Oracle.rhsWith, teleTy]) h
      exact ⟨β, pht_of_sigma hT ps x A vars vs β d⟩

/-- Parameters without refinements are as the types of the parameters of a type of functions. -/
theorem teleQ_plain {ps : List Param} (he : erase_params ps = param_types ps) :
    TeleQ O Q (.TupleType (param_types ps)) (ParamsQ Q ps) := by
  refine ⟨fun vars vs => (tupleV_iff hO hT).trans ⟨fun h => ?_, fun h => ?_⟩, fun vars vs h => ?_⟩
  · exact hT.detC _ _ (pht_of_have hO hT ps vars vars vs true he (hT.det hO (q := .have_types ..) h))
  · exact hT.detC _ _ (have_of_pht hO hT ps vars vars vs he (hT.det hO (q := .params_have_types ..) h))
  · obtain ⟨β, d⟩ := hT.wfc_asked (r := .have_types Q (.Env [] vars) vs (param_types ps))
      (fun qa => by simp only [Oracle.rhsWith]) h
    exact ⟨β, pht_of_have hO hT ps vars vars vs β he d⟩

/-- A function has its results at the types `As` where it does under any answers that agree with determination. -/
theorem fht_of_results {vars : List Binding} {f : Value} {As : List Ty} {u : Ty} (hets : erase_all As = As)
    (hdet : TypeDet O Q (.TupleType As))
    (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, O.have_types Q (.Env [] vars) vs As = true →
      apply_with O qa Q true n f vs = .Ok r → O.has_type Q (.Env [] vars) r (erase u) = true) :
    O.function_has_type Q (.Env [] []) f As (erase u) = true := by
  have het : erase (.TupleType As) = .TupleType As := by simp only [erase, hets]
  refine hT.detC (.function_has_type Q (.Env [] []) f As (erase u)) true (hT.step fun qa hqa => ?_)
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, Inox.Bridge.resolve_empty hO, hets, erase_erase]
  intro vs n r
  by_cases e : apply_with O qa Q true n f vs = .Ok r
  · have w : qa (.have_types Q (.Env [] []) vs As) = O.answer (.have_types Q (.Env [] []) vs As) :=
      wfc_answer hT hqa (hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hdet (.TupleV vs)))
    rw [w]
    cases tv : O.answer (.have_types Q (.Env [] []) vs As) with
    | false => simp
    | true =>
      have tv := (tupleV_iff hO hT).2 tv
      rw [has_type_vars hO hT het Q [] vars] at tv
      have t := h qa hqa vs n r ((tupleV_iff hO hT).1 tv) e
      rw [has_type_vars hO hT (erase_erase u) Q vars []] at t
      simp [e, hqa.2 _ _ (hT.det hO (q := .has_type ..) t)]
  · simp [e]

omit hO in
/-- A function terminates at the types `As` where it does under any answers that agree with determination. -/
theorem terminates_of_results {f : Value} {As : List Ty} (hdet : TypeDet O Q (.TupleType As))
    (h : Inox.AsmConverse.ftOf Q = .TotalFunctions → ∀ qa, O.ConsistentC qa → ∀ vs,
      O.have_types Q (.Env [] []) vs As = true → ∃ n r, apply_with O qa Q true n f vs = .Ok r) :
    O.function_terminates Q (.Env [] []) f As = true := by
  refine hT.detC (.function_terminates Q (.Env [] []) f As) true (hT.step fun qa hqa => ?_)
  have w := fun vs => wfc_answer hT hqa (hT.wfc_asked (r := .have_types Q (.Env [] []) vs As)
    (fun qa => by simp only [Oracle.rhsWith]) (hdet (.TupleV vs)))
  have h := fun hft => h hft qa hqa
  clear hdet
  obtain ⟨_, _, _, _, _, ft⟩ := Q
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs
    rw [w]
    cases tv : O.answer (.have_types _ (.Env [] []) vs As) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact h rfl vs tv

/-- Under any answers that agree with determination, a function has results where it has to have some. -/
theorem results_of_terminates (hft : Inox.AsmConverse.ftOf Q = .TotalFunctions) {vars : List Binding} {f : Value}
    {ts : List Ty} (h : O.function_terminates Q (.Env [] vars) f ts = true) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {vs : List Value} (tv : O.have_types Q (.Env [] vars) vs ts = true) :
    ∃ n r, apply_with O qa Q true n f vs = .Ok r := by
  have c := (hT.det hO (q := .function_terminates Q (.Env [] vars) f ts) h).rhs hqa
  have av := hqa.2 _ _ (hT.det_have_types hO tv)
  obtain ⟨_, _, _, _, _, ft⟩ := Q
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  rw [av] at c
  simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using c

/-- `results_of_terminates` for a dependent type of functions. -/
theorem results_of_pi_terminates (hft : Inox.AsmConverse.ftOf Q = .TotalFunctions) {vars : List Binding} {f : Value}
    {ps : List Param} (h : O.pi_terminates Q (.Env [] vars) f ps = true) {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {vs : List Value} (tv : O.params_have_types Q (.Env [] vars) vs ps = true) :
    ∃ n r, apply_with O qa Q true n f vs = .Ok r := by
  have c := (hT.det hO (q := .pi_terminates Q (.Env [] vars) f ps) h).rhs hqa
  have av := hqa.2 _ _ (hT.det hO (q := .params_have_types Q (.Env [] vars) vs ps) tv)
  obtain ⟨_, _, _, _, _, ft⟩ := Q
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  rw [av] at c
  simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using c

/-- The results of a function of a type of functions are typed without their refinements at arguments typed without
these. -/
theorem fht_erased {vars : List Binding} {f : Value} {ts : List Ty} {u : Ty}
    (hdet : TypeDet O Q (.TupleType (erase_all ts))) (h : O.function_has_type Q (.Env [] vars) f ts u = true) :
    O.function_has_type Q (.Env [] []) f (erase_all ts) (erase u) = true :=
  fht_of_results hO hT (erase_all_erase_all ts) hdet fun qa hqa vs n r tv e => by
    have := (Inox.Joined.fht_with hO hT h hqa e).1 (by
      simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO] using tv)
    simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this

/-- `fht_erased` for a dependent type of functions. -/
theorem pht_erased {vars : List Binding} {f : Value} {ps : List Param} {u : Ty}
    (hdet : TypeDet O Q (.TupleType (erase_params ps))) (h : O.pi_has_type Q (.Env [] vars) f ps u = true) :
    O.function_has_type Q (.Env [] []) f (erase_params ps) (erase u) = true :=
  fht_of_results hO hT (erase_all_erase_params ps) hdet fun qa hqa vs n r tv e => by
    obtain ⟨bs, hbs⟩ := bind_all_params ps vs (Inox.Typing.have_types_length hO vs _ tv)
    have := (Inox.Joined.pht_with hO hT h hqa hbs e).1 (by
      simpa only [env_types, env_vars, Inox.Bridge.resolve_params_empty hO] using tv)
    simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this

/-- A function of a dependent type whose parameters have no refinements, where the typing of these is determined, is of
the type of functions that erases it. -/
theorem pi_typed_erase {vars : List Binding} {f : Value} {ps : List Param} {u : Ty}
    (he : erase_params ps = param_types ps) (hdet : TypeDet O Q (.TupleType (erase_params ps)))
    (h : O.has_type Q (.Env [] vars) f (.PiType ps u) = true) :
    O.has_type Q (.Env [] []) f (.FunctionType (erase_params ps) (erase u)) = true := by
  have hets : erase_all (erase_params ps) = erase_params ps := erase_all_erase_params ps
  obtain ⟨h1, h2, h3, h4, h5⟩ := FnTyping.pi_parts hO hT h
  have t1 := pht_erased hO hT hdet h2
  have t2 : O.function_terminates Q (.Env [] []) f (erase_params ps) = true :=
    terminates_of_results hT hdet fun hft qa hqa vs tv =>
      results_of_pi_terminates hO hT hft h3 hqa (hT.detC _ _
        (pht_of_have hO hT ps vars [] vs true he (hT.det hO (q := .have_types ..) (he ▸ tv))))
  cases f with
  | ClosureV ps0 b e =>
    refine hT.detC (.has_type Q (.Env [] []) (.ClosureV ps0 b e) (.FunctionType (erase_params ps) (erase u))) true
      (hT.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, hqa.2 _ _ (hT.det hO (q := .function_has_type ..) t1),
      hqa.2 _ _ (hT.det hO (q := .function_terminates ..) t2),
      hqa.2 _ _ (hT.det hO (q := .congruent ..) h4), env_types, Inox.Bridge.resolve_empty hO,
      Inox.Bridge.resolve_all_empty hO, hets, Bool.and_true, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · classical refine decide_eq_true ?_
      simpa only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] using h1
    · rw [admitted_erase (u := .PiType ps u) (by simp only [erase, hets, erase_erase])]
      exact ⟨trivial, h5⟩
  | _ => exact h1.elim

end

end Inox.Encoded
