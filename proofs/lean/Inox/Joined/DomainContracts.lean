/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.OpenTyping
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
# Contracts in the parameters of functions only

A function value of the erased type is of a function type whose contracts are all in the types of
its parameters, at any depth (`FreeTy`, `typed_of_free`): they only take arguments away from those
at which the type speaks of its results. Inox assumes the refinement of the result of a function
without a guard for an argument of such a type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered Inox.Local

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program}

mutual
/-- The types whose contracts are all in the types of parameters of functions: in the components of
tuples and in the results of functions there are only such types. -/
def FreeTy (total : Bool) : Ty → Prop
  | .RefinementType _ _ _ => False
  | .TupleType Ts => FreeTys total Ts
  | .FunctionType As U => domOks total As ∧ FreeTy total U
  | .PiType ps U => domOkP total ps ∧ FreeTy total U
  | .SigmaType ps U => FreeTyP total ps ∧ FreeTy total U
  | T => erase T = T
/-- `FreeTy` of each type. -/
def FreeTys (total : Bool) : List Ty → Prop
  | [] => True
  | T :: Ts => FreeTy total T ∧ FreeTys total Ts
/-- `FreeTy` of the type of each parameter. -/
def FreeTyP (total : Bool) : List Param → Prop
  | [] => True
  | .Param _ T :: ps => FreeTy total T ∧ FreeTyP total ps
end

/-- The values of type-checked closures of a function type are closures. -/
theorem closure_of_tcv {As : List Ty} {U : Ty} {v : Value} (h : TCV O P (.FunctionType As U) v) :
    ∃ ps b e, v = .ClosureV ps b e := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact ⟨_, _, _, rfl⟩

/-- Typings at erased types don't depend on the environment. -/
theorem types_erased_env (hTW : O.TypingWF P) {E1 E2 : List Binding} :
    ∀ {vs : List Value} {Ts : List Ty}, erase_all Ts = Ts →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E1) v T = true) vs Ts →
        List.Forall₂ (fun v T => O.has_type P (.Env [] E2) v T = true) vs Ts
  | _, _, _, .nil => .nil
  | _, _, he, .cons h hs => by
    simp only [erase_all, List.cons.injEq] at he
    exact .cons ((hTW.respecting _ _ (sq_erased he.1 E1 E2 _)).symm.trans h)
      (types_erased_env hTW he.2 hs)

/-- The value `v` is a congruent closure of parameters of the erased types `As` that is admitted at the
function type of the result `U`. -/
def AdmittedFn (O : Oracle) (P : Program) (As : List Ty) (U : Ty) (v : Value) : Prop :=
  ∃ qs b cenv, v = .ClosureV qs b cenv ∧
    erase_all (O.resolve_all (env_types cenv) (param_types qs)) = As ∧ O.congruent P v = true ∧
    admitted O P (.FunctionType As U) v = true

section Main
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

theorem admittedFn_of_tcv {As : List Ty} {U : Ty} {v : Value}
    (h : TCV O P (.FunctionType As U) v) (hcg : O.congruent P v = true) (hN : O.AdmitNeed P v) :
    AdmittedFn O P As U v := by
  have he : erase (.FunctionType As U) = .FunctionType As U := by
    cases h with
    | base h => simp [baseV] at h
    | clo => simp only [erase, erase_all_erase_all, erase_erase]
  obtain ⟨qs, b, cenv, rfl⟩ := closure_of_tcv h
  refine ⟨qs, b, cenv, rfl, tcv_params hO.toSoundRest h, hcg, ?_⟩
  rw [hTW.admitted _ _ _ _ hN]
  exact admissible_of_tcv hO.toSoundRest (by rwa [he])

theorem admittedFn_of_typed {As : List Ty} {U : Ty} {v : Value} {E : List Binding}
    (h : O.has_type P (.Env [] E) v (.FunctionType (erase_all As) (erase U)) = true) :
    AdmittedFn O P (erase_all As) (erase U) v := by
  obtain ⟨qs, b, cenv, rfl, hq, -, -, hcg, hadm⟩ := (has_type_fn hO hTW).mp h
  simp only [env_types, resolve_all_empty hO, resolve_empty hO, erase_all_erase_all] at hq hadm
  exact ⟨qs, b, cenv, rfl, hq, hcg, hadm⟩

/-- A closure of a function type is one whose results are of the types that its arguments ask for,
and that terminates where functions are total. -/
theorem fn_intro {As : List Ty} {U : Ty} {v : Value} {E : List Binding}
    (hv : AdmittedFn O P (erase_all As) (erase U) v)
    (h1 : ∀ qa, O.ConsistentC qa → ∀ vs n r,
      openAns O (.have_types P (.Env [] E) vs (erase_all As)) = true →
        apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E) r (erase U) = true)
    (h2 : ∀ qa, O.ConsistentC qa → ∀ vs n r, openAns O (.have_types P (.Env [] E) vs As) = true →
      apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E) r U = true)
    (h3 : totalFns P = true → ∀ qa, O.ConsistentC qa → ∀ vs,
      openAns O (.have_types P (.Env [] E) vs As) = true →
        ∃ n r, apply_with O qa P true n v vs = .Ok r) :
    O.has_type P (.Env [] E) v (.FunctionType As U) = true := by
  obtain ⟨qs, b, cenv, rfl, hq, hcg, hadm⟩ := hv
  refine (has_type_fn hO hTW).mpr ⟨qs, b, cenv, rfl, ?_, ?_, ?_, hcg, ?_⟩
  · simpa only [env_types, resolve_all_empty hO] using hq
  · refine hTW.detC (.function_has_type P (.Env [] E) (.ClosureV qs b cenv) As U) true
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs n r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO]
    by_cases ha : apply_with O qa P true n (.ClosureV qs b cenv) vs = .Ok r
    · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · cases hvs : qa (.have_types P (.Env [] E) vs (erase_all As))
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h1 qa hqa vs n r (openAns_of hqa hvs) ha)))
      · cases hvs : qa (.have_types P (.Env [] E) vs As)
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h2 qa hqa vs n r (openAns_of hqa hvs) ha)))
    · simp [ha]
  · refine hTW.detC (.function_terminates P (.Env [] E) (.ClosureV qs b cenv) As) true
      (hTW.step fun qa hqa => ?_)
    have key := fun hP vs (hvs : qa (.have_types P (.Env [] E) vs As) = true) =>
      h3 hP qa hqa vs (openAns_of hqa hvs)
    obtain ⟨_, _, _, _, _, ft⟩ := P
    cases ft with
    | PartialFunctions => simp only [Oracle.rhsWith]
    | TotalFunctions =>
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      cases hvs : qa (.have_types _ (.Env [] E) vs As)
      · exact .inl rfl
      · exact .inr (key rfl vs hvs)
  · simp only [env_types, resolve_empty hO]
    rw [admitted_erase (show erase (.FunctionType As U) =
      erase (.FunctionType (erase_all As) (erase U)) by
        simp only [erase, erase_all_erase_all, erase_erase])]
    exact hadm

/-- `fn_intro` for a dependent function type. -/
theorem pi_intro {ps : List Param} {U : Ty} {v : Value} {E : List Binding}
    (hv : AdmittedFn O P (erase_params ps) (erase U) v)
    (h1 : ∀ qa, O.ConsistentC qa → ∀ vs n r bs, bind_all (param_ids ps) vs = .Ok bs →
      openAns O (.have_types P (.Env [] E) vs (erase_params ps)) = true →
        apply_with O qa P true n v vs = .Ok r → O.has_type P (.Env [] E) r (erase U) = true)
    (h2 : ∀ qa, O.ConsistentC qa → ∀ vs n r bs, bind_all (param_ids ps) vs = .Ok bs →
      openAns O (.params_have_types P (.Env [] E) vs ps) = true →
        apply_with O qa P true n v vs = .Ok r →
          O.has_type P (.Env [] (append_env bs E)) r U = true)
    (h3 : totalFns P = true → ∀ qa, O.ConsistentC qa → ∀ vs,
      openAns O (.params_have_types P (.Env [] E) vs ps) = true →
        ∃ n r, apply_with O qa P true n v vs = .Ok r) :
    O.has_type P (.Env [] E) v (.PiType ps U) = true := by
  obtain ⟨qs, b, cenv, rfl, hq, hcg, hadm⟩ := hv
  refine (has_type_pi hO hTW).mpr ⟨qs, b, cenv, rfl, ?_, ?_, ?_, hcg, ?_⟩
  · simpa only [env_types, resolve_params_empty hO] using hq
  · refine hTW.detC (.pi_has_type P (.Env [] E) (.ClosureV qs b cenv) ps U) true
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs n r bs
    simp only [env_types, env_vars, resolve_params_empty hO, resolve_empty hO]
    by_cases hbs : bind_all (param_ids ps) vs = .Ok bs
    swap; · simp [hbs]
    by_cases ha : apply_with O qa P true n (.ClosureV qs b cenv) vs = .Ok r
    · simp only [hbs, ha, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      constructor
      · cases hvs : qa (.have_types P (.Env [] E) vs (erase_params ps))
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h1 qa hqa vs n r bs hbs (openAns_of hqa hvs) ha)))
      · cases hvs : qa (.params_have_types P (.Env [] E) vs ps)
        · exact .inl rfl
        · exact .inr (hqa.2 _ _ (hTW.det hO (q := .has_type _ _ _ _)
            (h2 qa hqa vs n r bs hbs (openAns_of hqa hvs) ha)))
    · simp [ha]
  · refine hTW.detC (.pi_terminates P (.Env [] E) (.ClosureV qs b cenv) ps) true
      (hTW.step fun qa hqa => ?_)
    have key := fun hP vs (hvs : qa (.params_have_types P (.Env [] E) vs ps) = true) =>
      h3 hP qa hqa vs (openAns_of hqa hvs)
    obtain ⟨_, _, _, _, _, ft⟩ := P
    cases ft with
    | PartialFunctions => simp only [Oracle.rhsWith]
    | TotalFunctions =>
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      intro vs
      cases hvs : qa (.params_have_types _ (.Env [] E) vs ps)
      · exact .inl rfl
      · exact .inr (key rfl vs hvs)
  · simp only [env_types, resolve_empty hO]
    rw [admitted_erase (show erase (.PiType ps U) =
      erase (.FunctionType (erase_params ps) (erase U)) by
        simp only [erase, erase_all_erase_params, erase_erase])]
    exact hadm

/-- Typings at erased types hold in every environment. -/
theorem typed_env {T : Ty} (h : erase T = T) (E1 E2 : List Binding) {v : Value}
    (hv : O.has_type P (.Env [] E1) v T = true) : O.has_type P (.Env [] E2) v T = true :=
  (hTW.respecting _ _ (sq_erased h E1 E2 v)).symm.trans hv

mutual
/-- **Contracts in the parameters of functions only ask nothing.** A value of the erased type is of
the type, in every environment. -/
theorem typed_of_free : ∀ (T : Ty), FreeTy (totalFns P) T → ∀ {E : List Binding} {v : Value},
    O.has_type P (.Env [] E) v (erase T) = true → O.has_type P (.Env [] E) v T = true
  | .RefinementType _ _ _, hT, _, _, _ => by simp only [FreeTy] at hT
  | .TupleType Ts, hT, E, v, hv => by
    simp only [FreeTy] at hT
    simp only [erase] at hv
    obtain ⟨vs, rfl, h⟩ := (has_type_tuple hO hTW).mp hv
    exact (has_type_tuple hO hTW).mpr ⟨vs, rfl, types_of_free Ts hT h⟩
  | .SigmaType ps U, hT, E, v, hv => by
    simp only [FreeTy] at hT
    simp only [erase] at hv
    obtain ⟨vs, rfl, h⟩ := (has_type_tuple hO hTW).mp hv
    exact (has_type_sigma hO hTW).mpr ⟨vs, rfl, sigma_of_free ps U hT.1
      (fun h => typed_of_free U hT.2 h) h⟩
  | .FunctionType As U, hT, E, v, hv => by
    simp only [FreeTy] at hT
    simp only [erase] at hv
    obtain ⟨_, _, _, _, -, hf, ht, -⟩ := (has_type_fn hO hTW).mp hv
    exact fn_intro hO hTW (admittedFn_of_typed hO hTW hv)
      (fun qa hqa vs n r ho ha => fn_result hTW hqa hf ha ho)
      (fun qa hqa vs n r ho ha => typed_of_free U hT.2
        (fn_result hTW hqa hf ha (open_erases hO hTW As hT.1 ho)))
      fun hP qa hqa vs ho => fn_terminates_open hTW hqa hP ht (open_erases hO hTW As hT.1 ho)
  | .PiType ps U, hT, E, v, hv => by
    simp only [FreeTy] at hT
    simp only [erase] at hv
    obtain ⟨_, _, _, _, -, hf, ht, -⟩ := (has_type_fn hO hTW).mp hv
    have hs := admittedFn_of_typed hO hTW (As := erase_params ps) (U := U)
      (by rw [erase_all_erase_params]; exact hv)
    rw [erase_all_erase_params] at hs
    exact pi_intro hO hTW hs
      (fun qa hqa vs n r bs _ ho ha => fn_result hTW hqa hf ha ho)
      (fun qa hqa vs n r bs _ ho ha => typed_of_free U hT.2
        (typed_env hO hTW (erase_erase U) E _
          (fn_result hTW hqa hf ha (open_eraseP hO hTW ps hT.1 ho))))
      fun hP qa hqa vs ho => fn_terminates_open hTW hqa hP ht (open_eraseP hO hTW ps hT.1 ho)
  | .IntegerType, hT, _, _, hv | .BooleanType, hT, _, _, hv | .UnitType, hT, _, _, hv
  | .CharType, hT, _, _, hv | .RealType, hT, _, _, hv | .StringType, hT, _, _, hv
  | .BVType _ _, hT, _, _, hv | .FPType _ _, hT, _, _, hv | .RoundingModeType, hT, _, _, hv
  | .TypeParameter _, hT, _, _, hv | .SetType _, hT, _, _, hv | .BagType _, hT, _, _, hv
  | .MapType _ _, hT, _, _, hv | .ADTType _ _, hT, _, _, hv | .PropType, hT, _, _, hv => by
    simp only [FreeTy] at hT
    rwa [hT] at hv
/-- `typed_of_free` position by position. -/
theorem types_of_free : ∀ (Ts : List Ty), FreeTys (totalFns P) Ts → ∀ {E : List Binding}
    {vs : List Value},
    List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs (erase_all Ts) →
      List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs Ts
  | [], _, _, _, h => by simp only [erase_all] at h; cases h; exact .nil
  | T :: Ts, hT, _, _, h => by
    simp only [FreeTys] at hT
    simp only [erase_all] at h
    cases h with | cons h hs => exact .cons (typed_of_free T hT.1 h) (types_of_free Ts hT.2 hs)
/-- `typed_of_free` of the components of a dependent tuple. -/
theorem sigma_of_free : ∀ (ps : List Param) (U : Ty), FreeTyP (totalFns P) ps →
    (∀ {E : List Binding} {v : Value}, O.has_type P (.Env [] E) v (erase U) = true →
      O.has_type P (.Env [] E) v U = true) → ∀ {E : List Binding} {vs : List Value},
    List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs
      (append_types (erase_params ps) [erase U]) → SigmaTyped O P (.Env [] E) vs ps U
  | [], U, _, hU, _, _, h => by
    simp only [erase_params, append_types] at h
    cases h with | cons h hs => cases hs; simp only [SigmaTyped]; exact hU h
  | .Param x T :: ps, U, hT, hU, E, _, h => by
    simp only [FreeTyP] at hT
    simp only [erase_params, append_types] at h
    cases h with | cons h hs =>
    simp only [SigmaTyped, env_bind]
    refine ⟨typed_of_free T hT.1 h, sigma_of_free ps U hT.2 hU ?_⟩
    exact types_erased_env hTW (E1 := E) (by
      rw [erase_all_append, erase_all_erase_params]; simp only [erase_all, erase_erase]) hs
end

end Main

end Inox.Joined
