/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Build
public import Inox.Joined.Read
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
# The applications of a function value of a type of function values

What a type of function values of any parameters and of any result, dependent or not, says of the
applications of its function values to arguments of the types of the parameters: their values are of
the type of the result, in which the parameters of a dependent type have the values of the arguments
(`has_type_result`), and under total functions they have one (`has_of_parts`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The values `vs` bound to the names of the parameters `ps` one after the other, over `bs`. -/
def bindArgs : List Param → List Value → List Binding → List Binding
  | .Param x _ :: ps, v :: vs, bs => bindArgs ps vs (.Binding x v :: bs)
  | _, _, bs => bs

theorem params_have_types_of {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, ParamsTyped O P env vs ps →
      O.params_have_types P env vs ps = true
  | env, [], [], _ => hTW.answer_of_step (q := .params_have_types P env [] []) fun _ _ => by
      simp [Oracle.rhsWith]
  | env, v :: vs, .Param x T :: ps, h => by
    have h1 : O.DetC QEquiv.SQ (.has_type P env v T) true :=
      hTW.true_detC (.has_type P env v T) (by simp [Question.IsExt]) h.1
    have h2 : O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) vs ps) true :=
      hTW.true_detC (.params_have_types P (env_bind env x v) vs ps) (by simp [Question.IsExt])
        (params_have_types_of hTW h.2)
    exact hTW.answer_of_step (q := .params_have_types P env (v :: vs) (.Param x T :: ps))
      fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]
  | _, [], .Param _ _ :: _, h | _, _ :: _, [], h => by simp [ParamsTyped] at h

theorem lookup_bindArgs_not {z : Id} : ∀ {ps : List Param} {vs : List Value} {E : List Binding},
    z ∉ param_ids ps → lookup_var (bindArgs ps vs E) z = lookup_var E z
  | [], _, _, _ => by simp [bindArgs]
  | .Param _ _ :: _, [], _, _ => by simp [bindArgs]
  | .Param x T :: ps, v :: vs, E, h => by
    simp only [param_ids, List.mem_cons, not_or] at h
    rw [bindArgs, lookup_bindArgs_not h.2, lookup_var]
    simp [h.1]

theorem lookup_append_ok {z : Id} {w : Value} {E : List Binding} : ∀ {bs : List Binding},
    lookup_var bs z = .Ok w → lookup_var (append_env bs E) z = .Ok w
  | [], h => by simp [lookup_var] at h
  | .Binding _ _ :: _, h => by
    rw [append_env]
    rw [lookup_var] at h ⊢
    split <;> simp_all [lookup_append_ok]

/-- Parameters of different names are bound to the same values one after the other and at once. -/
theorem lookup_bindArgs : ∀ {ps : List Param} {vs : List Value} {bs E : List Binding} {z : Id},
    (param_ids ps).Nodup → bind_all (param_ids ps) vs = .Ok bs →
      lookup_var (append_env bs E) z = lookup_var (bindArgs ps vs E) z
  | [], [], _, _, _, _, h => by simp [bind_all, param_ids] at h; subst h; simp [append_env, bindArgs]
  | [], _ :: _, _, _, _, _, h => by simp [bind_all, param_ids] at h
  | .Param _ _ :: _, [], _, _, _, _, h => by simp [bind_all, param_ids] at h
  | .Param x T :: ps, v :: vs, bs, E, z, hn, h => by
    simp only [param_ids, List.nodup_cons] at hn
    simp only [param_ids, bind_all] at h
    split at h
    · next bs0 hb0 =>
      cases h
      rw [append_env, bindArgs, lookup_var]
      split
      · next hz =>
        subst hz
        rw [lookup_bindArgs_not hn.1, lookup_var]
        simp
      · next hz =>
        rw [lookup_bindArgs (E := E) hn.2 hb0]
        by_cases hm : z ∈ param_ids ps
        · rw [← lookup_bindArgs (E := E) hn.2 hb0, ← lookup_bindArgs (E := .Binding x v :: E) hn.2 hb0]
          obtain ⟨w, hw⟩ := bind_all_mem hb0 hm
          rw [lookup_append_ok hw, lookup_append_ok hw]
        · rw [lookup_bindArgs_not hm, lookup_bindArgs_not hm, lookup_var]
          simp [hz]
    · cases h
    · cases h

/-- The parameters of a type of function values, without names where the type of its result doesn't
depend on them, its result, and whether it does. -/
def fnParts : Ty → Option (List Param × Ty × Bool)
  | .FunctionType Ts U =>
    if Ts.all fun T => !(fvT T).contains "" then some (Ts.map (.Param ""), U, false) else none
  | .PiType ps U => if decide (param_ids ps).Nodup then some (ps, U, true) else none
  | _ => none

/-- The value of an application of a function value of a type of function values to arguments of the
types of its parameters is of the type of its result, where the parameters of a dependent type are
bound to the arguments. -/
theorem has_type_result {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsTyped O P (.Env tenv bs) vs ps) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    O.has_type P (.Env tenv (if dep then bindArgs ps vs bs else bs)) r U = true := by
  have hqa : O.ConsistentC O.answer := hTW.consistentC
  rw [← apply_with_answer'] at ha
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV qs b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨-, hf⟩, -⟩ := hf
      exact (fht_with hO hTW hf hqa ha).2
        ((have_types_iff hO hTW).mpr (forall₂_of_params hO hTW hn (fun _ _ => rfl) hvs))
    | _ => simp at hf
  · next qs W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [decide_eq_true_eq] at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV ps' b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨-, hf⟩, -⟩ := hf
      have hp := params_have_types_of hTW hvs
      obtain ⟨bs1, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
        rw [Inox.Simplified.param_ids_length]; exact Inox.Typing.params_have_types_length hO _ _ hp)
      have hr := (pht_with hO hTW hf hqa hbs ha).2 hp
      exact (has_type_agree hTW fun z _ => (lookup_bindArgs hn hbs).symm).trans hr
    | _ => simp at hf

/-- A function value of a type of function values, dependent or not, in a program whose functions are
total, has a value at arguments of the types of its parameters. -/
theorem has_of_parts {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsTyped O P (.Env tenv bs) vs ps) :
    ∃ n a, apply O P true n f vs = .Ok a := by
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV qs b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨-, ⟨hterm, -⟩, -⟩ := hf
      have hr := (hTW.true_detC (.function_terminates _ _ _ _) (by simp [Question.IsExt])
        (by simpa only [Oracle.answer] using hterm)).rhs hTW.consistentC
      obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs
      simp only [Oracle.answer, (have_types_iff hO hTW).mpr
        (forall₂_of_params hO hTW hn (fun _ _ => rfl) hvs), Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at this
      obtain ⟨n, a, ha⟩ := this
      exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩
    | _ => simp at hf
  · next qs W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV ps' b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨-, ⟨hterm, -⟩, -⟩ := hf
      have hr := (hTW.true_detC (.pi_terminates _ _ _ _) (by simp [Question.IsExt])
        (by simpa only [Oracle.answer] using hterm)).rhs hTW.consistentC
      have hp := params_have_types_of hTW hvs
      obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs
      simp only [Oracle.answer, hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
      obtain ⟨n, a, ha⟩ := this
      exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩
    | _ => simp at hf

end Inox.TypedTerms
