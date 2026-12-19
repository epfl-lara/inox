/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FnTyErase

/-!
# Function values from their erased typing

A function value that Inox gives the erasure of a type of function values, applied to arguments
of the types of its parameters (`ArgOf`), has results of the type of its result, function values
included, as `FunRec` types them: Inox types the results at the erasure of the result type.
-/

namespace Inox.Joined

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

/-- The value `v` is a function value of the type `T`: a closure whose parameters are those of
`T` up to their refinements, that, applied to arguments of the types of its parameters, has
results of the type of its result without its refinements, which are function values of it in
turn where it is a type of function values. -/
def FunRec (O : Oracle) (R : InputRead) : Ty → Value → Prop
  | .FunctionType Ts U, v => admissible O R.program (.FunctionType Ts U) v = true ∧
      (∃ ps b e, v = .ClosureV ps b e ∧
        erase_all (O.resolve_all (env_types e) (param_types ps)) = erase_all Ts) ∧
      ∀ xs, List.Forall₂ (ArgOf O R) xs Ts → ResAll O R.program v xs fun r =>
        OfTy R.ctors R.sorts (baseTy U) r ∧ FunRec O R U r
  | .RefinementType _ B _, v => FunRec O R B v
  | _, _ => True

/-- A value that Inox gives the erasure of a type of `recOk` is of it as `FunRec` types it. -/
theorem funRec_of_erase {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {E : List Binding} : ∀ (T : Ty) (v : Value), recOk R.ctors R.sorts T = true →
      O.has_type R.program (.Env [] E) v (erase T) = true → FunRec O R T v
  | .FunctionType Ts U, v, hT, h => by
    simp only [recOk, Bool.and_eq_true, List.all_eq_true] at hT
    obtain ⟨⟨hTs, hU⟩, hUr⟩ := hT
    (rw [erase, (hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      simp only [env_types, Inox.Bridge.resolve_empty hO] at hadm
      rw [hTW.admitted] at hadm
      rw [env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_all] at hps
      refine ⟨?_, ⟨ps, b, e, rfl, hps⟩, fun xs hxs qa hqa n r ha => ?_⟩
      · rw [admissible_of_erase (t := .FunctionType Ts U) (u := erase (.FunctionType Ts U))
          (erase_erase _).symm]
        exact hadm
      have hr := (fht_with hO hTW hf hqa ha).2.1 (by
        simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO]
        rw [erase_all_erase_all]; exact have_types_argOf hO hTW hxs hTs)
      simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO] at hr
      rw [erase_erase] at hr
      exact ⟨ofTy_resE hO hTW hU hr, funRec_of_erase hO hTW U r hUr hr⟩
    | _ => simp at h
  | .RefinementType _ B _, v, hT, h => by
    simp only [recOk] at hT
    simp only [erase] at h
    exact funRec_of_erase hO hTW B v hT h
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType _ _, _, _, _ | .FPType _ _, _, _, _
  | .RoundingModeType, _, _, _ | .TypeParameter _, _, _, _ | .TupleType _, _, _, _
  | .SetType _, _, _, _ | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PropType, _, _, _ | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ => by simp [FunRec]

theorem argOfs_ib {O : Oracle} {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → List.Forall₂ (ArgOf O R) xs Ts
  | _, _, _, .nil => .nil
  | _, T :: _, hTs, .cons h hs =>
    .cons (argOf_of_ofTy h (by
      have := hTs T List.mem_cons_self
      cases T <;> simp [intOrBool] at this <;> rfl))
      (argOfs_ib (fun U hU => hTs U (List.mem_cons_of_mem _ hU)) hs)

/-- `FunRec` at a type of function values of integer or Boolean parameters gives `FunInner`. -/
theorem funInner_of_funRec {O : Oracle} {R : InputRead} :
    ∀ {U : Ty} {r : Value}, FunRec O R U r → FunInner O R U r
  | .FunctionType Ts U, r, h => by
    intro hTs _
    obtain ⟨hadm, hcl, happ⟩ := h
    refine ⟨hadm, hcl, fun xs hxs qa hqa n r' ha => ?_⟩
    exact (happ xs (argOfs_ib hTs hxs) qa hqa n r' ha).1
  | .RefinementType _ _ _, _, _ | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _
  | .CharType, _, _ | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType _ _, _, _ | .ADTType _ _, _, _ | .PropType, _, _
  | .PiType _ _, _, _ | .SigmaType _ _, _, _ => by simp [FunInner]

/-- A value that Inox gives the erasure of a type of function values of `recOk` is of it as
`FunPlain` types it. -/
theorem funPlain_of_erase {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {E : List Binding} {Ts : List Ty} {U : Ty} {v : Value}
    (hT : recOk R.ctors R.sorts (.FunctionType Ts U) = true)
    (h : O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts U)) = true) :
    FunPlain O R (.FunctionType Ts U) v := by
  obtain ⟨hadm, hcl, happ⟩ := funRec_of_erase hO hTW _ v hT h
  exact ⟨hadm, hcl, fun xs hxs qa hqa n r ha =>
    ⟨(happ xs hxs qa hqa n r ha).1, fun _ => funInner_of_funRec (happ xs hxs qa hqa n r ha).2⟩⟩

/-- The results of a function value of the erasure of a type of function values, on arguments
of the types of its parameters, are of the erasure of its result type, in every environment
without types where the function value is of its type. -/
theorem res_erase {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty} {v : Value} (hTs : ∀ T ∈ Ts, argFnOk R.ctors R.sorts T = true)
    {E : List Binding} (h : O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts U)) = true)
    {xs : List Value} (hxs : List.Forall₂ (ArgOf O R) xs Ts) :
    ResAll O R.program v xs fun r => O.has_type R.program (.Env [] E) r (erase U) = true := by
  (rw [erase, (hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, hf⟩, -, -⟩ := h
    intro qa hqa n r ha
    have hr := (fht_with hO hTW hf hqa ha).2.1 (by
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO]
      rw [erase_all_erase_all]; exact have_types_argOf hO hTW hxs hTs)
    simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO] at hr
    rwa [erase_erase] at hr
  | _ => simp at h

end Inox.Joined
