/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# Witnesses of function values

A counterexample of a quantifier over function values is a value that Inox gives the type of the
parameter of the quantifier. Where the link applies the function values of a type with the same
erasure through a function `g` of the query (`Link.wa`), of parameters that `ArgOf` types as Inox
does and of a result that `OfTy` types as Inox does, the counterexample is a function value of
the type of `g` as `FunPlain` types it: Inox types the closure and its applications without
refinements alike.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)

theorem erase_all_length : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp only [erase_all, List.length_cons, erase_all_length Ts]

/-- A value that Inox gives, without variables of types, a type of function values `T` is a
function value of a type of function values with the same erasure, of parameters of `argFnOk`
and of a result of `resTyOk`, as `FunPlain` types it, where `FunInner` holds of the results. -/
theorem funPlain_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {Ts : List Ty} {U : Ty}
    {v : Value} (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (he : erase (.FunctionType Ts U) = erase T)
    (hTs : ∀ A ∈ Ts, argFnOk R.ctors R.sorts A = true) (hU : resTyOk R.ctors R.sorts U = true)
    (hI : ∀ r, FunInner O R U r)
    (h : O.has_type R.program (.Env [] vars) v T = true) :
    FunPlain O R (.FunctionType Ts U) v := by
  have hE := he
  rcases hT with ⟨As, W, rfl⟩ | ⟨qs, W, rfl⟩
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_all_empty hO] at hps
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_empty hO, hTW.admitted] at hadm
      refine ⟨(admissible_of_erase hE).trans hadm, ⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ⟨?_, fun _ => hI r⟩⟩
      have hvs := have_types_argOf hO hTW (vars := vars) hxs hTs
      rw [hA] at hvs
      have hr := (fht_with hO hTW hf hqa ha).2.1 (by
        simp only [env_types, env_vars, resolve_all_empty hO]; exact hvs)
      simp only [env_types, env_vars, resolve_empty hO] at hr
      rw [← hW] at hr
      exact ofTy_resE hO hTW hU hr
    | _ => simp at h
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_params_empty hO] at hps
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_empty hO, hTW.admitted] at hadm
      refine ⟨(admissible_of_erase hE).trans hadm, ⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ⟨?_, fun _ => hI r⟩⟩
      have hvs := have_types_argOf hO hTW (vars := vars) hxs hTs
      rw [hA] at hvs
      have hlen : xs.length = (param_ids qs).length := by
        have := congrArg List.length hA
        rw [erase_params_types] at this
        simp only [erase_all_length] at this
        rw [Inox.Simplified.param_ids_length, ← param_types_len, ← this]; exact hxs.length_eq
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs hlen
      have hr := (pht_with hO hTW hf hqa hbs ha).1 (by
        simp only [env_types, env_vars, resolve_params_empty hO]; exact hvs)
      simp only [env_types, env_vars, resolve_empty hO] at hr
      rw [← hW] at hr
      exact ofTy_resE hO hTW hU hr
    | _ => simp at h

end Inox.Joined
