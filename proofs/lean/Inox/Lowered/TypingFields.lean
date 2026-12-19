/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypingOf
import Inox.Joined.ClosedEnv

/-!
# The typings of the fields of a typed value of a datatype

A lowered value that the typing clause of a datatype type holds of (`TypingOf`) is a lowered value
of one of its constructors, whose fields are of the types of their parameters (`typed_unfold`).
Where the datatype has no type arguments and the type of a field mentions no variable in its
refinements (`closedIn`), the field is of that type without the values of the fields before it
(`has_type_closedC`), so the typing clause of the type of the field holds of it, as the typing
symbol of that type states (`typingOf_field`).
-/

namespace Inox.Lowered

open Inox.Semantics

variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)

/-- The field `j` of values whose fields `LTypedPs` types: its value, its lowering and its kind,
of its type in the environment with the values of the fields before it bound. -/
theorem lTypedPs_get {P : Program} {K : Id → Option Id} {C : Codes} :
    ∀ (ps : List Param) {env : Env} {ks : List LK} {vs vs' : List Value},
      LTypedPs O P K C env ks ps vs vs' → ∀ {j : Nat} {x : Id} {U : Ty},
      ps[j]? = some (.Param x U) →
      ∃ w k v v', vs[j]? = some v ∧ vs'[j]? = some v' ∧ ks[j]? = some k ∧
        LTyped O P K C (.Env (env_types env) w) k U v v'
  | [], _, _, _, _, _, j, _, _, hj => by simp at hj
  | .Param y t :: ps, env, ks, vs, vs', h, j, x, U, hj => by
    rcases ks with _ | ⟨k, ks⟩ <;> rcases vs with _ | ⟨v, vs⟩ <;> rcases vs' with _ | ⟨v', vs'⟩ <;>
      simp only [LTypedPs] at h
    obtain ⟨h1, hs⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Param.Param.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      obtain ⟨te, w⟩ := env
      exact ⟨w, k, v, v', rfl, rfl, rfl, h1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj ⊢
      obtain ⟨w, k', v1, v1', e1, e2, e3, h4⟩ := lTypedPs_get ps hs hj
      obtain ⟨te, w0⟩ := env
      exact ⟨w, k', v1, v1', e1, e2, e3, by simpa [env_bind, env_types] using h4⟩

include hO hTW in
/-- A lowered value of a datatype type without type arguments that its typing clause holds of is
the lowering of a value of one of its constructors, and the typing clause of the type of each of
its fields whose refinements mention no variable holds of the lowering of the field. -/
theorem typingOf_field {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    {K : Id → Option Id} {C : Codes} {s : Id} {v' : Value}
    (h : TypingOf O (.Program fs cs ss is fe ft) K C (.Env [] []) .any (.ADTType s []) v') :
    ∃ c c' tps' vs' c0 fields, v' = .ADTV c' tps' vs' ∧ K c = some c' ∧
      lookup_ctor cs c = .Ok (.Constructor c0 s fields) ∧
      ∀ (j : Nat) (x : Id) (U : Ty) (w' : Value) (n : Nat), fields[j]? = some (.Param x U) →
        vs'[j]? = some w' → Inox.Joined.closedIn n [] U = true →
        TypingOf O (.Program fs cs ss is fe ft) K C (.Env [] []) .any U w' := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨c, tps, vs, c', tps', vs', c0, fields, s0, tparams, inv, eq, rfl, rfl, hK, hc, -, -,
    hps, -⟩ := typed_unfold hO hTW (T := .ADTType s []) hv
  refine ⟨c, c', tps', vs', c0, fields, rfl, hK, hc, fun j x U w' n hj hw' hcl => ?_⟩
  obtain ⟨w, k, vj, vj', -, hvj', hk, hU⟩ := lTypedPs_get fields hps hj
  rw [hvj'] at hw'
  cases hw'
  have hk' : k = .any := by
    rw [List.getElem?_replicate] at hk
    split at hk <;> simp_all
  subst hk'
  have hb : bind_types tparams [] (env_types (Env.Env [] [])) = [] := by
    cases tparams <;> rfl
  rw [hb] at hU
  exact ⟨vj, Inox.Joined.has_type_closedC hTW hcl hU.1, hU.2⟩

end Inox.Lowered
