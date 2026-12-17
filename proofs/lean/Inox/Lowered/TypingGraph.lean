/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypedForall

/-!
# Typing symbols in the intended model

The typing clauses of Inox, `((as typing!k T) mode x)`, are read today as `true` (`typingsTrue`),
which makes the quantifiers that they guard range over every value of the lowered sort, and is why
the proofs show the bodies of such quantifiers per shape of type. This module gives these clauses
their meaning instead: a symbol of the query that stands for the typing of `T` at the kind `k`,
interpreted in the intended model by the typing of the lowered values (`typingG`): at a lowered
value `v'`, it is `true` exactly where `v'` is the lowering of a value of the type `T`
(`TypingOf`). A graph that interprets the typing symbols so is `TypingGraph`.

- A call of a typing symbol that is `true` gives a value of the input that its argument is the
  lowering of (`typing_call_true`), which `forall_typed` takes: a quantifier guarded by typing
  symbols ranges over lowerings of typed values only.
- Where the lowering is a congruence for typing at the kind (`TypingCongr`), the call is the
  typing of any value that its argument is the lowering of (`typing_call_exact`), which is how a
  typing clause of a source expression of the input is lowered.

The facts that the clauses of Inox state of typings, their one-step unfoldings, hold of these
symbols by `typed_unfold`.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes}

open Classical in
/-- The interpretation of the typing symbol of the type `T` at the kind `k` in `env`, in the
intended model: `true` at the lowerings of values of `T`. -/
noncomputable def typingG (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes)
    (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [v'] => .Ok (.BoolV (decide (TypingOf O Ps K C env k T v')))
  | _ => .Stuck

/-- A graph that interprets the typing symbols `Tys`, each of its environment, kind and type, by
`typingG`. -/
def TypingGraph (G : Graph) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes)
    (Tys : Id → Option (Env × LK × Ty)) : Prop :=
  ∀ f env k T, Tys f = some (env, k, T) → G f = some (typingG O Ps K C env k T)

/-- The lowering at the kind `k` is a congruence for the typing of `T`: values of the input with
the same lowering are both of the type or both not. -/
def TypingCongr (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) (env : Env)
    (k : LK) (T : Ty) : Prop :=
  ∀ v1 v2 v', VK K C k v1 v' → VK K C k v2 v' →
    (O.has_type Ps env v1 T = true ↔ O.has_type Ps env v2 T = true)

open Classical in
/-- A call of a typing symbol, with fuel, is the typing of its argument. -/
theorem typing_call {K : Id → Option Id} {Tys : Id → Option (Env × LK × Ty)}
    (hG : TypingGraph G O Ps K C Tys) {f : Id} {env : Env} {k : LK} {T : Ty}
    (hf : Tys f = some (env, k, T)) {n : Int} (hn : ¬n ≤ 0) (tps : List Ty)
    (tenv : List TypeBinding) (v' : Value) :
    fcall G O P n f tps tenv [v'] =
      .Ok (.BoolV (decide (TypingOf O Ps K C env k T v'))) := by
  rw [fcallA, dite_eq_right_of_eq_false (eq_false hn), hG f env k T hf]
  rfl

open Classical in
/-- A call of a typing symbol that is `true` is at the lowering of a value of its type. -/
theorem typing_call_true {K : Id → Option Id} {Tys : Id → Option (Env × LK × Ty)}
    (hG : TypingGraph G O Ps K C Tys) {f : Id} {env : Env} {k : LK} {T : Ty}
    (hf : Tys f = some (env, k, T)) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    {v' : Value} (h : fcall G O P n f tps tenv [v'] = .Ok (.BoolV true)) :
    ∃ v, LTyped O Ps K C env k T v v' := by
  by_cases hn : n ≤ 0
  · rw [fcallA, dite_eq_left_of_eq_true (eq_true hn)] at h; cases h
  · rw [typing_call hG hf hn] at h
    simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
    exact of_decide_eq_true h

open Classical in
/-- Where the lowering is a congruence for the typing, the call of a typing symbol at the lowering
of a value is the typing of that value. -/
theorem typing_call_exact {K : Id → Option Id} {Tys : Id → Option (Env × LK × Ty)}
    (hG : TypingGraph G O Ps K C Tys) {f : Id} {env : Env} {k : LK} {T : Ty}
    (hf : Tys f = some (env, k, T)) (hc : TypingCongr O Ps K C env k T) {n : Int}
    (hn : ¬n ≤ 0) (tps : List Ty) (tenv : List TypeBinding) {v v' : Value}
    (hv : VK K C k v v') :
    fcall G O P n f tps tenv [v'] = .Ok (.BoolV (O.has_type Ps env v T)) := by
  rw [typing_call hG hf hn]
  congr 2
  cases ht : O.has_type Ps env v T
  · refine decide_eq_false fun (h : TypingOf O Ps K C env k T v') => ?_
    obtain ⟨w, hw, hwv⟩ := h
    have := (hc w v v' hwv hv).mp hw
    rw [ht] at this; cases this
  · exact decide_eq_true (show TypingOf O Ps K C env k T v' from ⟨v, ht, hv⟩)

/-- At a primitive kind, whose values are lowered to themselves, the lowering is a congruence for
every typing. -/
theorem typingCongr_plain {K : Id → Option Id} {env : Env} {k : LK} {T : Ty}
    (hp : ∀ v v', VK K C k v v' → v' = v) : TypingCongr O Ps K C env k T :=
  fun v1 v2 v' h1 h2 => by rw [← hp _ _ h1, ← hp _ _ h2]

end Inox.Lowered
