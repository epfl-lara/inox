/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypingClauses
import Inox.Bridge.Translation

/-!
# Typing symbols as functions of the SMT values

The intended model gives each function of the query without a definition a graph that answers
the same for arguments with the same SMT values (`GraphTy`). The typing of the lowered values
(`typingG`) doesn't, where two lowered values are the same SMT value, such as two lists of the
same elements in another order that are the same set. `typingGS` is its closure under the SMT
values: the typing symbol of `T` holds of a value where some value of the same SMT value is the
lowering of a value of `T`.

- `graphTy_typingGS`: a graph that answers a typing symbol, a function of one parameter to the
  Booleans, by `typingGS` answers it as `GraphTy` asks, for every type.
- `typingGS_true`: where the call is `true`, a value of the same SMT value is the lowering of a
  value of the type of the input, which a quantifier guarded by the typing symbol needs.
- `typingGS_of`: the call is `true` at the lowering of a value of the type, which the typings of
  the variables of the query need.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

open Classical in
/-- The interpretation of the typing symbol of the type `T` at the kind `k` in `env` in the
intended model, as a function of the SMT values: `true` at the values of the same SMT value as
the lowering of a value of `T`. -/
noncomputable def typingGS (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id)
    (C : Codes) (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [w] => .Ok (.BoolV (decide (∃ v', trV D v' = trV D w ∧ TypingOf O Ps K C env k T v')))
  | _ => .Stuck

/-- A graph that answers a typing symbol by `typingGS` answers it as `GraphTy` asks. -/
theorem graphTy_typingGS {G : Graph} {D : List Data} {O : Oracle} {Ps : Program}
    {K : Id → Option Id} {C : Codes} {env : Env} {k : LK} {T : Ty} {s : Sig} {A : Ty}
    (hG : G s.name = some (typingGS D O Ps K C env k T)) (hp : s.params.map Prod.snd = [A])
    (hr : s.ret = .BooleanType) : GraphTy G D s := by
  refine ⟨_, hG, fun vs v hvs hv => ?_⟩
  rw [hp] at hvs
  obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
    cases hvs with
    | cons _ h => cases h; exact ⟨_, rfl⟩
  simp only [typingGS, Result.Ok.injEq] at hv
  subst hv
  refine ⟨by rw [hr]; exact trivial, fun vs' v' hvs' heq hv' => ?_⟩
  rw [hp] at hvs'
  obtain ⟨w', rfl⟩ : ∃ w', vs' = [w'] := by
    cases hvs' with
    | cons _ h => cases h; exact ⟨_, rfl⟩
  have e : trV D w = trV D w' := by simpa using heq
  simp only [typingGS, Result.Ok.injEq] at hv'
  subst hv'
  rw [e]

open Classical in
/-- Where the call of a typing symbol is `true`, a value of the same SMT value is the lowering of
a value of the type. -/
theorem typingGS_true {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGS D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ v, LTyped O Ps K C env k T v v' := by
  unfold typingGS at h
  simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
  exact of_decide_eq_true h

open Classical in
/-- The call of a typing symbol is `true` at the lowering of a value of the type. -/
theorem typingGS_of {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (h : LTyped O Ps K C env k T v v') :
    typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true) := by
  unfold typingGS
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D v' ∧ TypingOf O Ps K C env k T u' from
      ⟨v', rfl, v, h⟩))

/-- Where the SMT values of the type are those of one value each (`trV` is injective on them),
`typingGS` is `typingG`. -/
theorem typingGS_eq {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (hinj : ∀ v', trV D v' = trV D w → TypingOf O Ps K C env k T v' → v' = w) :
    typingGS D O Ps K C env k T [w] = typingG O Ps K C env k T [w] := by
  unfold typingGS typingG
  refine congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_decide.mpr ⟨?_, ?_⟩)
  · rintro ⟨v', he, ht⟩
    exact hinj v' he ht ▸ ht
  · intro ht
    exact ⟨w, rfl, ht⟩

end Inox.Joined
