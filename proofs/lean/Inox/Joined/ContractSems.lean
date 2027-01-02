/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ContractVals
public import Inox.Joined.SideTyping
import all Inox.Semantics

@[expose] public section

/-!
# The functions of the input that have values at arguments that Inox types

Under total functions, the contracts of the input say that its functions have values of the types of their results at
arguments that Inox gives the types of their parameters, and the types of its uninterpreted functions say so of these:
`inputSems` gives them, whatever the types of the parameters are, for the bodies of lambdas whose parameters Inox types
(`valuedS`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.TypedTerms

/-- The functions of the input without type parameters, with the types of their parameters and that of their results, if it
mentions no variables. -/
def contractSems (R : InputRead) : List ValuedCall :=
  R.contracts.filterMap fun d =>
    let Ts := (param_types d.ps).map (atTy [])
    if d.tparams.isEmpty && ((param_types d.ps).all fun T => sameClosed [] T (atTy [] T)) && contractOk R d [] then
      some ⟨.DefinedFun d.f, [], Ts, if sameClosed [] d.U (atTy [] d.U) then some (atTy [] d.U) else none⟩
    else none

/-- The functions of the input that have values at arguments that Inox types, under total functions. -/
def inputSems (R : InputRead) : List ValuedCall := if R.total then contractSems R ++ unintSems R else []

theorem contractSems_interps (R : InputRead) (is : List Interpretation) :
    contractSems { R with interps := is } = contractSems R := by
  unfold contractSems
  simp only [contractOk_interps]

theorem inputSems_interps (R : InputRead) (is : List Interpretation) :
    inputSems { R with interps := is } = inputSems R := by
  unfold inputSems
  rw [contractSems_interps]
  rfl

variable {O : Oracle} {R : InputRead}

theorem paramsTyped_closed (hTW : O.TypingWF R.program) : ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
    (∀ T ∈ param_types ps, sameClosed [] T (atTy [] T) = true) →
      List.Forall₂ (fun x T => O.has_type R.program (.Env [] []) x T = true) vs ((param_types ps).map (atTy [])) →
        ParamsTyped O R.program (.Env [] bs) vs ps
  | [], _, _, _, h => by cases h; trivial
  | .Param x T :: ps, _, bs, hs, h => by
    simp only [param_types, List.map_cons] at hs h
    cases h with
    | cons h ht =>
      refine ⟨?_, paramsTyped_closed hTW (fun U hU => hs U (.tail _ hU)) ht⟩
      rw [has_type_sameClosed hTW.toAnswered (hs T (.head _)) bs []]
      exact h

/-- The functions of `inputSems` have values, of the types that it gives. -/
theorem inputSems_ok [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects)
    (hTW : O.TypingWF R.program) : ValuedCalls O R.program (inputSems R) := by
  unfold inputSems
  split
  swap
  · exact valuedCalls_nil
  next htot =>
  intro q hq
  refine (List.mem_append.mp hq).elim (fun hq => ?_) (unintSems_ok hO hTW htot InterpsOk.typed q)
  intro tps tys xs hθ _ hxT
  obtain ⟨d, hd, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
  obtain ⟨⟨htp, hs⟩, hok⟩ := hc
  obtain rfl : tps = [] := by
    cases tps with
    | nil => rfl
    | cons => simp [Intended.resolveA] at hθ
  have hb : ∀ θ, bind_types d.tparams θ [] = [] := fun θ => by rw [htp]; simp [bind_types]
  obtain ⟨n, a, bs, hbs, hev, hty⟩ := contract_call hO hRsp hTW InterpsOk.typed htot hd hok (vs := xs)
    (by rw [hb]; exact paramsTyped_closed hTW hs hxT)
  have hnd : (param_ids d.ps).Nodup := by
    simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.1.2
  rw [eval, eval_list_vars (bind_lookups hnd hbs)] at hev
  refine ⟨n, a, by simp only [calledAt]; rw [← call_no_tys]; exact hev, fun U hU => ?_⟩
  dsimp only at hU
  split at hU
  · next h => cases hU; rw [hb, has_type_sameClosed hTW.toAnswered h _ []] at hty; exact hty
  · cases hU

/-- There are functions of `inputSems` under total functions only. -/
theorem inputSems_total (h : inputSems R ≠ []) : TotalFns R.program := by
  unfold inputSems at h
  split at h
  · next ht => simp [InputRead.program, TotalFns, ht]
  · exact absurd rfl h

/-- `f` of no functions, or of those of `inputSems`. -/
def withSems (R : InputRead) (f : List ValuedCall → Bool) : Bool := f [] || R.total && f (inputSems R)

theorem withSems_interps (R : InputRead) (is : List Interpretation) :
    withSems { R with interps := is } = withSems R := by
  funext f
  unfold withSems
  rw [inputSems_interps]

/-- What `withSems` finds holds of functions that have values at arguments that Inox types. -/
theorem withSems_ok [FunTyping] [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hRsp : O.Respects)
    (hTW : O.TypingWF R.program) {f : List ValuedCall → Bool} (h : withSems R f = true) :
    ∃ C, f C = true ∧ ValuedCalls O R.program C ∧ (C ≠ [] → TotalFns R.program) := by
  simp only [withSems, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨_, h, valuedCalls_nil, fun h => absurd rfl h⟩
  · exact ⟨_, h.2, inputSems_ok hO hRsp hTW, inputSems_total⟩

/-- What is known of function values and of functions alone. -/
theorem knownV_calls {A : Ask} {P : Program} {tys : List TypeBinding} {vs : List Binding} {F : List (Id × List Ty)}
    {C : List ValuedCall} (h : FunsV A O P F vs) (hC : ValuedCalls O P C) :
    KnownV A O P tys { funs := F, calls := C } vs :=
  ⟨h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h, hC, fun _ h => by simp at h⟩

end Inox.Joined
