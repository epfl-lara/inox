/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.Joined.LamTyped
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
# The functions of the input that have values, under total functions

Under total functions, the contracts of the input say that its functions have values at arguments of
the types of their parameters (`InputRead.ContractsHold`), recursive ones too: `contractVals` gives
them with these types, for the expressions that call them (`valuedIn`, `contractVals_ok`), and
`contractTys` with the types of their results, function values too, which the contracts say that the
values are of (`typedAs`, `contractTys_ok`). So does
the typing of a function value for its applications (`funs_of_typed`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.TypedTerms

/-- The types of parameters whose values Inox types as the closures that type check are typed: their
values hold no function values (`typed_of_tcv`). -/
def dataTys (R : InputRead) (Ts : List Ty) : Bool :=
  ebeqs (erase_all Ts) Ts && Ts.all fun T => typedTy R.ctors R.sorts T && noFun T

/-- The type `T` where the type parameters stand for the types of `tenv`, without its refinements. -/
def atTy (tenv : List TypeBinding) (T : Ty) : Ty := erase (Intended.resolveT tenv T)

/-- The contract `d` says that its function has values at arguments of the types of its parameters, at
the type arguments `θ`: they hold no function values, and mention no other type parameters. -/
def contractAtOk (R : InputRead) (d : Contract) (θ : List Ty) : Bool :=
  let tenv := bind_types d.tparams θ []
  let Ts := (param_types d.ps).map (atTy tenv)
  ((param_types d.ps).all fun T => sameClosed tenv T (atTy tenv T)) &&
    (ebeqs (erase_all Ts) Ts && Ts.all fun T => typedTy R.ctors R.sorts T && noFun T) &&
    decide (d.tparams.length = θ.length) && contractOk R d θ

/-- The functions of the input that have values at arguments of the types of their parameters, by their
contracts, with their type arguments, those of `insts`, and these types. -/
def contractVals (R : InputRead) (insts : Id → List (List Ty)) : List (Id × List Ty × List Ty) :=
  if R.total then R.contracts.flatMap fun d => (insts d.f).filterMap fun θ =>
    if contractAtOk R d θ then
      some (d.f, θ, (param_types d.ps).map (atTy (bind_types d.tparams θ [])))
    else none
  else []

/-- The functions of `contractVals` whose results are of types without refinements that mention no
variables, with these types. -/
def contractTys (R : InputRead) (insts : Id → List (List Ty)) : List (Id × List Ty × List Ty × Ty) :=
  if R.total then R.contracts.flatMap fun d => (insts d.f).filterMap fun θ =>
    let tenv := bind_types d.tparams θ []
    if contractAtOk R d θ && sameClosed tenv d.U (atTy tenv d.U) then
      some (d.f, θ, (param_types d.ps).map (atTy tenv), atTy tenv d.U)
    else none
  else []

section
variable {O : Oracle} {R : InputRead}

theorem paramsTyped_of_dataTys (hO : O.Sound) (hTW : O.TypingWF R.program) {ps : List Param}
    (h : dataTys R (param_types ps) = true) {vs : List Value} (hvs : TCVL O R.program (param_types ps) vs)
    (E : List Binding) : ParamsTyped O R.program (.Env [] E) vs ps := by
  simp only [dataTys, Bool.and_eq_true] at h
  exact paramsTyped_of_tcv hO hTW ⟨_, rfl⟩ hvs (fun _ hT => erased_mem (ebeqs_sound h.1) hT) h.2

theorem paramsTyped_at (hO : O.Sound) (hTW : O.TypingWF R.program) {tenv : List TypeBinding} :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding},
      (∀ T ∈ param_types ps, sameClosed tenv T (atTy tenv T) = true) →
      (∀ T ∈ param_types ps, erase (atTy tenv T) = atTy tenv T ∧
        typedTy R.ctors R.sorts (atTy tenv T) = true ∧ noFun (atTy tenv T) = true) →
      TCVL O R.program ((param_types ps).map (atTy tenv)) vs →
        ParamsTyped O R.program (.Env tenv bs) vs ps
  | [], _, _, _, _, h => by cases h; trivial
  | .Param x T :: ps, _, bs, hs, ha, h => by
    simp only [param_types, List.map_cons] at hs ha h
    cases h with
    | cons h ht =>
      obtain ⟨h1, h2, h3⟩ := ha T (.head _)
      refine ⟨?_, paramsTyped_at hO hTW (fun U hU => hs U (.tail _ hU)) (fun U hU => ha U (.tail _ hU)) ht⟩
      rw [has_type_sameClosed hTW (hs T (.head _)) bs []]
      exact hTW.detC _ _ (typed_of_tcv hO hTW _ (.inr h3) h2 h1 [] h)

/-- The value of a call of a function at arguments of the types of its contract. -/
theorem contractAt_call [FunTyping] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (htot : R.total = true) {d : Contract} (hd : d ∈ R.contracts)
    {θ : List Ty} (hc : contractAtOk R d θ = true) {xs : List Value}
    (hxs : TCVL O R.program ((param_types d.ps).map (atTy (bind_types d.tparams θ []))) xs) :
    ∃ n a, call O R.program true n d.f θ [] xs = .Ok a ∧
      O.has_type R.program (.Env (bind_types d.tparams θ []) (bindArgs d.ps xs [])) a d.U = true := by
  simp only [contractAtOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hs, he, ha⟩, -⟩, hok⟩ := hc
  obtain ⟨n, a, bs, hbs, hev, hty⟩ := contract_call hO hTW hC htot hd hok
    (paramsTyped_at hO hTW hs (fun T hT => ⟨erased_mem (ebeqs_sound he) (List.mem_map_of_mem hT),
      ha _ (List.mem_map_of_mem hT)⟩) hxs)
  have hnd : (param_ids d.ps).Nodup := by
    simp only [contractOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  rw [eval, eval_list_vars (bind_lookups hnd hbs)] at hev
  exact ⟨n, a, hev, hty⟩

/-- The functions of `contractVals` have values at arguments of its types. -/
theorem contractVals_ok [FunTyping] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (insts : Id → List (List Ty)) :
    CallsV O R.program (contractVals R insts) := by
  intro q hq xs hxs
  unfold contractVals at hq
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨θ, -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  obtain ⟨n, a, h, -⟩ := contractAt_call hO hTW hC htot hd hc hxs
  exact ⟨n, a, h⟩

/-- The calls of the functions of `contractTys` have values of its types only. -/
theorem contractTys_ok [FunTyping] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hC : R.InterpsTyped O) (insts : Id → List (List Ty)) :
    CallsT O R.program (contractTys R insts) := by
  intro q hq xs hxs n r hr E
  unfold contractTys at hq
  split at hq
  swap
  · cases hq
  next htot =>
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨θ, -, hq⟩ := List.mem_filterMap.mp hq
  dsimp only at hq
  split at hq
  swap
  · cases hq
  next hc =>
  cases hq
  rw [Bool.and_eq_true] at hc
  obtain ⟨m, a, h, ht⟩ := contractAt_call hO hTW hC htot hd hc.1 hxs
  have h1 := (call_mono_all hO (Int.le_max_left n m) d.f θ [] xs).ok hr
  have h2 := (call_mono_all hO (Int.le_max_right n m) d.f θ [] xs).ok h
  rw [h1] at h2
  cases h2
  rw [has_type_sameClosed hTW hc.2 _ E] at ht
  exact hTW.true_detC _ (by simp [Question.IsExt]) ht

/-- Under total functions, a function value of a type of functions has a value at the arguments of
the types of its parameters. -/
theorem funs_of_typed (hO : O.Sound) (hTW : O.TypingWF R.program) (htot : R.total = true)
    {Ts : List Ty} {U : Ty} (hTs : dataTys R Ts = true)
    (hn : (Ts.all fun T => !(fvT T).contains "") = true) {E : List Binding} {f : Value}
    (hf : O.has_type R.program (.Env [] E) f (.FunctionType Ts U) = true) {xs : List Value}
    (hxs : TCVL O R.program Ts xs) : ∃ r, Has O R.program f xs r := by
  have he : param_types (Ts.map (.Param "")) = Ts := by
    clear hTs hn hf hxs
    induction Ts with
    | nil => rfl
    | cons T Ts ih => simp only [List.map_cons, param_types, ih]
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by rw [InputRead.program, htot]; rfl⟩
    (ps := Ts.map (.Param "")) (U := U) (dep := false) (by simp only [fnParts, hn, ite_true]) hf
    (paramsTyped_of_dataTys hO hTW (by rwa [he]) (by rwa [he]) E)
  exact ⟨a, n, ha⟩

end

end Inox.Joined
