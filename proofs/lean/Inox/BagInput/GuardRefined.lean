/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.GuardCheck
public import Inox.Joined.TotalPred
import all Inox.Semantics

@[expose] public section

/-!
# The results of the guarded functions are refined

`GuardsRefined` holds of typed interpretations (`guardsRefined_of`): under total functions, their typing says that
their results are refined at all arguments (`InputRead.InterpsTyped`); otherwise `guardCheck` asks the types of the
parameters to be of `guardParamsOk`, and the values of type-checked closures of these types are of the types, as Inox
types them (`typed_of_tcv`), so that the typing of an interpretation as a function value refines its results there
(`resultsRefined_of_params`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The types `Ts` are their own erasures where each is. -/
theorem erase_all_self : ∀ {Ts : List Ty}, (∀ A ∈ Ts, erase A = A) → erase_all Ts = Ts
  | [], _ => rfl
  | A :: Ts, h => by
    rw [erase_all_eq_map, List.map_cons, ← erase_all_eq_map,
      h A List.mem_cons_self, erase_all_self fun B hB => h B (List.mem_cons_of_mem _ hB)]

/-- Arguments of types without refinements of `totalTy` are of these types, as Inox types them. -/
theorem have_types_of_args {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (E : List Binding) : ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (ArgOf O R) xs Ts → (∀ A ∈ Ts, erase A = A ∧ totalTy R.ctors R.sorts A = true) →
      List.Forall₂ (fun x A => O.has_type R.program (.Env [] E) x A = true) xs Ts
  | _, _, .nil, _ => .nil
  | x :: _, A :: _, .cons hx hxs, hT => by
    obtain ⟨hE, ht⟩ := hT A List.mem_cons_self
    refine .cons (hTW.detC _ _ (typed_of_tcv hO hTW A (.inr ?_) hE E ?_))
      (have_types_of_args hO hTW E hxs fun B hB => hT B (List.mem_cons_of_mem _ hB))
    · simpa only [InputRead.program, pCs, pSs] using ht
    · simpa only [hE] using hx.2

/-- **The results of a function value of its type are of the type of its result at all arguments**, refinements
included, where the parameters are of types without refinements whose values are those of type-checked closures
(`totalTy`), whether functions are total or not: such arguments are of the types of the parameters. -/
theorem resultsRefined_of_params {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) {T : Ty} {v : Value} (hv : FunTyped O R T v)
    (hps : ∀ A ∈ paramTys T, erase A = A ∧ totalTy R.ctors R.sorts A = true) : ResultsRefined O R T v := by
  intro xs hxs n r hr
  have hty := have_types_of_args hO hTW [] hxs hps
  cases T with
  | FunctionType ts u =>
    obtain ⟨-, h2⟩ := (hv.2.2 xs hxs).answer hTW.toAnswered n r hr
    exact h2 ((Inox.Lowered.have_types_iff hO hTW.toAnswered).2 hty)
  | «PiType» ps u =>
    obtain ⟨-, h2⟩ := (hv.2.2 xs hxs).answer hTW.toAnswered n r hr
    intro bs hbs
    have hpt : O.params_have_types R.program (.Env [] []) xs ps = true := by
      refine (Inox.Lowered.params_have_types_iff hO hTW.toAnswered).2
        (paramsTyped_of_tcv hO hTW ⟨[], rfl⟩ ?_ (fun A hA => (hps A hA).1) ?_)
      · have h := args_tcv hxs
        rwa [erase_all_self fun A hA => (hps A hA).1] at h
      · exact List.all_eq_true.2 fun A hA => (hps A hA).2
    obtain ⟨bs', hbs', ht⟩ := h2 hpt
    rw [hbs] at hbs'
    cases hbs'
    exact ht
  | _ => trivial

end Inox.Joined

namespace Inox.BagInput

open Inox.Semantics Inox.Joined Inox.Input

/-- What `guardParamsOk` says of the types of the parameters. -/
theorem guardParamsOk_spec {R0 : InputRead} {T : Ty} (h : guardParamsOk R0 T = true) :
    ∀ A ∈ paramTys T, erase A = A ∧ totalTy R0.ctors R0.sorts A = true := by
  intro A hA
  have hA' : A ∈ paramTysOf T := by cases T <;> exact hA
  have h := List.all_eq_true.1 h A hA'
  simp only [Bool.and_eq_true] at h
  exact ⟨Inox.tyBeq_eq _ _ h.1, h.2⟩

/-- **Typed interpretations are of `GuardsRefined`**, where the input is total where the encoded input is, and the
oracle admits every closure of the program of the interpretations. -/
theorem guardsRefined_of {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {C : Coverage} {R0 Re : InputRead}
    {is : List Interpretation} [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hAA : O.AdmitsAll ({ R0 with interps := is } : InputRead).program)
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (htot : Re.total = true → R0.total = true) : GuardsRefined O C R0 Re is := by
  intro f T qs pts r c hf hi hk
  obtain ⟨hF, -, hRR⟩ := hit.2.2 f [] T hf [] qs pts r c hi rfl
  simp only [List.zip_nil_left, tyAt_nil] at hF hRR
  rcases (guardCheck_spec hk).1 with ht | ⟨T0, hT0, hp⟩
  · exact hRR (by simp only [InputRead.refinedAt, htot ht, Bool.true_or])
  · rw [hU f T hf, Option.some.injEq] at hT0
    subst hT0
    have hTW : O.TypingWF ({ R0 with interps := is } : InputRead).program :=
      { toAnswered := hTA, admits_iff := fun t v => ⟨fun _ => .inl hAA, fun _ => hAA t v⟩ }
    exact resultsRefined_of_params hO hTW hF (guardParamsOk_spec hp)

end Inox.BagInput
