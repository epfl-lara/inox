/- Copyright 2009-2026 EPFL, Lausanne -/
module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Linked
public import Inox.BagInput.QuantPremises
public import Inox.BagInput.GuardedInput
public import Inox.Joined.FnLink
public import Inox.Joined.OfTyAll
public import Inox.BagInput.CongruentVars
import all Inox.Semantics

@[expose] public section

/-!
# The theorem of the checker for any typed interpretations

`no_solution_of_admCheck` asks the interpretations of the functions that `guardCheck` accepts to check the
refinements of their results (`GuardsOk`). Here, for any typed interpretations `is`, it is applied to
`guardInterps C R0 Re is`, which check them:

`GuardTransfer` gives an oracle under which the guarded interpretations are typed and solutions of the input with
`is` are solutions with the guarded ones.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- An interpretation of a type of functions has as many parameters as the type. -/
theorem interp_length_of_typed {O : Oracle} (hO : O.Sound) {R : InputRead} (hit : InputRead.InterpsTyped O R)
    {f : Id} {T : Ty} (hT : unintTyOf R f = some T) (hA : isArrow T = true) {qs : List Id} {pts : List Ty} {r : Ty}
    {c : Expr} (hl : lookup_interpretation R.interps f [] = .Ok (.Interpretation f [] qs pts r c)) :
    qs.length = (paramTysOf T).length := by
  have ht := hit.2.2 f [] T (unintTyOf_mem hT) [] qs pts r c (lookup_interpretation_mem hl).1 rfl
  simp only [List.zip_nil_right, Inox.Joined.tyAt_nil] at ht
  have hf := ht.1
  rw [interpClosure_arrow hA] at hf
  have hlq : (param_types (interpParams qs (erase_all (paramTysOf T)))).length = qs.length := by
    rw [← length_param_ids_types, param_ids_interpParams]
  cases T <;> simp only [isArrow, Bool.false_eq_true] at hA
  · obtain ⟨⟨ps, b, e, he, hr⟩, -⟩ := hf.2
    cases he
    have := congrArg List.length hr
    simp only [env_types, resolve_all_nil hO, Joined.erase_all_length] at this
    rw [hlq] at this
    simpa [paramTysOf] using this
  · rename_i ps U
    obtain ⟨⟨ps', b, e, he, hr⟩, -⟩ := hf.2
    cases he
    have := congrArg List.length hr
    have hel : ∀ l : List Param, (erase_params l).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons q l ih => cases q; simp only [erase_params, List.length_cons, ih]
    simp only [env_types, resolve_all_nil hO, resolve_params_nil hO, Joined.erase_all_length, hel] at this
    rw [hlq] at this
    rw [this]
    simp only [paramTysOf]
    have key : ∀ l : List Param, l.length = (param_types l).length := by
      intro l
      induction l with
      | nil => rfl
      | cons q l ih => cases q; simp [param_types, ih]
    exact key ps

/-- Where the input has typed interpretations, those that `guardInterps` makes of them check the refinements that
`GuardsOk` asks for. -/
theorem guardsOk_guardInterps {O : Oracle} (hO : O.Sound) {C : Coverage} {R0 Re : InputRead} {is : List Interpretation}
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) :
    GuardsOk C { R0 with interps := guardInterps C R0 Re is } Re := by
  refine guardInterps_ok fun f T' qs pts r c hg hT' hl => ?_
  obtain ⟨-, -, -, T, T1', y, B, B', p, p', ks, k, hT, hT1', -, -, -, hA, -, hxs, hlen, -⟩ := guardCheck_spec hg
  rw [hT'] at hT1'; cases hT1'
  rw [hxs, hlen]
  exact interp_length_of_typed hO hit (R := { R0 with interps := is }) hT hA hl

/-- No uninterpreted function of the encoded input `Re` is one whose interpretations are to check the refinements of
their results (`guardCheck`): then `GuardsOk` holds of any interpretations (`guardsOk_unguarded`). The inputs that this
refuses need `GuardTransfer`. -/
def unguarded (C : Coverage) (R0 Re : InputRead) : Bool :=
  Re.unintTys.all fun e => !guardCheck C R0 Re e.1

theorem guardsOk_unguarded {C : Coverage} {R0 Re : InputRead} (h : unguarded C R0 Re = true)
    (is : List Interpretation) : GuardsOk C { R0 with interps := is } Re := by
  intro f hg T' y B' p' hT
  have := List.all_eq_true.1 h _ (unintTyOf_mem hT)
  exact absurd ((guardCheck_interps_l C R0 Re is f ▸ hg : guardCheck C R0 Re f = true).symm.trans (by simpa using this)) (by decide)

/-- What the theorem of the checker asks of the guarded interpretations of `is`: an oracle with
the properties that it asks of the oracle, under which the guarded interpretations are typed, of the declared types,
pure or as `QuantInterpsOk` asks, and fit the signatures, and under which the solutions of the input with `is` are solutions of the input with
the guarded interpretations. -/
def GuardTransfer (O : Oracle) (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop :=
  ∃ O' : Oracle, O'.Sound ∧ O'.Respects ∧ O'.ExtCoherent ∧ O'.Answered ∧ (∀ Q, O'.AdmitsAll Q) ∧
    (∀ P, LamsListed O' P (genSig P)) ∧
    InterpsDeclared { R0 with interps := guardInterps C R0 Re is } ∧
    (InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program ∨
      QuantInterpsOk C R0 Re (guardInterps C R0 Re is)) ∧
    InputRead.SigsFit { R0 with interps := guardInterps C R0 Re is } ∧
    InputRead.InterpsTyped O' { R0 with interps := guardInterps C R0 Re is } ∧
    ∀ vs, InputSolution O { R0 with interps := is } vs →
      InputSolution O' { R0 with interps := guardInterps C R0 Re is } vs

/-- **The input of a certificate that `varsOf` and `admCheck` accept has no solution, whatever its interpretations are
where they are typed and `GuardTransfer` holds of them, where the encoded input has none** for typed interpretations of
its uninterpreted functions, under the oracles that admit every function that evaluation makes. This is at the
guarded interpretations of `GuardTransfer`. -/
theorem no_solution_of_admCheck_any {O : Oracle} (hO : O.Sound)
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (is : List Interpretation)
    (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hX : GuardTransfer O C R0 Re is)
    (hno : ∀ js : List Interpretation, ∀ O1 : Oracle, O1.Sound → O1.Respects → O1.ExtCoherent → (∀ Q, O1.TypingWF Q) →
      KeepsAdmitted O1 (withInterps C { R0 with interps := js } Re).program →
      InputRead.InterpsTyped O1 (refinedIn C { R0 with interps := js } (withInterps C { R0 with interps := js } Re)) →
      InputRead.SigsFit (withInterps C { R0 with interps := js } Re) → (exactFns C = [] → ∀ Q, O1.NoOpaque Q) →
      (exactFns C ≠ [] → O1.AdmitsLams (withInterps C { R0 with interps := js } Re).program
        (admEntries C R0 (withMerges C Re) ++ (withMerges C Re).constEntries) ∧
        O1.TypesLams (withInterps C { R0 with interps := js } Re).program (typedEnc C R0 Re)) →
        ∀ vs, ¬ InputSolution O1 (withInterps C { R0 with interps := js } Re) vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  obtain ⟨O', h1, h2, h3, h4, h5, h6, hid', hIP', hfit', hit', hs⟩ := hX
  intro vs hv
  rcases hIP' with hIP' | hq
  · exact no_solution_of_admCheck h1 h2 h3 h4 h5 h6 h hK _ hid' hIP' hfit' hit' (guardsOk_guardInterps hO hit)
      (hno (guardInterps C R0 Re is)) vs (hs vs hv)
  · exact no_solution_of_admCheckQI h1 h2 h3 h4 h5 h6 h hK _ hid' hq hfit' hit' (guardsOk_guardInterps hO hit)
      (hno (guardInterps C R0 Re is)) vs (hs vs hv)

/-- **`no_solution_of_admCheck_any` where the encoded input only has no congruent solutions**: where the
variables of the encoded input are of types of `congruentTysB`, its solutions are congruent wherever the
representations of its quotients make values of their types in the empty environment
(`congruentValues_of_solution`), so that `hno` only has to refute those. The oracle admits
every closure (`exactFns`). -/
theorem no_solution_of_admCheck_congruent {O : Oracle} (hO : O.Sound)
    {certificate : Logos.Sexp} {R0 Re : InputRead} {L : BagLink} {C : Coverage}
    (h : varsOf certificate R0 Re = some (L, C)) (hK : admCheck L C R0 Re = true) (hx : exactFns C = [])
    (is : List Interpretation) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hX : GuardTransfer O C R0 Re is)
    (hck : congruentTysB Re.program (Re.vars.map fun p => Re.tyOf p.1 p.2) = true)
    (hno : ∀ js : List Interpretation, ∀ O1 : Oracle, O1.Sound → O1.Respects → O1.ExtCoherent → (∀ Q, O1.TypingFull Q) →
      KeepsAdmitted O1 (withInterps C { R0 with interps := js } Re).program →
      InputRead.InterpsTyped O1 (refinedIn C { R0 with interps := js } (withInterps C { R0 with interps := js } Re)) →
      InputRead.SigsFit (withInterps C { R0 with interps := js } Re) →
        ∀ vs, (RepsOk O1 (withInterps C { R0 with interps := js } Re).program →
          InputRead.CongruentValues O1 (withInterps C { R0 with interps := js } Re) vs) →
          ¬ InputSolution O1 (withInterps C { R0 with interps := js } Re) vs) :
    ∀ vs, ¬ InputSolution O { R0 with interps := is } vs := by
  have hck' : ∀ js, congruentTysB (withInterps C { R0 with interps := js } Re).program
      ((withInterps C { R0 with interps := js } Re).vars.map fun p =>
        (withInterps C { R0 with interps := js } Re).tyOf p.1 p.2) = true := fun js => by
    refine (congruentTysB_congr ?_ ?_ ?_ _).trans hck <;> rfl
  exact no_solution_of_admCheck_any hO h hK is hit hX
    fun js O1 h1 h2 h3 h4 h5 h6 h7 h8 _ vs hs => hno js O1 h1 h2 h3 (fun Q => { h4 Q with noOpaque := h8 hx Q }) h5 h6 h7 vs
      (fun hRC => congruentValues_of_solution h1 h2 (h4 _) (hck' js) hRC hs) hs

end Inox.BagInput
