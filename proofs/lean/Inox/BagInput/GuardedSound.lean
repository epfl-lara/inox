/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedObligations
import all Inox.Semantics

@[expose] public section

/-!
# The guarded interpretations from the checks

The parts of `hq_of_parts` that the checks next to guards give: in the program of the stand-ins, whose functions
assume nothing (`funsNoAsm`) and whose interpretations are stand-ins, evaluation makes closures as `Ask.collsNA` asks;
without equalities of sorts (`sortsNoEq`), the typings of values of the program of the stand-ins and those of the
program of the stand-ins of no interpretations agree (`eqTyIn_noEqs`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

theorem sortEq_false_of_noEqs {ss : List ADTSort} (h : noEqs ss = true) (s : Id) : Inox.Joined.sortEq ss s = false := by
  unfold Inox.Joined.sortEq
  split
  · next hl => rw [lookup_sort_noEqs h hl]; rfl
  · rfl

/-- Programs of the same constructors and sorts, without equalities of sorts, type values alike. -/
theorem eqTyIn_noEqs {A : Ask} {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P')
    (h : noEqs (pSs P) = true) : EqTyIn A P P' :=
  eqTyIn_of_plain (S := fun _ => False)
    ⟨hc, hs, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
      fun _ _ _ _ h => h.elim, fun _ _ h => h, fun h => h, fun _ _ _ h => h.elim⟩
    (fun _ _ _ _ he => by rw [sortEq_false_of_noEqs h] at he; cases he)

/-- The functions of the program of the stand-ins assume nothing, where those of the input don't. -/
theorem funsNA_standIn {R : InputRead} (h : funsNoAsm R = true) : FunsNA (standInProgram R) :=
  fun _ _ _ _ _ _ _ hl => funsNoAsm_spec h (lookup_fun_mem' hl)

/-- The stand-ins assume nothing. -/
theorem interpsNA_standIn (R : InputRead) : InterpsNA (standInProgram R) := by
  intro f ts f' us ps pts r body hl
  obtain ⟨hm, -⟩ := lookup_interpretation_mem hl
  change _ ∈ R.interps.map standIn at hm
  obtain ⟨i, -, e⟩ := List.mem_map.1 hm
  obtain ⟨g, us0, ps0, pts0, r0, c0⟩ := i
  simp only [standIn, Interpretation.Interpretation.injEq] at e
  obtain ⟨-, -, -, -, -, rfl⟩ := e
  exact noAsm_sound _ _ (Nat.lt_succ_self _) (by simp [Joined.noAsm, valKids])

/-- The program of the stand-ins of no interpretations, the program of the unguarded evaluation of `hq_of_parts`. -/
abbrev standInNil (R0 : InputRead) : Program := standInProgram { R0 with interps := [] }

theorem alikeBut_standInNil (R0 : InputRead) (is : List Interpretation) :
    AlikeBut (standInNil R0) ({ R0 with interps := is } : InputRead).program := rfl

/-- In a program without interpretations, the tables have no instance of an interpretation, so the calls of
interpretations agree vacuously. -/
theorem interpsAgree_nil {A : Ask} {P : Program} (h : pIs P = []) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle)
    (P₂ : Program) : InterpsAgree A P O₁ P₁ O₂ P₂ := by
  intro GT hGT f tps Ts U hf
  obtain ⟨_, _, _, _, _, _, hl, -⟩ := findInterp_sig hGT hf
  rw [h] at hl; simp [lookup_interpretation] at hl

/-- **The truth of the queries carries from the interpretations to others**, where the checks next to guards hold
(`queryGuardOk`, `sortsNoEq`) and `Ask.collsNA` asks for what the semantics admits (`hAd`): `hq_of_parts` at `Ask.collsNA` of the program of the stand-ins and at the program of
the stand-ins of no interpretations, with what these checks give. -/
theorem hq_guarded {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {R0 : InputRead} {is is' : List Interpretation}
    (hqk : queryGuardOk R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    [EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0)]
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program)
    (hAd : ∀ T v, Ask.admitted O ({ R0 with interps := is } : InputRead).program T v →
      Ask.collsNA O (standInProgram { R0 with interps := is }) T v)
    (hCU : ∀ qa, CollsIn (Ask.collsNA O (standInProgram { R0 with interps := is })) (O.withAnswers qa).unguarded
      (standInNil R0) ({ R0 with interps := is } : InputRead).program)
    (hIT : ∀ qa n, InterpsTypedAt (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n)
    (hI : ∀ qa qa' n, EvAgreeBelow (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) (standInNil R0) (fun _ => False) (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program n →
      InterpsAgreeAt (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) (O.withAnswers qa)
        ({ R0 with interps := is } : InputRead).program (O.withAnswers qa') ({ R0 with interps := is' } : InputRead).program n)
    (hI' : ∀ qa qa' n, EvAgreeBelow (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) (standInNil R0) (fun _ => False) (O.withAnswers qa')
        ({ R0 with interps := is' } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n →
      InterpsAgreeAt (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) (O.withAnswers qa')
        ({ R0 with interps := is' } : InputRead).program (O.withAnswers qa) ({ R0 with interps := is } : InputRead).program n)
    (hpa : ParamsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) O
      (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := is' } : InputRead).program (paramsPok R0.ctors R0.sorts (queryGT R0))) :
    ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := is' } : InputRead).program n (.Env [] bs) q = .Ok true := by
  have hfna := queryGuardOk_noAsm hqk
  obtain ⟨-, -, hqc⟩ := queryGuardOk_spec hqk
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have hGT := gtOk_gtOfU hO.toSoundRest hid hit hU (.PropAnd R0.query)
  exact hq_of_parts hO hTA hTWF
    (collsIn_collsNA_with hO (eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
      (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program _) (pSs_program _)))
    (alikeBut_standInNil R0 is) (alikeBut_standInNil R0 is')
    (eqTyIn_noEqs rfl rfl (noEqs_of_sortsNoEq hsne)) hCU hIT (fun _ n => interpsTypedAt_nil rfl n) hI
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n) hI' (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (asmsIn_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna)) (GT := queryGT R0) hGT hpa hqc
    (queryGuardOk_hok hqk is)
    (fun _ _ _ h => tcva_mono hAd h)

end Inox.BagInput
