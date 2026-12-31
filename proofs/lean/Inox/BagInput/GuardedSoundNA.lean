/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedSound
import all Inox.Semantics

@[expose] public section

/-!
# The parts of `hq_guarded` at `Ask.collsNA` that don't depend on the guards

At `Ask.collsNA` of the program of the stand-ins `P0` and at the program of the stand-ins of no interpretations `Pu`:
evaluation in `Pu` makes closures as `Ask.collsNA` of `P0` asks (`evalAdmits_collsNA_at`), and so do the operations on
collections, with the values typed in `Pu` (`collsIn_collsNA_at`); the interpretations of the input are typed in `P0`
where their bodies come to no assumption (`interpsTypedAt_collsNA`), which they do where they are pure
(`interpsNA_of_pure`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

/-- `interpsTypedAt_standIn` at `Ask.collsNA`, where the bodies of the interpretations come to no assumption and the
program and that of the stand-ins compare values alike. -/
theorem interpsTypedAt_collsNA {O : Oracle} (hO : O.Sound) {R : InputRead}
    [EvalAdmits (Ask.collsNA O (standInProgram R)) (standInProgram R)]
    (hEq : EqAlike O (standInProgram R) R.program) (hIN : InterpsNA R.program) (hid : InterpsDeclared R)
    (hit : InputRead.InterpsTyped O R) (hL : O.LamsPure R) :
    ∀ qa n, InterpsTypedAt (Ask.collsNA O (standInProgram R)) (standInProgram R) (O.withAnswers qa) R.program n :=
  interpsTypedAt_standIn hO (collsIn_collsNA_with hO hEq)
    (fun _ _ _ _ _ _ _ _ _ _ hl => lamsOk_collsNA (hIN _ _ _ _ _ _ _ _ hl)) hid hit hL

/-- The bodies of pure expressions come to no assumption: `pure_expr` is false at assumptions. -/
theorem asmsOk_of_pure {ss : List ADTSort} : ∀ s, ∀ e : Expr, sizeOf e < s → pure_expr ss e = true →
    AsmsOk (fun _ => False) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs h
    cases e
    case PropAssume => simp [pure_expr] at h
    case Let x v b =>
      unfold AsmsOk
      simp only [pure_expr, Bool.and_eq_true] at h
      simp at hs
      exact ⟨ih v (by omega) h.1, ih b (by omega) h.2⟩
    case Lambda ps b =>
      unfold AsmsOk
      simp only [pure_expr, Bool.and_eq_true] at h
      simp at hs
      exact ih b (by omega) h.2
    all_goals
      unfold AsmsOk
      intro a ha
      exact ih a (by have := sizeOf_valKid ha; omega) (pure_kid h ha)

/-- The bodies of pure interpretations come to no assumption. -/
theorem interpsNA_of_pure {P : Program} (h : InterpsPure P) : InterpsNA P := by
  intro f ts f' us ps pts r body hl
  obtain ⟨hm, -⟩ := lookup_interpretation_mem hl
  exact asmsOk_of_pure _ body (Nat.lt_succ_self _) (h _ _ _ _ _ _ hm).1

/-- **`hq_guarded` with the parts that don't depend on the guards**: the evaluation in the program of the stand-ins of
no interpretations, its collections, and the typings of the interpretations, which are pure. -/
theorem hq_guarded_na {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {R0 : InputRead} {is is' : List Interpretation}
    (hqk : queryGuardOk R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program)
    (hAd : ∀ T v, Ask.admitted O ({ R0 with interps := is } : InputRead).program T v →
      Ask.collsNA O (standInProgram { R0 with interps := is }) T v)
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
  have hEq := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
    (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program _) (pSs_program _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  exact hq_guarded hO hTA hqk hsne hid hit hU hTWF hAd
    (fun qa => collsIn_collsNA_at rfl rfl hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq)
    (interpsTypedAt_collsNA hO hEq (interpsNA_of_pure hIP) hid hit hL) hI hI' hpa

end Inox.BagInput
