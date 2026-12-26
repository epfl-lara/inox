/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardHoldsNA
public import Inox.Joined.InterpsHypsOf
public import Inox.BagInput.GuardedCaptured
public import Inox.Joined.FieldsClassCheck
import all Inox.Semantics

@[expose] public section

/-!
# The hypotheses of the agreement of answers across the guarded interpretations

At `Ask.collsNA` of the program of the stand-ins, which is that of the guarded interpretations too
(`standInProgram_guard`), evaluation agrees by steps from the program of the interpretations to that of the guarded
ones (`interpHyps_guard`) and back (`interpHyps_guard_back`), by the agreement of the guarded interpretations
(`interpsAgreeAt_guard`, `interpsAgreeAt_guard_back`), of which the guards hold (`guardHolds_collsNA`). The hypotheses
of `Oracle.DetC.interps` (`interpsHyps_guard`) and the agreement of the typings of the checked parameters
(`paramsAgree_guard`) follow, where the oracle admits alike in both programs, they accept the same tables, and the
fields of the constructors are in the class.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

/-- **The program of the stand-ins of the guarded interpretations is that of the interpretations.** -/
theorem standInProgram_guard (C : Input.Coverage) (R0 Re : InputRead) (is : List Interpretation) :
    standInProgram { R0 with interps := guardInterps C R0 Re is } = standInProgram { R0 with interps := is } := by
  simp only [standInProgram, guardInterps, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => standIn_guardInterp C R0 Re i

/-- `CollsIn` in one program is `CollsOk`. -/
theorem _root_.Inox.Joined.CollsIn.toOk {A : Ask} {O : Oracle} {P : Program} (h : CollsIn A O P P) : CollsOk A O P :=
  ⟨h.adt, h.setNil, h.setInsert, h.setFilter, h.bagNil, h.bagSet, h.mapNil, h.mapPut, h.mapWithout⟩

section
variable {O : Oracle} {C : Input.Coverage} {R0 Re : InputRead} {is : List Interpretation}

/-- **Evaluation agrees by steps from the program of the interpretations to that of the guarded ones**, at
`Ask.collsNA` of the program of the stand-ins. -/
theorem interpHyps_guard (hO : O.Sound) (hTA : O.Answered) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T) (htot : Re.total = true → R0.total = true) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk (standInProgram { R0 with interps := is }) GT) :
    InterpHyps (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is }) (standInNil R0) ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT := by
  have hEq := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
    (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program _) (pSs_program _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have hB := bodiesTyped_na hO.toSoundRest hid hit hL hIP
  have hAQ : ∀ f us ps pts r c, Interpretation.Interpretation f us ps pts r c ∈ is → AsmsOk (fun _ => False) c :=
    fun _ _ _ _ _ c hi => asmsOk_of_pure _ c (Nat.lt_succ_self _) (hIP _ _ _ _ _ _ hi).1
  have hGd := guardHolds_collsNA (C := C) (Re := Re) hO hTA hfna hsne hid hit hL hIP hU htot
  exact interpHyps_of hO (by unfold AlikeBut; rfl) (by unfold AlikeBut; rfl) (alikeBut_standInNil R0 is)
    (alikeBut_standInNil R0 _) (fun qa => collsIn_collsNA_with hO hEq qa)
    (fun qa => collsIn_collsNA_at rfl rfl hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq)
    (interpsTypedAt_collsNA hO hEq (interpsNA_of_pure hIP) hid hit hL) (fun _ n => interpsTypedAt_nil rfl n)
    (eqTyIn_noEqs rfl rfl (noEqs_of_sortsNoEq hsne))
    (fun qa qa' n hb => interpsAgreeAt_guard (Pu := (standInNil R0)) hB hAQ hGd qa qa' n hb)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (fun qa qa' n hb => interpsAgreeAt_guard_back (Pu := (standInNil R0)) hO hB hAQ hGd qa qa' n hb)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (asmsIn_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna)) hGT (fun _ _ h => tcva_standIn h)

/-- **Evaluation agrees by steps from the program of the guarded interpretations to that of the interpretations**, at
`Ask.collsNA` of the program of the stand-ins, where the guarded interpretations are declared, typed and pure, and
their lambdas pure. -/
theorem interpHyps_guard_back (hO : O.Sound) (hTA : O.Answered) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T) (htot : Re.total = true → R0.total = true)
    (hidG : InterpsDeclared { R0 with interps := guardInterps C R0 Re is }) (hitG : InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is })
    (hLG : O.LamsPure { R0 with interps := guardInterps C R0 Re is }) (hIPG : InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk (standInProgram { R0 with interps := is }) GT) :
    InterpHyps (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is }) (standInNil R0) ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program ({ R0 with interps := is } : InputRead).program GT := by
  have hsg := standInProgram_guard C R0 Re is
  have hEq := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
    (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program { R0 with interps := guardInterps C R0 Re is }) (pSs_program { R0 with interps := guardInterps C R0 Re is })
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := guardInterps C R0 Re is })) (standInProgram { R0 with interps := guardInterps C R0 Re is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := guardInterps C R0 Re is }) hfna) (interpsNA_standIn _)
  have hEqG : EqAlike O (standInProgram { R0 with interps := guardInterps C R0 Re is }) ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by rw [hsg]; exact hEq
  have hIT := interpsTypedAt_collsNA hO hEqG (interpsNA_of_pure hIPG) hidG hitG hLG
  rw [hsg] at hIT
  have hB := bodiesTyped_na hO.toSoundRest hid hit hL hIP
  have hAQ : ∀ f us ps pts r c, Interpretation.Interpretation f us ps pts r c ∈ is → AsmsOk (fun _ => False) c :=
    fun _ _ _ _ _ c hi => asmsOk_of_pure _ c (Nat.lt_succ_self _) (hIP _ _ _ _ _ _ hi).1
  have hGd := guardHolds_collsNA (C := C) (Re := Re) hO hTA hfna hsne hid hit hL hIP hU htot
  exact interpHyps_of hO (by unfold AlikeBut; rfl) (by unfold AlikeBut; rfl) (alikeBut_standInNil R0 _)
    (alikeBut_standInNil R0 is) (fun qa => collsIn_collsNA_with hO hEq qa)
    (fun qa => collsIn_collsNA_at rfl rfl hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq)
    hIT (fun _ n => interpsTypedAt_nil rfl n)
    (eqTyIn_noEqs rfl rfl (noEqs_of_sortsNoEq hsne))
    (fun qa qa' n hb => interpsAgreeAt_guard_back (Pu := (standInNil R0)) hO hB hAQ hGd qa' qa n hb)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (fun qa qa' n hb => interpsAgreeAt_guard (Pu := (standInNil R0)) hB hAQ hGd qa' qa n hb)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (asmsIn_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna)) hGT
    (fun _ _ h => by have := tcva_standIn (R := { R0 with interps := guardInterps C R0 Re is }) h; rw [hsg] at this; exact this)

/-- The collections of evaluation in the program of the interpretations are of `Ask.collsNA`, with any answers. -/
theorem collsOk_guard_of (hO : O.Sound) (hsne : sortsNoEq R0 = true) (is' : List Interpretation) (qa : Question → Bool) :
    CollsOk (Ask.collsNA O (standInProgram { R0 with interps := is })) (O.withAnswers qa) ({ R0 with interps := is' } : InputRead).program :=
  (collsIn_collsNA_at (P := standInProgram { R0 with interps := is }) (P' := ({ R0 with interps := is' } : InputRead).program) rfl rfl hO
    (Oracle.soundRest_withAnswers hO.toSoundRest qa) (eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne (pCs_standInProgram _)
      (pSs_standInProgram _) (pCs_program { R0 with interps := is' }) (pSs_program { R0 with interps := is' }))).toOk

/-- **The typings of the checked parameters agree across the guarded interpretations**, at `Ask.collsNA` of the
program of the stand-ins, where the oracle admits alike in both programs, they accept the same tables, the fields of
the constructors are in the class (`fields_of_check`), and `Ask.collsNA` asks of the values that the semantics captures and of bags what
the semantics does. -/
theorem paramsAgree_guard (hO : O.Sound) (hTA : O.Answered) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T) (htot : Re.total = true → R0.total = true)
    (hidG : InterpsDeclared { R0 with interps := guardInterps C R0 Re is }) (hitG : InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is })
    (hLG : O.LamsPure { R0 with interps := guardInterps C R0 Re is }) (hIPG : InterpsPure ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program)
    [AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions))]
    [AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions))]
    [AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions))]
    [AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions))]
    (hGT : ∀ GT, GTOk ({ R0 with interps := is } : InputRead).program GT → ∃ GT', InstAgree GT GT' ∧ GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT') (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT → GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hadm : ∀ t v, Inox.Semantics.admitted O ({ R0 with interps := is } : InputRead).program t v = Inox.Semantics.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v)
    (hfields : ∀ (is₁ is₂ : List Interpretation) c c' s fps s3 tparams inv eqf args tenv,
      lookup_ctor R0.ctors c = .Ok (.Constructor c' s fps) →
      lookup_sort R0.sorts s = .Ok (.Sort s3 tparams inv eqf) →
      tcvTy R0.sorts (tcvSorts R0.ctors R0.sorts) (erase (Intended.resolveT tenv (.ADTType s args))) = true →
      TyCs O ({ R0 with interps := is₁ } : InputRead).program ({ R0 with interps := is₂ } : InputRead).program (Ask.collsNA O (standInProgram { R0 with interps := is }))
        (.Env tenv []) args →
      ParamsC O ({ R0 with interps := is₁ } : InputRead).program ({ R0 with interps := is₂ } : InputRead).program (Ask.collsNA O (standInProgram { R0 with interps := is }))
        (.Env (bind_types tparams args tenv) []) fps) :
    ParamsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (paramsPok R0.ctors R0.sorts (queryGT R0)) := by
  have hGTq := gtOk_gtOfU hO.toSoundRest hid hit hU (.PropAnd R0.query)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_of_pure hIP)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := guardInterps C R0 Re is }) hfna) (interpsNA_of_pure hIPG)
  exact paramsAgree_of_steps (fs := R0.funs) (cs := R0.ctors) (ss := R0.sorts) (is := is)
    (is' := guardInterps C R0 Re is) (eq := if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (ft := if R0.total then .TotalFunctions else .PartialFunctions)
    (interpHyps_guard hO hTA hfna hsne hid hit hL hIP hU htot hGTq)
    (interpHyps_guard_back hO hTA hfna hsne hid hit hL hIP hU htot hidG hitG hLG hIPG hGTq)
    (collsOk_guard_of (is := is) hO hsne is) (collsOk_guard_of (is := is) hO hsne (guardInterps C R0 Re is)) hTA hGT (fun GT h => ⟨GT, instAgree_refl GT, hGT' GT h⟩) hadm hfields

/-- `paramsAgree_guard`, where the semantics keeps what it admits in both programs: `Ask.collsNA` asks of the values
that the semantics captures and of bags what the semantics does (`admitsCaptured_collsNA_input`,
`admitsBags_collsNA_input`). -/
theorem paramsAgree_guard_input (hO : O.Sound) (hTA : O.Answered) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T) (htot : Re.total = true → R0.total = true)
    (hitG : InputRead.InterpsTyped O { R0 with interps := guardInterps C R0 Re is })
    (hLG : O.LamsPure { R0 with interps := guardInterps C R0 Re is })
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program] [KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hGT : ∀ GT, GTOk ({ R0 with interps := is } : InputRead).program GT → ∃ GT', InstAgree GT GT' ∧ GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT') (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT → GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hadm : ∀ t v, Inox.Semantics.admitted O ({ R0 with interps := is } : InputRead).program t v = Inox.Semantics.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v)
    (hfc : fieldsClassCheck R0.ctors R0.sorts = true) :
    ParamsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program
      (paramsPok R0.ctors R0.sorts (queryGT R0)) := by
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) := admitsCaptured_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    admitsCaptured_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have : AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) := admitsBags_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    admitsBags_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  exact paramsAgree_guard hO hTA hfna hsne hid hit hL hIP hU htot (interpsDeclared_guardInterps hid) hitG hLG
    (interpsPure_guardInterps hIP) hGT hGT' hadm (fun _ _ => fields_of_check hfc)

/-- **The hypotheses of `Oracle.DetC.interps` from the program of the interpretations to that of the guarded ones**,
at `Ask.collsNA` of the program of the stand-ins (`InterpsHyps.ofSteps`, `interpHyps_guard`), where the semantics
keeps what it admits in both programs, the lambdas of the guarded input are pure, the oracle admits alike in both
programs, the tables of the guarded program are tables of the program, and the fields of the constructors are in the
class. -/
theorem interpsHyps_guard_input (hO : O.Sound) (hTA : O.Answered) (hfna : funsNoAsm R0 = true)
    (hsne : sortsNoEq R0 = true) (hid : InterpsDeclared { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hL : O.LamsPure { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program) (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (htot : Re.total = true → R0.total = true) (hLG : O.LamsPure { R0 with interps := guardInterps C R0 Re is })
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program] [KeepsAdmitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program]
    (hGT' : ∀ GT, GTOk ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program GT → GTOk ({ R0 with interps := is } : InputRead).program GT)
    (hadm : ∀ t v, Inox.Semantics.admitted O ({ R0 with interps := is } : InputRead).program t v = Inox.Semantics.admitted O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program t v)
    (hfc : fieldsClassCheck R0.ctors R0.sorts = true) :
    InterpsHyps O R0.funs R0.ctors R0.sorts is (guardInterps C R0 Re is)
      (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R0.total then .TotalFunctions else .PartialFunctions) (Ask.collsNA O (standInProgram { R0 with interps := is })) := by
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) := admitsCaptured_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsCaptured (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    admitsCaptured_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have : AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) := admitsBags_collsNA_input hO.toSoundRest rfl rfl hL hsne
  have : AdmitsBags (Ask.collsNA O (standInProgram { R0 with interps := is })) O (.Program R0.funs R0.ctors R0.sorts (guardInterps C R0 Re is) (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    admitsBags_collsNA_input (R := { R0 with interps := guardInterps C R0 Re is }) hO.toSoundRest rfl rfl hLG hsne
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (.Program R0.funs R0.ctors R0.sorts is (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality) (if R0.total then .TotalFunctions else .PartialFunctions)) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_of_pure hIP)
  exact InterpsHyps.ofSteps (A' := (Ask.collsNA O (standInProgram { R0 with interps := is }))) (fs := R0.funs) (cs := R0.ctors) (ss := R0.sorts) (is := is)
    (is' := guardInterps C R0 Re is) (eq := if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (ft := if R0.total then .TotalFunctions else .PartialFunctions)
    (interpHyps_guard hO hTA hfna hsne hid hit hL hIP hU htot (GT := []) gtOk_nil)
    (collsOk_guard_of (is := is) hO hsne is) hTA (fun GT h => ⟨GT, instAgree_refl GT, hGT' GT h⟩) (fun _ _ h => h) hadm (fields_of_check hfc)

end

end Inox.BagInput
