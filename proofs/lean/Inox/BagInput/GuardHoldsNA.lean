/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedAnswers
public import Inox.BagInput.GuardedSteps
public import Inox.BagInput.AdmittedOfCollsNA
import all Inox.Semantics

@[expose] public section

/-!
# The guards hold at `Ask.collsNA`

`GuardHolds` at `Ask.collsNA` of the program of the stand-ins (`guardHolds_collsNA`): a result of the body of a
guarded interpretation, with any answers, is one with the oracle's own answers (`eval_answers_iff`); there, at
arguments that the semantics admits (`tcvl_guarded_admitted`), it is refined (`ResultsRefined`), so the guard holds of
it (`guard_of_resultsRefined`); the guard, which calls no interpretation, evaluates alike with any answers and in
the program of the guarded interpretations (`guard_evIs`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

/-- The values of a guard are Booleans, with any answers, at values of the types of its variables. -/
theorem guard_bool {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hF : FunsNA ({ R with interps := [] } : InputRead).program) (hs : noEqs R.sorts = true)
    {y : Id} {U : Ty} {xs : List Id} {ts : List Ty} {p : Expr} (hg : guardTyped R y U xs ts p = true)
    (hlt : xs.length = ts.length) {v : Value} {ws : List Value} (hlw : xs.length = ws.length)
    (hvs : TCVLA (Ask.collsNA O ({ R with interps := [] } : InputRead).program)
      ({ R with interps := [] } : InputRead).program (erase_all (erase U :: ts)) (v :: ws))
    (is : List Interpretation) (qa : Question → Bool) {k : Int} {w : Value}
    (h : eval (O.withAnswers qa) ({ R with interps := is } : InputRead).program true k
      (.Env [] (.Binding y v :: bindsOf xs ws)) p = .Ok w) : ∃ b, w = .BoolV b := by
  obtain ⟨hpp, hai, hio, hty⟩ := guardTyped_spec hg
  have hbs : bind_all (y :: xs) (v :: ws) = .Ok (.Binding y v :: bindsOf xs ws) := by
    rw [bind_all_eq_bindsOf (by simp [hlw])]; rfl
  have hE := ctxV_bind (Ts := erase U :: ts) (ctxV_nil (A := Ask.collsNA O ({ R with interps := [] } : InputRead).program)
    (P := ({ R with interps := [] } : InputRead).program) (vs := [])) hvs hbs
  have hBd := CtxBound.bind (Γ := []) (vs := []) (b := p) (Ts := erase U :: ts)
    (by simp [hlt]) hbs fun x _ _ => by simp [ibVarTy, lookup_var]
  simp only [append_env_nil, List.append_nil] at hE hBd
  have hGT : GTOk ({ R with interps := [] } : InputRead).program (instL (guardInsts R p)) :=
    gtOk_defined (gtOk_of_instances_ok hio) (instL_defined hai) rfl rfl rfl
  have hok : tcE (pCs ({ R with interps := [] } : InputRead).program) (pSs ({ R with interps := [] } : InputRead).program)
      (instL (guardInsts R p)) [] ((y :: xs).zip (erase U :: ts)) p = some .BooleanType := by
    have hty := (type_of_eq R.funs R.ctors R.sorts R.interps _ _ (guardInsts R p) (sizeOf p + 1) p (by omega) [] _).symm.trans hty
    have e : ctxL (.Param y (erase U) :: zip_params xs ts) = (y :: xs).zip (erase U :: ts) := by
      rw [List.zip_cons_cons, ← ctxL_zip]; rfl
    rw [e] at hty
    simpa [optTyIs, InputRead.program, pCs, pSs] using hty
  have hA : AsmsOk (fun _ => False) p := asmsOk_of_pure _ p (Nat.lt_succ_self _) hpp
  have hIN : InterpsNA ({ R with interps := [] } : InputRead).program := fun _ _ _ _ _ _ _ _ hl => by
    simp [InputRead.program, pIs, lookup_interpretation] at hl
  have : EvalAdmits (Ask.collsNA O ({ R with interps := [] } : InputRead).program)
      ({ R with interps := [] } : InputRead).program := evalAdmits_collsNA hF hIN
  have hEq : EqAlike O ({ R with interps := [] } : InputRead).program ({ R with interps := is } : InputRead).program :=
    eqAlike_of_noEqs hO.toSoundRest rfl rfl hs
  have : CollsIn (Ask.collsNA O ({ R with interps := [] } : InputRead).program) (O.withAnswers qa)
      ({ R with interps := [] } : InputRead).program ({ R with interps := is } : InputRead).program :=
    collsIn_collsNA_with hO hEq qa
  exact tcva_bool_shape (tcvIn_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa) (by unfold AlikeBut; rfl) k
    (interpsTypedAt_nil rfl k) _ hGT [] _ p _ [] _ [] _ hok (lamsAt_collsNA hA) rooted_self hE hBd tyAgree_nil w h)

/-- **The guards hold at `Ask.collsNA`** of the program of the stand-ins, where the interpretations are declared, typed
and pure, their lambdas pure, the functions come to no assumption, no sort has an equality of its own, and the input is
total where the encoded input is. -/
theorem guardHolds_collsNA {O : Oracle} {C : Input.Coverage} {R0 Re : InputRead} {is : List Interpretation}
    (hO : O.Sound) (hTW : O.Answered) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (htot : Re.total = true → R0.total = true) :
    GuardHolds O C R0 Re is (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program
      ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program := by
  intro qa qb GT f Ts U qs pts r c T' y B q xs v hGT hf hx hl hk hT' hr hlq hv
  obtain ⟨hte, -, -, T1, T1', y1, B1, B1', p, p', ks, k, hT1, hT1', hr1, hr1', -, hA, -, hxs, hl1, -, -, -, hfp, -,
    -, -, -, -, hgt, -⟩ := guardCheck_spec hk
  rw [hT', Option.some.injEq] at hT1'
  subst hT1'
  rw [hr, Ty.RefinementType.injEq] at hr1'
  obtain ⟨rfl, -, -⟩ := hr1'
  rw [hxs] at hlq ⊢
  rw [resGuard_eq hT1 hr1]
  -- the interpretation and its declared type
  obtain ⟨-, -, hi⟩ := lookup_interpretation_spec hl
  obtain ⟨tparams, T, hT, htl, hpts, hrt⟩ := hid _ _ _ _ _ _ hi
  have htp : tparams = [] := List.eq_nil_of_length_eq_zero (by simpa using htl)
  subst htp
  have hTT := hU f T hT
  rw [hT1, Option.some.injEq] at hTT
  subst hTT
  simp only [List.zip_nil_left, tyAt_nil] at hpts hrt
  obtain ⟨-, -, hRR⟩ := hit.2.2 f [] T1 hT [] qs pts r c hi rfl
  simp only [List.zip_nil_left, tyAt_nil] at hRR
  have hRR := hRR (htot hte)
  -- the signature of the instance
  obtain ⟨f0, us0, ps0, pts0, r0, b0, hl0, hlen0, hts0, hu0⟩ := findInterp_sig hGT hf
  have hl' := lookup_interpretation_map_of interpKey_standIn hl
  have hl0' : lookup_interpretation (is.map standIn) f [] = .Ok (.Interpretation f0 us0 ps0 pts0 r0 b0) := hl0
  rw [hl'] at hl0'
  simp only [standIn, Result.Ok.injEq, Interpretation.Interpretation.injEq] at hl0'
  obtain ⟨-, -, rfl, rfl, rfl, -⟩ := hl0'
  rw [freshNames_length] at hlen0
  have hxs' := hx
  rw [hts0, hpts] at hxs'
  have hxa := tcvl_guarded_admitted hO.toSoundRest hk hT1 hxs'
  have hlx : qs.length = xs.length := by rw [hlen0, ← erase_all_len]; exact tcvl_length hx
  -- the body, and the agreement of the input with itself
  obtain ⟨GT', hGT', -, hok, -, hAc⟩ := bodies_standIn_na hO.toSoundRest hid hit hL hIP GT hGT f [] Ts U hf _ _ _ _ _ _ hl
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have H := interpHyps_self hO hfna hsne hid hit hL hIP hGT'
  -- the result of the body with the oracle's own answers
  obtain ⟨k0, hk0⟩ := hv
  have hvT := eval_answers_typed H hGT' hlx hlen0 hx hok hAc qa k0 v hk0
  obtain ⟨n1, hn1⟩ := (eval_answers_iff H hGT' hlx hlen0 hx hok hAc qa O.answer (.Ok v) (by simp)).1 ⟨k0, hk0⟩
  rw [← Inox.QEquiv.eval_with_eq] at hn1
  have hn1' := Inox.Bridge.Le.ok (Inox.BridgeWith.eval_mono_all hO (le_max_left n1 0) _ _) hn1
  have happ : apply O ({ R0 with interps := is } : InputRead).program true (max n1 0 + 1)
      (interpClosure T1 qs c) xs = .Ok v := by
    rw [interpClosure_eq, ← apply_with_answer', apply_with_closed_iff, param_ids_interpParams]
    exact ⟨by omega, hlx, by simpa using hn1'⟩
  have hxa' : TCVLA (.admitted O ({ R0 with interps := is } : InputRead).program)
      ({ R0 with interps := is } : InputRead).program (erase_all (paramTys T1)) xs := by
    rw [← paramTysOf_eq]; exact hxa
  have hres : fnResultTy T1 = .RefinementType y B1 p := by rw [← resTyOf_eq]; exact hr1
  obtain ⟨fuel, w, hw, hwv⟩ := guard_of_resultsRefined hO hTW (R := { R0 with interps := is }) rfl hA
    id hres hRR hxa' happ
  rw [← eval_with_answer, Inox.QEquiv.eval_with_eq] at hw
  -- the values of the variables of the guard, in the program without interpretations
  obtain ⟨T2, _, B2, _, hT2, hr2, hpl, hpB, -, -, -, -⟩ := guardCheck_noFn hk
  rw [hT1, Option.some.injEq] at hT2
  subst hT2
  rw [hr1, Ty.RefinementType.injEq] at hr2
  obtain ⟨-, rfl, -⟩ := hr2
  have hFl : plainSorts (pCs (standInProgram { R0 with interps := is })) (fnFreeOf R0) = true := by
    rw [pCs_standInProgram]; exact fnFreeOf_sorts _
  have hUe : erase (erase U) = erase (resTyOf T1) := by rw [erase_erase, hu0, hrt]
  rw [hUe] at hvT
  have hnv : noCloV v = true := noCloV_of_tcva hFl hvT
    (plainTy_erase (by rw [hr1]; simpa [plainTy] using hpB))
  have hnx : noCloVs xs = true := noCloVs_of_tcvla hFl hxs' (plainTys_erase hpl)
  have hEqn := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne (pCs_standInProgram _)
    (pSs_standInProgram _) (pCs_program { R0 with interps := [] }) (pSs_program { R0 with interps := [] })
  have hvs : TCVLA (Ask.collsNA O ({ R0 with interps := [] } : InputRead).program)
      ({ R0 with interps := [] } : InputRead).program
      (erase_all (erase (erase (resTyOf T1)) :: erase_all (paramTysOf T1))) (v :: xs) := by
    have := tcvl_collsNA_move hO.toSoundRest hEqn ((pCs_standInProgram _).trans (pCs_program _).symm)
      ((pSs_standInProgram _).trans (pSs_program _).symm)
      (by rw [pSs_standInProgram]; exact noEqs_of_sortsNoEq hsne) (TCVLA.cons hvT hxs')
      (by simp [noCloVs, hnv, hnx])
    simpa [erase_all, erase_erase, erase_all_erase_all] using this
  have hF : FunsNA ({ R0 with interps := [] } : InputRead).program :=
    funsNA_standIn (R := { R0 with interps := [] }) hfna
  have hlt : (refParams T1).length = (erase_all (paramTysOf T1)).length := by rw [erase_all_len]; exact hl1
  have hlw : (refParams T1).length = xs.length := by rw [← hlq]; exact hlx
  rw [← guardTyped_interps R0 is] at hgt
  rw [guardTyped_interps] at hgt
  obtain ⟨b, rfl⟩ := guard_bool hO hF (noEqs_of_sortsNoEq hsne) hgt hlt hlw hvs is O.answer hw
  have hb : b = true := by simpa [value_holds] using hwv
  subst hb
  exact guard_evIs hO hF (noEqs_of_sortsNoEq hsne) hgt hlt hlw hvs is (guardInterps C R0 Re is) O.answer qb hw

/-- The bodies of the interpretations of the input type check in the program of the stand-ins. -/
theorem bodiesTyped_na {O : Oracle} {R0 : InputRead} {is : List Interpretation} (hO : O.SoundRest)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    BodiesTyped (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is }) is :=
  fun GT hGT f tps Ts U hf _ _ _ _ _ _ hl => by
    obtain ⟨GT', h1, h2, h3, h4, -⟩ := bodies_standIn_na hO hid hit hL hIP GT hGT f tps Ts U hf _ _ _ _ _ _ hl
    exact ⟨GT', h1, h2, h3, h4⟩

/-- **The queries stay true at the guarded interpretations**, where the checks next to the guards hold: `hq_guarded_na`
with the agreement of the interpretations and of the guarded ones (`interpsAgreeAt_guard`,
`interpsAgreeAt_guard_back`), of which the guards hold (`guardHolds_collsNA`). What is left is that the parameters of
the quantifiers agree. -/
theorem hq_guarded_steps {O : Oracle} (hO : O.Sound) (hTA : O.Answered) {C : Input.Coverage} {R0 Re : InputRead}
    {is : List Interpretation} (hqk : queryGuardOk R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    (hU : ∀ f T, (f, [], T) ∈ R0.unintTys → unintTyOf R0 f = some T)
    (htot : Re.total = true → R0.total = true)
    [KeepsAdmitted O ({ R0 with interps := is } : InputRead).program]
    (hTWF : O.TypingWF ({ R0 with interps := is } : InputRead).program)
    (hpa : ParamsAgree (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is }) ({ R0 with interps := is } : InputRead).program ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program (paramsPok R0.ctors R0.sorts (queryGT R0))) :
    ∀ vs, InputSolution O { R0 with interps := is } vs → ∀ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs →
      ∀ q ∈ R0.query, (∃ n, ftruth noGraph O ({ R0 with interps := is } : InputRead).program n (.Env [] bs) q = .Ok true) →
        ∃ n, ftruth noGraph O ({ R0 with interps := guardInterps C R0 Re is } : InputRead).program n (.Env [] bs) q = .Ok true := by
  obtain ⟨hfna, -⟩ := queryGuardOk_plain hqk
  have hB := bodiesTyped_na hO.toSoundRest hid hit hL hIP
  have hAQ : ∀ f us ps pts r c, Interpretation.Interpretation f us ps pts r c ∈ is → AsmsOk (fun _ => False) c :=
    fun _ _ _ _ _ c hi => asmsOk_of_pure _ c (Nat.lt_succ_self _) (hIP _ _ _ _ _ _ hi).1
  have hGd := guardHolds_collsNA (C := C) (Re := Re) hO hTA hfna hsne hid hit hL hIP hU htot
  exact hq_guarded_na hO hTA hqk hsne hid hit hL hIP hU hTWF
    (fun qa qa' n hb => interpsAgreeAt_guard (Pu := standInNil R0) hB hAQ hGd qa qa' n hb)
    (fun qa qa' n hb => interpsAgreeAt_guard_back (Pu := standInNil R0) hO hB hAQ hGd qa qa' n hb) hpa

end Inox.BagInput
