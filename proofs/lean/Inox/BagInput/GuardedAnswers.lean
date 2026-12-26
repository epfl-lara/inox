/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardedSoundNA
public import Inox.Joined.InterpsSame
import all Inox.Semantics

@[expose] public section

/-!
# The program of the input evaluates alike with any answers

At `Ask.collsNA` of the program of the stand-ins `P0`, the program of the input with pure interpretations and
functions without assumptions has the hypotheses of the agreement of evaluation with itself (`interpHyps_self`): its
interpretations agree with themselves at each fuel where evaluation agrees below it (`interpsAgreeAt_same`). So a
type-checked expression has the same results with any two answers (`eval_answers_iff`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

section
variable {O : Oracle} {R0 : InputRead} {is : List Interpretation}

/-- The bodies of the interpretations of the input type check in the program of the stand-ins and come to no
assumption, where they are pure. -/
theorem bodies_standIn_na (hO : O.SoundRest) (hid : InterpsDeclared { R0 with interps := is })
    (hit : InputRead.InterpsTyped O { R0 with interps := is }) (hL : O.LamsPure { R0 with interps := is })
    (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program) :
    ∀ GT, GTOk (standInProgram { R0 with interps := is }) GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) →
      ∀ f' us ps pts r body, lookup_interpretation (pIs ({ R0 with interps := is } : InputRead).program) f tps =
        .Ok (.Interpretation f' us ps pts r body) →
      ∃ GT', GTOk (standInProgram { R0 with interps := is }) GT' ∧ ps.length = Ts.length ∧
        tcE (pCs (standInProgram { R0 with interps := is })) (pSs (standInProgram { R0 with interps := is })) GT' []
          (ps.zip (erase_all Ts)) body = some (erase U) ∧
        LamsOk (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInProgram { R0 with interps := is })
          GT' [] (ps.zip (erase_all Ts)) body ∧ AsmsOk (fun _ => False) body := by
  intro GT hGT f tps Ts U hf f' us ps pts r body hl
  have hIN := interpsNA_of_pure hIP
  obtain ⟨GT', h1, h2, h3, h4⟩ := bodies_standIn hO (A := Ask.collsNA O (standInProgram { R0 with interps := is }))
    (fun _ _ _ _ _ _ _ _ _ _ hl' => lamsOk_collsNA (hIN _ _ _ _ _ _ _ _ hl')) hid hit hL hGT hf hl
  exact ⟨GT', h1, h2, h3, h4, hIN _ _ _ _ _ _ _ _ hl⟩

/-- **The program of the input has the hypotheses of the agreement of evaluation with itself**, at `Ask.collsNA` of the
program of the stand-ins and at the program of the stand-ins of no interpretations. -/
theorem interpHyps_self (hO : O.Sound) (hfna : funsNoAsm R0 = true) (hsne : sortsNoEq R0 = true)
    (hid : InterpsDeclared { R0 with interps := is }) (hit : InputRead.InterpsTyped O { R0 with interps := is })
    (hL : O.LamsPure { R0 with interps := is }) (hIP : InterpsPure ({ R0 with interps := is } : InputRead).program)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk (standInProgram { R0 with interps := is }) GT) :
    InterpHyps (Ask.collsNA O (standInProgram { R0 with interps := is })) O (standInProgram { R0 with interps := is })
      (standInNil R0) ({ R0 with interps := is } : InputRead).program ({ R0 with interps := is } : InputRead).program
      GT := by
  have hEq := eqAlike_inputs hO.toSoundRest (R := { R0 with interps := is }) hsne
    (pCs_standInProgram _) (pSs_standInProgram _) (pCs_program _) (pSs_program _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is })) (standInNil R0) :=
    evalAdmits_collsNA_at (funsNA_standIn (R := { R0 with interps := [] }) hfna) (interpsNA_standIn _)
  have : EvalAdmits (Ask.collsNA O (standInProgram { R0 with interps := is }))
      (standInProgram { R0 with interps := is }) :=
    evalAdmits_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna) (interpsNA_standIn _)
  have hB := bodies_standIn_na hO.toSoundRest hid hit hL hIP
  exact interpHyps_of hO (by unfold AlikeBut; rfl) (by unfold AlikeBut; rfl) (alikeBut_standInNil R0 is)
    (alikeBut_standInNil R0 is) (fun qa => collsIn_collsNA_with hO hEq qa)
    (fun qa => collsIn_collsNA_at rfl rfl hO (Oracle.soundRest_withAnswers hO.toSoundRest qa).unguarded hEq)
    (interpsTypedAt_collsNA hO hEq (interpsNA_of_pure hIP) hid hit hL) (fun _ n => interpsTypedAt_nil rfl n)
    (eqTyIn_noEqs rfl rfl (noEqs_of_sortsNoEq hsne))
    (fun qa qa' _ hb => interpsAgreeAt_same (O₁ := O.withAnswers qa) (O₂ := O.withAnswers qa') rfl rfl hB
      fun h => (hb h).1)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (fun qa qa' _ hb => interpsAgreeAt_same (O₁ := O.withAnswers qa') (O₂ := O.withAnswers qa) rfl rfl hB
      fun h => (hb h).1)
    (fun _ _ n _ => (interpsAgree_nil rfl _ _ _ _).at n)
    (asmsIn_collsNA (funsNA_standIn (R := { R0 with interps := is }) hfna)) hGT (fun _ _ h => tcva_standIn h)

end

/-- The arguments of a call, bound to its parameters, are a context of its body. -/
theorem ctx_bindsOf {A : Ask} {P : Program} {ids : List Id} {Ts : List Ty} {xs : List Value} {e : Expr}
    (hlen : ids.length = xs.length) (hlT : ids.length = Ts.length) (hx : TCVLA A P (erase_all Ts) xs) :
    CtxVA A P (ids.zip (erase_all Ts)) (bindsOf ids xs) ∧ CtxBound (ids.zip (erase_all Ts)) (bindsOf ids xs) e := by
  have hbs := bind_all_eq_bindsOf hlen
  have hE := ctxV_bind (Ts := erase_all Ts) (ctxV_nil (A := A) (P := P) (vs := [])) (by rwa [erase_all_erase_all]) hbs
  have hBd := CtxBound.bind (Γ := []) (vs := []) (b := e) (Ts := erase_all Ts)
    (by rw [erase_all_len]; exact hlT) hbs fun x _ _ => by simp [ibVarTy, lookup_var]
  simp only [append_env_nil, List.append_nil] at hE hBd
  exact ⟨hE, hBd⟩

section
variable {O : Oracle} {Pa P0 Pu P : Program} {GT0 : List (Callee × List Ty × List Ty × Ty)}
  [EvalAdmits (Ask.collsNA O Pa) P0] [EvalAdmits (Ask.collsNA O Pa) Pu]
  (H : InterpHyps (Ask.collsNA O Pa) O P0 Pu P P GT0)
  {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P0 GT) {ids : List Id} {Ts : List Ty}
  {xs : List Value} {e : Expr} {T : Ty} (hlen : ids.length = xs.length) (hlT : ids.length = Ts.length)
  (hx : TCVLA (Ask.collsNA O Pa) P0 (erase_all Ts) xs)
  (hok : tcE (pCs P0) (pSs P0) GT [] (ids.zip (erase_all Ts)) e = some T)
include H hGT hlen hlT hx hok

/-- **A type-checked expression without assumptions evaluates alike in `P` with any two answers**, at arguments of
`Ask.collsNA`, where `P` has the hypotheses of the agreement of evaluation with itself. -/
theorem eval_answers_iff (he : AsmsOk (fun _ => False) e) (qa qb : Question → Bool) (r : Result Value)
    (hr : r ≠ .OutOfFuel) :
    (∃ n, eval (O.withAnswers qa) P true n (.Env [] (bindsOf ids xs)) e = r) ↔
      ∃ n, eval (O.withAnswers qb) P true n (.Env [] (bindsOf ids xs)) e = r := by
  obtain ⟨hE, hBd⟩ := ctx_bindsOf (e := e) hlen hlT hx
  have := H.colls qa
  have := H.collsU qa
  exact eval_interps_iff_steps (Oracle.soundRest_withAnswers H.sound.toSoundRest qa)
    (Oracle.soundRest_withAnswers H.sound.toSoundRest qb) H.alike H.alike' H.alikeU H.alikeU'
    (H.interpTy qa) (H.interpTyU qa) (H.steps qa qb) (H.steps' qa qb) H.asms hGT hok (lamsAt_collsNA he)
    rooted_self hE hBd tyAgree_nil he r hr

omit [EvalAdmits (Ask.collsNA O Pa) Pu] in
/-- Its values are of its type. -/
theorem eval_answers_typed (he : AsmsOk (fun _ => False) e) (qa : Question → Bool) (n : Int) (w : Value)
    (hw : eval (O.withAnswers qa) P true n (.Env [] (bindsOf ids xs)) e = .Ok w) :
    TCVA (Ask.collsNA O Pa) P0 (erase T) w := by
  obtain ⟨hE, hBd⟩ := ctx_bindsOf (e := e) hlen hlT hx
  have := H.colls qa
  exact tcvIn_eval_at (Oracle.soundRest_withAnswers H.sound.toSoundRest qa) H.alike n (H.interpTy qa n) GT hGT
    [] _ e T [] _ [] _ hok (lamsAt_collsNA he) rooted_self hE hBd tyAgree_nil w hw

end

end Inox.BagInput
