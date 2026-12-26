/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TyClassCheck
public import Inox.Joined.OpsAgreeOf
import all Inox.Semantics

@[expose] public section

/-!
# The hypotheses of the agreement of truth, from the agreement of the interpretations

`interpHyps_of` builds `InterpHyps` where the questions on values agree by `opsAgreeAt_false`, so
that only the interpretations are left to agree, at each fuel given the agreement below it.
`ftruth_true_of_hyps` is `ftruth_interps_iff` at a query that the checker accepts and that is true.
-/

namespace Inox.Joined
open Inox.Semantics

section
variable {A : Ask} {O : Oracle} {P0 Pu P P' : Program} {GT : List (Callee × List Ty × List Ty × Ty)}

/-- **`InterpHyps` from the agreement of the interpretations**, in both directions and also
unguarded, given the agreement of evaluation below. -/
theorem interpHyps_of [EvalAdmits A Pu] (hO : O.Sound) (hP : AlikeBut P0 P) (hP' : AlikeBut P0 P')
    (hu : AlikeBut Pu P) (hu' : AlikeBut Pu P') (hC : ∀ qa, CollsIn A (O.withAnswers qa) P0 P)
    (hCU : ∀ qa, CollsIn A (O.withAnswers qa).unguarded Pu P)
    (hIT : ∀ qa n, InterpsTypedAt A P0 (O.withAnswers qa) P n)
    (hITU : ∀ qa n, InterpsTypedAt A Pu (O.withAnswers qa).unguarded P n)
    (hPu : EqTyIn A P0 Pu)
    (hI : ∀ qa qa' n, EvAgreeBelow A P0 Pu (fun _ => False) (O.withAnswers qa) P (O.withAnswers qa') P' n →
      InterpsAgreeAt A P0 (O.withAnswers qa) P (O.withAnswers qa') P' n)
    (hIU : ∀ qa qa' n,
      EvAgreeBelow A P0 Pu (fun _ => False) (O.withAnswers qa) P (O.withAnswers qa') P' n →
      InterpsAgreeAt A Pu (O.withAnswers qa).unguarded P (O.withAnswers qa').unguarded P' n)
    (hI' : ∀ qa qa' n,
      EvAgreeBelow A P0 Pu (fun _ => False) (O.withAnswers qa') P' (O.withAnswers qa) P n →
      InterpsAgreeAt A P0 (O.withAnswers qa') P' (O.withAnswers qa) P n)
    (hIU' : ∀ qa qa' n,
      EvAgreeBelow A P0 Pu (fun _ => False) (O.withAnswers qa') P' (O.withAnswers qa) P n →
      InterpsAgreeAt A Pu (O.withAnswers qa').unguarded P' (O.withAnswers qa).unguarded P n)
    (hQ : AsmsIn A P0 (fun _ => False)) (hGT : GTOk P0 GT)
    (htcva : ∀ T v, TCVA A P T v → TCVA A P0 T v) : InterpHyps A O P0 Pu P P' GT where
  sound := hO
  alike := hP
  alike' := hP'
  alikeU := hu
  alikeU' := hu'
  colls := hC
  collsU := hCU
  interpTy := hIT
  interpTyU := hITU
  steps qa qa' := agreeSteps_withAnswers hO.toSoundRest qa qa' hP hu hu' hPu (hI qa qa') (hIU qa qa')
  steps' qa qa' := agreeSteps_withAnswers hO.toSoundRest qa' qa hP' hu' hu hPu (hI' qa qa') (hIU' qa qa')
  asms := hQ
  gt := hGT
  tcva := htcva

/-- **A true query that the checker accepts is true in `P'` where it is in `P`** (`ftruth_interps_iff`). -/
theorem ftruth_true_of_hyps [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu P P' GT) (hTW : O.Answered) {pok : List (Id × Ty) → List Param → Bool}
    (hpa : ParamsAgree A O P0 P P' pok) {Γ : List (Id × Ty)} {q : Expr}
    (hq : tcQ (pCs P0) (pSs P0) GT pok Γ q = true) (hl : qNoAsm q = true) {bs : List Binding}
    (hE : CtxVA A P0 Γ bs) (hB : CtxBound Γ bs q)
    (h : ∃ n, ftruth noGraph O P n (.Env [] bs) q = .Ok true) :
    ∃ n, ftruth noGraph O P' n (.Env [] bs) q = .Ok true :=
  (ftruth_interps_iff H.sound hTW H.alike H.alike' H.alikeU H.alikeU' H.colls H.collsU H.interpTy
    H.interpTyU H.steps H.steps' H.asms hpa H.gt hq (qNoAsm_sound q hl) hE hB (.Ok true)
    (by simp)).1 h

end

end Inox.Joined
