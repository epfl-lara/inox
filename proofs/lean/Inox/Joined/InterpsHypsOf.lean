/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpApply
public import Inox.Joined.ParamsAgreeOf
import all Inox.Semantics

@[expose] public section

/-!
# The hypotheses of the agreement of answers, from the agreement of evaluation by steps

`InterpsHyps.ofSteps` builds `InterpsHyps` from `InterpHyps`, where values are typed in a third
program `P0`: applications agree, with any answers, by the agreement of evaluation of `InterpHyps`
at each fuel (`evAgree_steps`), and the distinctness checks agree by the agreement of the questions
on values at each fuel, from the agreement of unguarded evaluation below it.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {A : Ask} {O : Oracle} {P0 Pu : Program} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes}
  {GT : List (Callee × List Ty × List Ty × Ty)}

/-- Evaluation agrees at each fuel, with any answers, from `P` to `P'` and back. -/
theorem InterpHyps.evAgree [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A] {P P' : Program}
    (H : InterpHyps A O P0 Pu P P' GT) (qa qa' : Question → Bool) (n : Int) :
    (EvAgree A P0 (fun _ => False) (O.withAnswers qa) P (O.withAnswers qa') P' n ∧
      EvAgree A Pu (fun _ => True) (O.withAnswers qa).unguarded P (O.withAnswers qa').unguarded P' n) ∧
    (EvAgree A P0 (fun _ => False) (O.withAnswers qa') P' (O.withAnswers qa) P n ∧
      EvAgree A Pu (fun _ => True) (O.withAnswers qa').unguarded P' (O.withAnswers qa).unguarded P n) := by
  have hS := fun qa => Oracle.soundRest_withAnswers H.sound.toSoundRest qa
  have := H.colls qa
  have := H.collsU qa
  exact ⟨evAgree_steps (hS qa) H.alike H.alike' H.alikeU H.alikeU' (H.steps qa qa') H.asms
      (typedBy_in (hS qa) H.alike (H.interpTy qa)) (typedBy_in (hS qa).unguarded H.alikeU (H.interpTyU qa)) n,
    evAgree_steps (hS qa') H.alike' H.alike H.alikeU' H.alikeU (H.steps' qa qa') H.asms
      (typedBy_back (hS qa) H.alike (H.interpTy qa))
      (typedBy_back (hS qa).unguarded H.alikeU (H.interpTyU qa)) n⟩

/-- **Applications agree across interpretations, with any answers**, where values are typed in `P0`. -/
theorem InterpHyps.apply_iff [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (qa qa' : Question → Bool) (Ts : List Ty) (U : Ty) (f : Value) (vs : List Value) (r : Value)
    (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f)
    (hx : TCVLA A (.Program fs cs ss is eq ft) Ts vs) :
    (∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
      ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r := by
  simp only [Inox.QEquiv.apply_with_eq]
  have hf0 := H.tcva _ _ hf
  have hx0 := tcvla_of_tcva H.tcva hx
  constructor
  · rintro ⟨n, hn⟩
    have := ev_apply (O₁ := O.withAnswers qa) (P₁ := .Program fs cs ss is eq ft) (O₂ := O.withAnswers qa')
      (P₂ := .Program fs cs ss is' eq ft) H.asms (fun _ => ((H.evAgree qa qa' (n - 1)).1).1) hf0 hx0
      (by rw [hn]; simp)
    rw [hn] at this
    exact this.exists
  · rintro ⟨n, hn⟩
    have := ev_apply (O₁ := O.withAnswers qa') (P₁ := .Program fs cs ss is' eq ft) (O₂ := O.withAnswers qa)
      (P₂ := .Program fs cs ss is eq ft) H.asms (fun _ => ((H.evAgree qa qa' (n - 1)).2).1) hf0 hx0
      (by rw [hn]; simp)
    rw [hn] at this
    exact this.exists

/-- **Distinctness checks agree across interpretations**, where values are typed in `P0`. -/
theorem InterpHyps.distinct_iff [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (T : Ty) (xs : List Value) (hx : ∀ x ∈ xs, TCVA A (.Program fs cs ss is eq ft) T x) :
    (∃ n, distinct_values O (.Program fs cs ss is eq ft) n xs = .Ok true) ↔
      ∃ n, distinct_values O (.Program fs cs ss is' eq ft) n xs = .Ok true := by
  have hx0 : ∀ x ∈ xs, TCVA A P0 T x := fun x h => H.tcva _ _ (hx x h)
  have h1 := fun n (h : distinct_values O (.Program fs cs ss is eq ft) n xs = .Ok true) =>
    distinct_evIs (O₁ := O.withAnswers fun _ => false) (O₂ := O.withAnswers fun _ => false)
      (fun ys a hys ha m hm => ((H.steps (fun _ => false) (fun _ => false)).ops m
        fun _ => ((H.evAgree (fun _ => false) (fun _ => false) (m - 1)).1).2).set_contains T ys a hys ha hm) hx0
      (by rw [distinct_values_withAnswers]; exact h)
  have h2 := fun n (h : distinct_values O (.Program fs cs ss is' eq ft) n xs = .Ok true) =>
    distinct_evIs (O₁ := O.withAnswers fun _ => false) (O₂ := O.withAnswers fun _ => false)
      (fun ys a hys ha m hm => ((H.steps' (fun _ => false) (fun _ => false)).ops m
        fun _ => ((H.evAgree (fun _ => false) (fun _ => false) (m - 1)).2).2).set_contains T ys a hys ha hm) hx0
      (by rw [distinct_values_withAnswers]; exact h)
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (h1 n hn).exists
    exact ⟨m, by rw [← distinct_values_withAnswers O (fun _ => false)]; exact hm⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (h2 n hn).exists
    exact ⟨m, by rw [← distinct_values_withAnswers O (fun _ => false)]; exact hm⟩

/-- **The hypotheses of `Oracle.DetC.interps`, from the agreement of evaluation by steps**, where
values are typed in `P0`, the results of applications typed in the first program, and the fields of
the constructors in the class. -/
theorem InterpsHyps.ofSteps {A' : Ask} [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    [EvalAdmits A (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A O (.Program fs cs ss is eq ft)] [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)]
    [AdmitsBags A O (.Program fs cs ss is eq ft)] [AdmitsBags A' O (.Program fs cs ss is' eq ft)]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (hC : ∀ qa, CollsOk A (O.withAnswers qa) (.Program fs cs ss is eq ft)) (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT →
      ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is eq ft) GT')
    (hA' : ∀ T v, A' T v → A T v)
    (hadm : ∀ t v, Inox.Semantics.admitted O (.Program fs cs ss is eq ft) t v =
      Inox.Semantics.admitted O (.Program fs cs ss is' eq ft) t v)
    (hfields : ∀ c c' s fps s3 tparams inv eqf args tenv, lookup_ctor cs c = .Ok (.Constructor c' s fps) →
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
      tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv (.ADTType s args))) = true →
      TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv []) args →
      ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A
        (.Env (bind_types tparams args tenv) []) fps) :
    InterpsHyps O fs cs ss is is' eq ft A :=
  InterpsHyps.ofTyped H.sound hTW hGT' hA' hadm H.apply_iff
    (fun qa _ _ _ _ _ _ hf hx hr => apply_interps_typed H.sound hC qa hf hx hr)
    (fun T xs _ hx => H.distinct_iff T xs hx) hfields

/-- **The typings of checked parameters agree across interpretations, from the agreement of
evaluation by steps** in both directions, where values are typed in `P0` (`paramsAgree_of_check`,
`InterpsHyps.ofSteps`). -/
theorem paramsAgree_of_steps [EvalAdmits A P0] [EvalAdmits A Pu] [DataFree A]
    [EvalAdmits A (.Program fs cs ss is eq ft)] [EvalAdmits A (.Program fs cs ss is' eq ft)]
    [AdmitsCaptured A O (.Program fs cs ss is eq ft)] [AdmitsCaptured A O (.Program fs cs ss is' eq ft)]
    [AdmitsBags A O (.Program fs cs ss is eq ft)] [AdmitsBags A O (.Program fs cs ss is' eq ft)]
    (H : InterpHyps A O P0 Pu (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) GT)
    (H' : InterpHyps A O P0 Pu (.Program fs cs ss is' eq ft) (.Program fs cs ss is eq ft) GT)
    (hC : ∀ qa, CollsOk A (O.withAnswers qa) (.Program fs cs ss is eq ft))
    (hC' : ∀ qa, CollsOk A (O.withAnswers qa) (.Program fs cs ss is' eq ft)) (hTW : O.Answered)
    (hGT : ∀ GT, GTOk (.Program fs cs ss is eq ft) GT →
      ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is' eq ft) GT')
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT →
      ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is eq ft) GT')
    (hadm : ∀ t v, Inox.Semantics.admitted O (.Program fs cs ss is eq ft) t v =
      Inox.Semantics.admitted O (.Program fs cs ss is' eq ft) t v)
    (hfields : ∀ (is₁ is₂ : List Interpretation) c c' s fps s3 tparams inv eqf args tenv,
      lookup_ctor cs c = .Ok (.Constructor c' s fps) →
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
      tcvTy ss (tcvSorts cs ss) (erase (Intended.resolveT tenv (.ADTType s args))) = true →
      TyCs O (.Program fs cs ss is₁ eq ft) (.Program fs cs ss is₂ eq ft) A (.Env tenv []) args →
      ParamsC O (.Program fs cs ss is₁ eq ft) (.Program fs cs ss is₂ eq ft) A
        (.Env (bind_types tparams args tenv) []) fps) :
    ParamsAgree A O P0 (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) (paramsPok cs ss GT) :=
  paramsAgree_of_check H H'
    (InterpsHyps.ofSteps (A' := A) H hC hTW hGT' (fun _ _ h => h) hadm (hfields is is'))
    (InterpsHyps.ofSteps (A' := A) H' hC' hTW hGT (fun _ _ h => h) (fun t v => (hadm t v).symm) (hfields is' is)) hTW

end

end Inox.Joined
