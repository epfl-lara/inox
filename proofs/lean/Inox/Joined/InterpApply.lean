/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
public import Inox.Joined.InterpReads
import all Inox.Semantics

@[expose] public section


/-!
# Applications agree across interpretations, with any answers

The applications of closures of type-checked closures (`TCVA`) at arguments of their types have the
same results in two programs that differ only in their interpretations, with any answers given to
the oracle in each (`apply_interps_iff`), from the agreement of evaluation (`evAgree`), and these
results are of the result types (`apply_interps_typed`). These are the hypotheses `apply` and
`apply_typed` of `InterpsHyps`.
-/

namespace Inox.Joined

open Inox.Semantics

theorem mem_without_functions {x : Value} : ∀ {xs : List Value}, x ∈ without_functions xs → x ∈ xs
  | [], h => by simp [without_functions] at h
  | y :: ys, h => by
    rw [without_functions] at h
    split at h
    · exact .tail _ (mem_without_functions h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (mem_without_functions h)

/-- Distinctness checks that find no duplicates in one program find none in another, eventually,
where the checks of membership agree. -/
theorem distinct_evIs {A : Ask} {P P₁ P₂ : Program} {O₁ O₂ : Oracle} {T : Ty}
    (hS : ∀ xs a, (∀ x ∈ xs, TCVA A P T x) → TCVA A P T a →
      ∀ n, O₁.set_contains P₁ n xs a ≠ .OutOfFuel →
        EvIs (fun m => O₂.set_contains P₂ m xs a) (O₁.set_contains P₁ n xs a)) {n : Int} :
    ∀ {xs : List Value}, (∀ x ∈ xs, TCVA A P T x) → distinct_values O₁ P₁ n xs = .Ok true →
      EvIs (fun m => distinct_values O₂ P₂ m xs) (.Ok true)
  | [], _, _ => ⟨0, fun m _ => by dsimp only; rw [distinct_values.eq_def]⟩
  | x :: xs, hx, h => by
    have hxs : ∀ y ∈ xs, TCVA A P T y := fun y hy => hx y (.tail _ hy)
    rw [distinct_values.eq_def] at h
    dsimp only at h
    by_cases hf : contains_function x = true
    · simp only [hf, dite_true] at h
      obtain ⟨N, hN⟩ := distinct_evIs hS hxs h
      exact ⟨N, fun m hm => by
        dsimp only; rw [distinct_values.eq_def]; dsimp only
        simp only [hf, dite_true]; exact hN m hm⟩
    · simp only [hf, Bool.false_eq_true, dite_false] at h
      cases hc : O₁.set_contains P₁ n (without_functions xs) x with
      | Ok b =>
        rw [hc] at h
        cases b with
        | true => simp at h
        | false =>
          simp only [Bool.false_eq_true, dite_false] at h
          obtain ⟨N, hN⟩ := hS _ x (fun y hy => hxs y (mem_without_functions hy)) (hx x (.head _)) n
            (by rw [hc]; simp)
          obtain ⟨M, hM⟩ := distinct_evIs hS hxs h
          refine ⟨max N M, fun m hm => ?_⟩
          dsimp only; rw [distinct_values.eq_def]; dsimp only
          simp only [hf, Bool.false_eq_true, dite_false]
          have e : O₂.set_contains P₂ m (without_functions xs) x = .Ok false := by
            have := hN m (by omega); rw [hc] at this; exact this
          rw [e]
          simp only [Bool.false_eq_true, dite_false]
          exact hM m (by omega)
      | Stuck => rw [hc] at h; cases h
      | OutOfFuel => rw [hc] at h; cases h

theorem distinct_values_withAnswers (O : Oracle) (qa : Question → Bool) (P : Program) (n : Int) :
    ∀ xs : List Value, distinct_values (O.withAnswers qa) P n xs = distinct_values O P n xs
  | [] => by rw [distinct_values.eq_def, distinct_values.eq_def]
  | x :: xs => by
    rw [distinct_values.eq_def, distinct_values.eq_def]
    dsimp only
    simp only [distinct_values_withAnswers O qa P n xs]
    rfl

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {A : Ask}
  {Q : Expr → Prop} [EvalAdmits A (.Program fs cs ss is eq ft)]
  (hO : O.Sound) (hC : ∀ qa, CollsOk A (O.withAnswers qa) (.Program fs cs ss is eq ft))

include hO hC in
/-- Applications of type-checked closures at arguments of their types give results of their result
types, with any answers. -/
theorem apply_interps_typed (qa : Question → Bool) {Ts : List Ty} {U : Ty} {f : Value} {vs : List Value}
    {n : Int} {r : Value} (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f)
    (hx : TCVLA A (.Program fs cs ss is eq ft) Ts vs)
    (hr : apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) :
    TCVA A (.Program fs cs ss is eq ft) U r := by
  have := hC qa
  rw [Inox.QEquiv.apply_with_eq] at hr
  exact tcva_apply (fun _ => tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    (callMono_withAnswers hO qa) _) hf hx hr

variable [DataFree A]
  (hops : ∀ qa qa', OpsAgree A (.Program fs cs ss is eq ft) Q (O.withAnswers qa) (.Program fs cs ss is eq ft)
    (O.withAnswers qa') (.Program fs cs ss is' eq ft))
  (hops' : ∀ qa qa', OpsAgree A (.Program fs cs ss is eq ft) Q (O.withAnswers qa') (.Program fs cs ss is' eq ft)
    (O.withAnswers qa) (.Program fs cs ss is eq ft))
  (hI : ∀ qa qa', InterpsAgree A (.Program fs cs ss is eq ft) (O.withAnswers qa) (.Program fs cs ss is eq ft)
    (O.withAnswers qa') (.Program fs cs ss is' eq ft))
  (hI' : ∀ qa qa', InterpsAgree A (.Program fs cs ss is eq ft) (O.withAnswers qa') (.Program fs cs ss is' eq ft)
    (O.withAnswers qa) (.Program fs cs ss is eq ft))
  (hQ : AsmsIn A (.Program fs cs ss is eq ft) Q)
include hO hC hops hops' hI hI' hQ

/-- **Applications agree across interpretations, with any answers.** -/
theorem apply_interps_iff (qa qa' : Question → Bool) (Ts : List Ty) (U : Ty) (f : Value) (vs : List Value)
    (r : Value) (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f)
    (hx : TCVLA A (.Program fs cs ss is eq ft) Ts vs) :
    (∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
      ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r := by
  simp only [Inox.QEquiv.apply_with_eq]
  have hP : AlikeBut (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) := rfl
  have hT : TypedBy A (.Program fs cs ss is eq ft) (O.withAnswers qa) (.Program fs cs ss is eq ft)
      (O.withAnswers qa') (.Program fs cs ss is' eq ft) :=
    fun n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv _ =>
      have := hC qa
      tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa) n GT hGT
        σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv
  have hT' : TypedBy A (.Program fs cs ss is eq ft) (O.withAnswers qa') (.Program fs cs ss is' eq ft)
      (O.withAnswers qa) (.Program fs cs ss is eq ft) :=
    fun _ GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v _ hv =>
      have := hC qa
      let ⟨N, hN⟩ := hv
      tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa) N GT hGT
        σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v (hN N (Int.le_refl _))
  constructor
  · rintro ⟨n, hn⟩
    have := ev_apply (O₁ := O.withAnswers qa) (P₁ := .Program fs cs ss is eq ft) (O₂ := O.withAnswers qa')
      (P₂ := .Program fs cs ss is' eq ft) hQ
      (fun _ => evAgree (Oracle.soundRest_withAnswers hO.toSoundRest qa) (AlikeBut.refl _) hP
        (hops qa qa') (hI qa qa') hQ hT _) hf hx (by rw [hn]; simp)
    rw [hn] at this
    exact this.exists
  · rintro ⟨n, hn⟩
    have := ev_apply (O₁ := O.withAnswers qa') (P₁ := .Program fs cs ss is' eq ft) (O₂ := O.withAnswers qa)
      (P₂ := .Program fs cs ss is eq ft) hQ
      (fun _ => evAgree (Oracle.soundRest_withAnswers hO.toSoundRest qa') hP (AlikeBut.refl _)
        (hops' qa qa') (hI' qa qa') hQ hT' _) hf hx (by rw [hn]; simp)
    rw [hn] at this
    exact this.exists

/-- The hypotheses of `Oracle.DetC.interps`, with the applications from the agreement of
evaluation. -/
theorem InterpsHyps.ofEval {A' : Ask} [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)] [AdmitsBags A O (.Program fs cs ss is eq ft)]
    [AdmitsBags A' O (.Program fs cs ss is' eq ft)] (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT → GTOk (.Program fs cs ss is eq ft) GT)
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
  InterpsHyps.ofTyped hO hTW (fun GT h => ⟨GT, instAgree_refl GT, hGT' GT h⟩) hA' hadm (apply_interps_iff hO hC hops hops' hI hI' hQ)
    (fun qa _ _ _ _ _ _ hf hx hr => apply_interps_typed hO hC qa hf hx hr)
    (fun T xs _ hx => by
      have h1 := fun n (h : distinct_values O (.Program fs cs ss is eq ft) n xs = .Ok true) =>
        distinct_evIs (O₁ := O.withAnswers fun _ => false) (O₂ := O.withAnswers fun _ => false)
          (fun ys a hys ha n hn => (hops _ _).set_contains T ys a hys ha n hn) hx
          (by rw [distinct_values_withAnswers]; exact h)
      have h2 := fun n (h : distinct_values O (.Program fs cs ss is' eq ft) n xs = .Ok true) =>
        distinct_evIs (O₁ := O.withAnswers fun _ => false) (O₂ := O.withAnswers fun _ => false)
          (fun ys a hys ha n hn => (hops' _ _).set_contains T ys a hys ha n hn) hx
          (by rw [distinct_values_withAnswers]; exact h)
      constructor
      · rintro ⟨n, hn⟩
        obtain ⟨m, hm⟩ := (h1 n hn).exists
        exact ⟨m, by rw [← distinct_values_withAnswers O (fun _ => false)]; exact hm⟩
      · rintro ⟨n, hn⟩
        obtain ⟨m, hm⟩ := (h2 n hn).exists
        exact ⟨m, by rw [← distinct_values_withAnswers O (fun _ => false)]; exact hm⟩)
    hfields

end

end Inox.Joined
