/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NoAsmOracle
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Programs whose lambdas are without assumptions

`noAsmOracle` admits the closures of the lambdas that `semantics.md` lists, as `certifyTotal_sound` asks
of an oracle (`Oracle.AdmitsListed`), in the programs without `PropAssume` (`admitsListed_noAsm`):
those whose functions, interpretations and invariants have none that evaluation may come to
(`noAsmProg`), and neither have the bodies of the lambdas that the oracle lists. The other lambdas
whose closures are admissible are those of `pure_expr`, which has no `PropAssume`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.QEquiv

/-- Every name is safe. -/
def allSafe : Safe := ⟨fun _ => true, fun _ => true, fun _ => true⟩

section
variable {ss : List ADTSort}

theorem noAsmL_of_pure (H : ∀ e ∈ es, pure_expr ss e = true → noAsm allSafe e = true) :
    ∀ {es' : List Expr}, es' = es → pure_exprs ss es' = true → noAsmL allSafe es' = true
  | [], _, _ => by simp [noAsmL]
  | e :: es', he, h => by
    subst he
    simp only [pure_exprs, noAsmL, Bool.and_eq_true] at h ⊢
    exact ⟨H e (by simp) h.1, noAsmL_of_pure (es := es') (fun x hx => H x (by simp [hx])) rfl h.2⟩

theorem noAsmE_of_pure (H : ∀ a b, ExprPair.ExprPair a b ∈ es →
      (pure_expr ss a = true → noAsm allSafe a = true) ∧ (pure_expr ss b = true → noAsm allSafe b = true)) :
    ∀ {es' : List ExprPair}, es' = es → pure_entries ss es' = true → noAsmE allSafe es' = true
  | [], _, _ => by simp [noAsmE]
  | .ExprPair a b :: es', he, h => by
    subst he
    simp only [pure_entries, noAsmE, Bool.and_eq_true] at h ⊢
    have := H a b (by simp)
    exact ⟨⟨this.1 (by simp_all), this.2 (by simp_all)⟩,
      noAsmE_of_pure (es := es') (fun a b hx => H a b (by simp [hx])) rfl (by simp_all)⟩

theorem noAsm_of_pure_k :
    ∀ n (e : Expr), sizeOf e < n → pure_expr ss e = true → noAsm allSafe e = true
  | 0, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, e, hs, h => by
    have ih := noAsm_of_pure_k n
    have ihL : ∀ es : List Expr, sizeOf es < n → pure_exprs ss es = true → noAsmL allSafe es = true :=
      fun es hs h => noAsmL_of_pure (fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)) rfl h
    have ihE : ∀ es : List ExprPair, sizeOf es < n → pure_entries ss es = true → noAsmE allSafe es = true :=
      fun es hs h => noAsmE_of_pure (fun a b he => by
        have := List.sizeOf_lt_of_mem he
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨ih a (by omega), ih b (by omega)⟩) rfl h
    cases e <;> simp only [pure_expr, Bool.and_eq_true, Bool.false_eq_true] at h <;>
      simp only [noAsm, allSafe, Bool.and_eq_true, Bool.true_and] <;>
      repeat' apply And.intro
    all_goals first
      | exact ih _ (by simp at hs; omega) (by simp_all)
      | exact ihL _ (by simp at hs; omega) (by simp_all)
      | exact ihE _ (by simp at hs; omega) (by simp_all)

/-- Pure expressions have no `PropAssume`. -/
theorem noAsm_of_pure {e : Expr} (h : pure_expr ss e = true) : noAsm allSafe e = true :=
  noAsm_of_pure_k _ e (Nat.lt_succ_self _) h

end

theorem mem_id_iff_mem {y : Id} : ∀ {xs : List Id}, mem_id y xs = true ↔ y ∈ xs
  | [] => by simp [mem_id]
  | x :: xs => by simp [mem_id, mem_id_iff_mem (xs := xs)]

section
variable {O : Oracle} {P : Program} {gt : List Inst} {L : List LambdaEntry}

/-- The captured variables of a closure whose values are of the types of `ctx` are of `noAsmV`, where
`ctx` has the variables that the lambda reads. -/
theorem noAsmFree_of_captured {ps : List Param} {b : Expr} {ctx : List Param} :
    ∀ {bs : List Binding} {seen seen' : List Id},
      (∀ y v t, Binding.Binding y v ∈ bs → value_checks O P gt L t v = true → noAsmV allSafe v = true) →
      (∀ y, mem_id y seen = true → mem_id y seen' = true) → (∀ y ∈ param_ids ps, mem_id y seen' = true) →
      ctx_covers ctx bs (.Lambda ps b) = true → captured_typed O P gt L ctx seen bs = true →
        noAsmFree allSafe b seen' bs = true
  | [], _, _, _, _, _, _, _ => by simp [noAsmFree]
  | .Binding y v :: bs, seen, seen', H, hs, hp, hc, h => by
    simp only [ctx_covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rw [captured_typed] at h
    have hmono : ∀ {seen1 : List Id}, (∀ z, mem_id z seen1 = true → z = y ∨ mem_id z seen = true) →
        captured_typed O P gt L ctx seen1 bs = true → noAsmFree allSafe b (y :: seen') bs = true :=
      fun hs1 => noAsmFree_of_captured (fun z w t hm => H z w t (.tail _ hm))
        (fun z hz => by
          simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq]
          exact (hs1 z hz).imp id (hs z))
        (fun z hz => by simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq]; exact .inr (hp z hz)) hc.2
    rw [noAsmFree, Bool.and_eq_true]
    split at h
    · next hy =>
      refine ⟨?_, hmono (fun z hz => .inr hz) h⟩
      rw [ite_eq_right (fun hn => hn.2 (hs y hy))]
    · simp only [Bool.and_eq_true] at h
      refine ⟨?_, hmono (fun z hz => by simpa [mem_id] using hz) h.2⟩
      split
      · next hy =>
        have hf : occurs_free y (.Lambda ps b) = true := by
          have hn : y ∉ param_ids ps := fun hm => hy.2 (hp y hm)
          simp only [occurs_free, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
          exact .inr ⟨by rw [← Bool.not_eq_true, mem_id_iff_mem]; exact hn, hy.1⟩
        have hc := hc.1.resolve_left (by simp [hf])
        have h := h.1
        cases ht : ctx_type ctx y with
        | none => simp [ht, is_some_type] at hc
        | some t =>
          rw [ht] at h
          exact H y v _ (.head _) h
      · rfl

/-- The fields of a value of a sort that checks check at some types. -/
theorem fields_of_checks {s c : Id} {tps vtps : List Ty} {xs : List Value}
    (h : value_checks O P gt L (.ADTType s tps) (.ADTV c vtps xs) = true) :
    ∃ ts, values_check O P gt L ts xs = true := by
  cases P
  rw [value_checks] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨_, h.2⟩
  · cases h

mutual
/-- A value that checks is of `noAsmV`, where the lambdas of `L` have no `PropAssume`. -/
theorem noAsmV_of_checks (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → noAsm allSafe b = true) :
    ∀ (t : Ty) (v : Value), value_checks O P gt L t v = true → noAsmV allSafe v = true
  | t, .TupleV xs, h => by
    cases t <;>
      simp only [value_checks, Bool.false_eq_true, base_value, Bool.false_and] at h
    case TupleType ts => rw [noAsmV]; exact noAsmVs_of_checks hL ts xs h
    case RefinementType x u p => exact noAsmV_of_checks hL u _ h
  | t, .ClosureV ps b (.Env tys vars), h => by
    cases t <;>
      simp only [value_checks, Bool.false_eq_true, base_value, Bool.false_and] at h
    case RefinementType x u p => exact noAsmV_of_checks hL u _ h
    case FunctionType ts u =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [noAsmV, Bool.or_eq_true, Bool.and_eq_true]
      have H : ∀ y v t, Binding.Binding y v ∈ vars → value_checks O P gt L t v = true →
          noAsmV allSafe v = true := fun y v t hm hv => noAsmV_of_checks hL t v hv
      refine .inr ?_
      rcases h.2 with ⟨⟨⟨hp, -⟩, -⟩, ctx, ⟨⟨⟨-, hc⟩, -⟩, hcap⟩, -⟩ | ⟨ctx, ⟨⟨⟨hm, -⟩, -⟩, ⟨-, hc⟩, hcap⟩, -⟩
      · exact ⟨noAsm_of_pure hp, noAsmFree_of_captured H (fun _ h => by simp [mem_id] at h)
          (fun y hy => by exact mem_id_iff_mem.2 hy) hc hcap⟩
      · exact ⟨hL _ _ _ hm, noAsmFree_of_captured H (fun _ h => by simp [mem_id] at h)
          (fun y hy => by exact mem_id_iff_mem.2 hy) hc hcap⟩
  | t, .SetV bt xs, h => by
    cases t <;>
      simp only [value_checks, Bool.false_eq_true, base_value, Bool.false_and] at h
    case RefinementType x u p => exact noAsmV_of_checks hL u _ h
    case SetType u =>
      simp only [Bool.and_eq_true] at h
      rw [noAsmV]; exact noAsmVs_of_all hL u xs h.2
  | t, .BagV bt xs, h => by
    cases t <;>
      simp only [value_checks, Bool.false_eq_true, base_value, Bool.false_and] at h
    case RefinementType x u p => exact noAsmV_of_checks hL u _ h
    case BagType u =>
      simp only [Bool.and_eq_true] at h
      rw [noAsmV]; exact noAsmBag_of_checks hL u xs h.1.2
  | t, .MapV kt wt xs d, h => by
    cases t <;>
      simp only [value_checks, Bool.false_eq_true, base_value, Bool.false_and] at h
    case RefinementType x u p => exact noAsmV_of_checks hL u _ h
    case MapType k w =>
      simp only [Bool.and_eq_true] at h
      rw [noAsmV, Bool.and_eq_true]
      exact ⟨noAsmMap_of_checks hL k w xs h.2.1, noAsmV_of_checks hL w d h.2.2⟩
  | t, .ADTV c vtps xs, h => by
    cases t
    case RefinementType x u p =>
      rw [value_checks] at h
      exact noAsmV_of_checks hL u _ h
    case ADTType s tps =>
      obtain ⟨fs, h⟩ := fields_of_checks h
      rw [noAsmV]
      exact noAsmVs_of_checks hL fs xs h
    all_goals simp [value_checks, base_value] at h
  | _, .IntV _, _ | _, .BoolV _, _ | _, .UnitV, _ | _, .CharV _, _ | _, .RealV _ _, _ | _, .StringV _, _
  | _, .BVV _ _ _, _ | _, .FPV _ _ _, _ | _, .RoundingModeV _, _ | _, .GenericV _ _, _ | _, .PropV _ _, _ => by
    simp [noAsmV]
termination_by t v => (sizeOf v, sizeOf t)
decreasing_by
  all_goals
    subst_vars
    try (have hlt := List.sizeOf_lt_of_mem hm; simp at hlt)
    simp_wf
    first
      | exact .left _ _ (by omega)
      | exact .right _ (by omega)

theorem noAsmVs_of_checks (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → noAsm allSafe b = true) :
    ∀ (ts : List Ty) (xs : List Value), values_check O P gt L ts xs = true → noAsmVs allSafe xs = true
  | _, [], _ => by simp [noAsmVs]
  | [], _ :: _, h => by simp [values_check] at h
  | t :: ts, x :: xs, h => by
    rw [values_check, Bool.and_eq_true] at h
    rw [noAsmVs, Bool.and_eq_true]
    exact ⟨noAsmV_of_checks hL t x h.1, noAsmVs_of_checks hL ts xs h.2⟩
termination_by _ xs => (sizeOf xs, 0)

theorem noAsmVs_of_all (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → noAsm allSafe b = true) :
    ∀ (t : Ty) (xs : List Value), all_check O P gt L t xs = true → noAsmVs allSafe xs = true
  | _, [], _ => by simp [noAsmVs]
  | t, x :: xs, h => by
    rw [all_check, Bool.and_eq_true] at h
    rw [noAsmVs, Bool.and_eq_true]
    exact ⟨noAsmV_of_checks hL t x h.1, noAsmVs_of_all hL t xs h.2⟩
termination_by _ xs => (sizeOf xs, 0)

theorem noAsmBag_of_checks (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → noAsm allSafe b = true) :
    ∀ (t : Ty) (xs : List BagEntry), bag_check O P gt L t xs = true → noAsmBag allSafe xs = true
  | _, [], _ => by simp [noAsmBag]
  | t, .BagEntry x n :: xs, h => by
    rw [bag_check] at h
    simp only [Bool.and_eq_true] at h
    rw [noAsmBag, Bool.and_eq_true]
    exact ⟨noAsmV_of_checks hL t x h.1.2, noAsmBag_of_checks hL t xs h.2⟩
termination_by _ xs => (sizeOf xs, 0)

theorem noAsmMap_of_checks (hL : ∀ ps b ctx, mem_lambda ps b ctx L = true → noAsm allSafe b = true) :
    ∀ (k w : Ty) (xs : List MapEntry), map_check O P gt L k w xs = true → noAsmMap allSafe xs = true
  | _, _, [], _ => by simp [noAsmMap]
  | k, w, .MapEntry a b :: xs, h => by
    rw [map_check] at h
    simp only [Bool.and_eq_true] at h
    simp only [noAsmMap, Bool.and_eq_true]
    exact ⟨⟨noAsmV_of_checks hL k a h.1.1, noAsmV_of_checks hL w b h.1.2⟩, noAsmMap_of_checks hL k w xs h.2⟩
termination_by _ _ xs => (sizeOf xs, 0)
end

end

/-- **`noAsmOracle` admits the closures that check in the programs without `PropAssume`**: where no
function, interpretation or invariant of the program has one (`noAsmProg`), and neither has the body of
any lambda of its functions, also of those inside quantifiers. -/
theorem admitsListed_noAsm {P : Program} (hP : noAsmProg P = true)
    (hL : ∀ (S : USig) (Δ : List (Id × Ty)) (ps : List Param) (b : Expr), (Δ, ps, b) ∈ listedLams P S →
      noAsm allSafe b = true) : noAsmOracle.AdmitsListed P := by
  intro O' S _ hLL T v h
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, gt, he, -, hc⟩ := h
  have hw : noAsmV allSafe w = true := noAsmV_of_checks (fun ps b ctx hm => by
    obtain ⟨Δ, -, hm⟩ := (hLL ps b ctx).1 hm
    exact hL S Δ ps b hm) _ w hc
  show noAsmA P (erase T) v = true
  rw [noAsmA_ev P _ v w he]
  simp only [noAsmA, Bool.or_eq_true]
  exact .inr (noAsmV_mono (le_safeAll hP) w hw)

end Inox.Joined
