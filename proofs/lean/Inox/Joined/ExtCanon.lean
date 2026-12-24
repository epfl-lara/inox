/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTROracle
public import Inox.Joined.PropLink
public import Inox.ExtCoherent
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
# Extensional equality at first-order types

At every first-order type, two values are extensionally equal exactly when their normal forms for
the equality are the same (`ext_canonD`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

theorem ext_rhs (hEC : O.ExtCoherent) (a b : Value) :
    O.ext_equal P a b = O.rhsWith O.answer (.ext_equal P a b) := hEC P a b

/-- At a first-order type, extensional equality compares the normal forms for the equality. -/
theorem ext_canonD (hO : O.Sound) (hEC : O.ExtCoherent) : ∀ (s : Nat) (T : Ty) (a b : Value),
    sizeOf a < s → sizeOf b < s → FoTy P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → (O.ext_equal P a b = true ↔ canonD a = canonD b) := by
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        (∀ y ∈ ys, sizeOf y < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
        (all_ext_equal O P xs ys = true ↔ canonDs xs = canonDs ys) := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ h1 h2; cases xs <;> cases ys <;> simp_all [valTys, all_ext_equal]
      | cons U Us ihs =>
        intro xs ys hs hs' hF h1 h2
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        rename_i x xs y ys
        simp only [foTys, Bool.and_eq_true] at hF
        simp only [all_ext_equal, canonDs, Bool.and_eq_true, List.cons.injEq]
        rw [ih U x y (hs x List.mem_cons_self) (hs' y List.mem_cons_self) hF.1 h1.1 h2.1,
          ihs xs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz))
            (fun z hz => hs' z (List.mem_cons_of_mem _ hz)) hF.2 h1.2 h2.2]
    intro T0 a b hs hs' hT0 h10 h20
    obtain ⟨hf, -, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 a
    have hT : FoTy P (unrefTy T0) := hf.trans hT0
    have h1 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 a).2.1.trans h10
    have h2 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 b).2.1.trans h20
    generalize unrefTy T0 = T at hT h1 h2 hnr
    clear hf h10 h20 hT0
    have hve : (∃ fuel : Int, O.value_eq P fuel a b = .Ok true) ↔ canonD a = canonD b := by
      simp only [decide_eq_true_eq, value_eq_canonD hO.toSoundRest hT h1 h2, Result.Ok.injEq,
        exists_const]
    rw [ext_rhs hEC]
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      simp only [FoTy, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs hs'
      simp only [Oracle.rhsWith, all_ext_equal_with_answer, canonD, Value.TupleV.injEq]
      exact hl Ts _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1 h2
    case ADTType sn tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      rename_i c t xs c' t' ys
      simp only [Value.ADTV.sizeOf_spec] at hs hs'
      split at h1
      · rename_i Fs hFs
        have hse := sort_equality_none_of_fo hFs hT
        simp only [Oracle.rhsWith, all_ext_equal_with_answer, hse, canonD, Value.ADTV.injEq,
          true_and, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hc : c = c'
        · subst hc
          simp only [hFs, Bool.and_eq_true] at h1 h2
          simp only [true_and]
          exact hl _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (ctorTys_foTys hFs hT) h1.2 h2.2
        · simp [hc]
      · simp at h1
    case SetType U =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      rename_i t xs t' ys
      simp only [FoTy, foTy] at hT
      simp only [Bool.and_eq_true] at h1 h2
      have h1 := valAll_iff.mp h1.1
      have h2 := valAll_iff.mp h2.1
      simp only [Value.SetV.sizeOf_spec] at hs hs'
      simp only [Oracle.rhsWith, ext_subset_with_answer, Bool.and_eq_true, ext_subset_eq_true,
        ext_member_eq_true, canonD_set_eq]
      have hx : ∀ x ∈ xs, sizeOf x < s := fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
      have hy : ∀ x ∈ ys, sizeOf x < s := fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
      refine and_congr (forall₂_congr fun x hm => exists_congr fun y => and_congr_right fun hm' => ?_)
        (forall₂_congr fun y hm => exists_congr fun x => and_congr_right fun hm' => ?_)
      · rw [ih U x y (hx x hm) (hy y hm') hT (h1 x hm) (h2 y hm')]; exact eq_comm
      · rw [ih U y x (hy y hm) (hx x hm') hT (h2 y hm) (h1 x hm')]; exact eq_comm
    all_goals first
      | (simp [FoTy, foTy] at hT; done)
      | (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
         simpa only [Oracle.rhsWith, decide_eq_true_eq] using hve)

end Inox.Joined
