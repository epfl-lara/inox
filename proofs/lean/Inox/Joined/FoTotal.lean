/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FoEq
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
# The equality of first-order values has a result

At a first-order type the semantics compares two values to a result (`value_eq_ok_fo`), whatever
the types of the keys of their maps: the comparisons of maps whose key type is finite count the keys
(`keys_cover`) by comparisons of the keys. So the callers that only need the comparison to have a
value need no check of the keys of maps (`FoKeys`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

section Total
variable {O : Oracle} {P : Program} {n : Int}

/-- Values compared to a result by `IH` at the types of `Ts`, position by position. -/
theorem forall2_ok_of_valTys {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      ∃ r, O.value_eq P n a b = .Ok r) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      List.Forall₂ (fun x y => ∃ r, O.value_eq P n x y = .Ok r) xs ys := by
  intro Ts
  induction Ts with
  | nil => intro xs ys _ hx hy _ _; cases xs <;> cases ys <;> simp_all [valTys]
  | cons T Ts ih =>
    intro xs ys hT hx hy hsx hsy
    cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at hx hy
    rename_i x xs y ys
    simp only [foTys, Bool.and_eq_true] at hT
    exact .cons (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self)) hT.1 hx.1 hy.1)
      (ih hT.2 hx.2 hy.2 (fun z hz => hsx z (List.mem_cons_of_mem _ hz))
        (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))

/-- One step of `value_eq_ok_fo`. -/
theorem ve_ok_step (hO : O.SoundRest) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      ∃ r, O.value_eq P n a b = .Ok r) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      ∃ r, O.value_eq P n a b = .Ok r
  | .RefinementType _ U _, a, b, hs, hT, ha, hb => by
    simp only [foTy] at hT
    rw [valTy_refine] at ha hb
    exact ve_ok_step hO IH U a b hs hT ha hb
  | .TupleType Ts, a, b, hs, hT, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    obtain ⟨r, hr⟩ := values_eq_ok hO (forall2_ok_of_valTys IH hT ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))
    exact ⟨r, by rw [hO.value_eq]; dsimp only; rw [hr]⟩
  | .ADTType sn tps, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        by_cases hcd : c = d
        · subst hcd
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          obtain ⟨r, hr⟩ := values_eq_ok hO (forall2_ok_of_valTys IH (ctorTys_foTys hF hT) ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega))
          exact ⟨r, by
            rw [hO.value_eq]; dsimp only
            rw [sort_equality_none_of_fo hF hT]; dsimp only
            rw [dite_eq_left rfl, hr]⟩
        · exact ⟨false, by
            rw [hO.value_eq]; dsimp only
            rw [sort_equality_none_of_fo hF hT]; dsimp only
            rw [dite_eq_right hcd]⟩
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    have hc : ∀ (us vs : List Value), (∀ u ∈ us, sizeOf u < s ∧ valTy (pCs P) (pSs P) U u = true) →
        (∀ v ∈ vs, sizeOf v < s ∧ valTy (pCs P) (pSs P) U v = true) →
        ∃ r, O.subset P n us vs = .Ok r := fun us vs hu hv =>
      subset_ok hO fun x hx y hy => IH U y x (max_lt (hv y hy).1 (hu x hx).1) hT (hv y hy).2 (hu x hx).2
    have hxs : ∀ x ∈ xs, sizeOf x < s ∧ valTy (pCs P) (pSs P) U x = true :=
      fun x hx => ⟨by have := List.sizeOf_lt_of_mem hx; omega, ha x hx⟩
    have hys : ∀ y ∈ ys, sizeOf y < s ∧ valTy (pCs P) (pSs P) U y = true :=
      fun y hy => ⟨by have := List.sizeOf_lt_of_mem hy; omega, hb y hy⟩
    obtain ⟨r1, h1⟩ := hc xs ys hxs hys
    obtain ⟨r2, h2⟩ := hc ys xs hys hxs
    rw [hO.value_eq]; dsimp only; rw [h1]; dsimp only
    by_cases hr : r1 = true
    · exact ⟨r2, by rw [dite_eq_left hr, h2]⟩
    · exact ⟨false, by rw [dite_eq_right hr]⟩
  | .MapType K V, a, b, hs, hT, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    replace ha := ha.1.1
    replace hb := hb.1.1
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have sk : ∀ z ∈ xs ++ ys, sizeOf (entryKey z) < s ∧
        valTy (pCs P) (pSs P) K (entryKey z) = true := fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · have := List.sizeOf_lt_of_mem hz
        obtain ⟨z1, z2⟩ := z
        simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
        exact ⟨by omega, (ha.1 _ hz).1⟩
      · have := List.sizeOf_lt_of_mem hz
        obtain ⟨z1, z2⟩ := z
        simp only [entryKey, MapEntry.MapEntry.sizeOf_spec] at this ⊢
        exact ⟨by omega, (hb.1 _ hz).1⟩
    have hks : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, ∃ r, O.value_eq P n (entryKey x) (entryKey y) = .Ok r :=
      fun x hx y hy => IH K _ _ (max_lt (sk x hx).1 (sk y hy).1) hT.1 (sk x hx).2 (sk y hy).2
    have hvs : ∀ a b, (a = d ∨ ∃ x ∈ xs, a = entryVal x) → (b = e ∨ ∃ y ∈ ys, b = entryVal y) →
        ∃ r, O.value_eq P n a b = .Ok r := fun a b ha' hb' => by
      have sa : sizeOf a < s ∧ valTy (pCs P) (pSs P) V a = true := by
        rcases ha' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, ha.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (ha.1 _ hz).2⟩
      have sb : sizeOf b < s ∧ valTy (pCs P) (pSs P) V b = true := by
        rcases hb' with rfl | ⟨z, hz, rfl⟩
        · exact ⟨by omega, hb.2⟩
        · have := List.sizeOf_lt_of_mem hz
          obtain ⟨z1, z2⟩ := z
          simp only [entryVal, MapEntry.MapEntry.sizeOf_spec] at this ⊢
          exact ⟨by omega, (hb.1 _ hz).2⟩
      exact IH V a b (max_lt sa.1 sb.1) hT.2 sa.2 sb.2
    have inl : ∀ x ∈ xs, x ∈ xs ++ ys := fun x hx => List.mem_append_left _ hx
    have inr : ∀ y ∈ ys, y ∈ xs ++ ys := fun y hy => List.mem_append_right _ hy
    obtain ⟨r0, h0⟩ := hvs d e (.inl rfl) (.inl rfl)
    obtain ⟨r1, h1⟩ := same_entries_ok hO hvs (ks := xs)
      fun z hz => ⟨fun x hx => hks x (inl x hx) z (inl z hz), fun y hy => hks y (inr y hy) z (inl z hz)⟩
    obtain ⟨r2, h2⟩ := same_entries_ok hO hvs (ks := ys)
      fun z hz => ⟨fun x hx => hks x (inl x hx) z (inr z hz), fun y hy => hks y (inr y hy) z (inr z hz)⟩
    obtain ⟨r3, h3⟩ := keys_cover_ok hO (t := k) (xs := xs) (ys := ys) hks
    have hent : ∃ r, (match O.same_entries P n xs xs d ys e with
        | .Ok l => if _h : l = true then O.same_entries P n ys xs d ys e else .Ok false
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) = .Ok r := by
      rw [h1]; dsimp only
      by_cases hr : r1 = true
      · exact ⟨r2, by rw [dite_eq_left hr, h2]⟩
      · exact ⟨false, by rw [dite_eq_right hr]⟩
    rw [hO.value_eq]; dsimp only; rw [h0]; dsimp only
    by_cases hr : r0 = true
    · rw [dite_eq_left hr]; exact hent
    · rw [dite_eq_right hr, h3]; dsimp only
      by_cases hr3 : r3 = true
      · rw [dite_eq_left hr3]; exact hent
      · exact ⟨false, by rw [dite_eq_right hr3]⟩
  | .IntegerType, a, b, _, _, ha, hb | .BooleanType, a, b, _, _, ha, hb
  | .UnitType, a, b, _, _, ha, hb | .CharType, a, b, _, _, ha, hb
  | .RealType, a, b, _, _, ha, hb | .StringType, a, b, _, _, ha, hb
  | .BVType _ _, a, b, _, _, ha, hb | .FPType _ _, a, b, _, _, ha, hb
  | .RoundingModeType, a, b, _, _, ha, hb | .TypeParameter _, a, b, _, _, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb
    exact ⟨_, by rw [hO.value_eq]⟩
  | .BagType _, _, _, _, hT, _, _ | .FunctionType _ _, _, _, _, hT, _, _
  | .PropType, _, _, _, hT, _, _ | .PiType _ _, _, _, _, hT, _, _
  | .SigmaType _ _, _, _, _, hT, _, _ => by simp [foTy] at hT

/-- At a first-order type, whatever the types of the keys of its maps, the semantics compares
values to a result. -/
theorem value_eq_ok_fo (hO : O.SoundRest) {T : Ty} {a b : Value}
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    ∃ r, O.value_eq P n a b = .Ok r := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      ∃ r, O.value_eq P n a b = .Ok r from
    h _ T a b (Nat.lt_succ_self _) hT ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact ve_ok_step hO ih

end Total

end Inox.Joined
