/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameUpto
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# First-order values that are the same with any answers

`same_upto_with` with any answers, at first-order types, holds of the values of the same normal form
(`same_foW`), as `same_upto` does (`same_fo`): it reads no answers there.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {qa : Question → Bool} {P : Program}

/-- The values are the same at the depth `n`, as `same-upto` of `semantics.md` says. -/
def sameRW (O : Oracle) (qa : Question → Bool) (P : Program) (n : Int) (a b : Value) : Prop :=
  same_upto_with O qa P n a b = true

/-! ## The parts of values -/

theorem same_zeroW {n : Int} (hn : n ≤ 0) (a b : Value) : sameRW O qa P n a b := by
  rw [sameRW, same_upto_with.eq_def]; simp [hn]

theorem all_same_iffW {n : Int} : ∀ {xs ys : List Value},
    all_same_upto_with O qa P n xs ys = true ↔ List.Forall₂ (sameRW O qa P n) xs ys
  | [], [] => by rw [all_same_upto_with.eq_def]; simp
  | [], _ :: _ => by rw [all_same_upto_with.eq_def]; simp
  | _ :: _, [] => by rw [all_same_upto_with.eq_def]; simp
  | x :: xs, y :: ys => by
    rw [all_same_upto_with.eq_def]
    simp [List.forall₂_cons, all_same_iffW (xs := xs) (ys := ys), sameRW]

theorem same_member_iffW {n : Int} {v : Value} : ∀ {xs : List Value},
    same_member_with O qa P n xs v = true ↔ ∃ x ∈ xs, sameRW O qa P n v x
  | [] => by rw [same_member_with.eq_def]; simp
  | x :: xs => by
    rw [same_member_with.eq_def]; simp [same_member_iffW (xs := xs), sameRW]

theorem same_subset_iffW {n : Int} {ys : List Value} : ∀ {xs : List Value},
    same_subset_with O qa P n xs ys = true ↔ ∀ x ∈ xs, ∃ y ∈ ys, sameRW O qa P n x y
  | [] => by rw [same_subset_with.eq_def]; simp
  | x :: xs => by
    rw [same_subset_with.eq_def]; simp [same_subset_iffW (xs := xs), same_member_iffW]

theorem same_tupleW {n : Int} (hn : 0 < n) {xs ys : List Value} :
    sameRW O qa P n (.TupleV xs) (.TupleV ys) ↔ List.Forall₂ (sameRW O qa P n) xs ys := by
  rw [sameRW, same_upto_with.eq_def]; simp [not_le.mpr hn, all_same_iffW]

theorem same_adtW {n : Int} (hn : 0 < n) {c d : Id} {t t' : List Ty} {xs ys : List Value}
    (hc : sort_equality P c = none) :
    sameRW O qa P n (.ADTV c t xs) (.ADTV d t' ys) ↔ c = d ∧ List.Forall₂ (sameRW O qa P n) xs ys := by
  rw [sameRW, same_upto_with.eq_def]; simp [not_le.mpr hn, all_same_iffW, hc]

theorem same_setW {n : Int} (hn : 0 < n) {t t' : Ty} {xs ys : List Value} :
    sameRW O qa P n (.SetV t xs) (.SetV t' ys) ↔ (∀ x ∈ xs, ∃ y ∈ ys, sameRW O qa P n x y) ∧
      ∀ y ∈ ys, ∃ x ∈ xs, sameRW O qa P n y x := by
  rw [sameRW, same_upto_with.eq_def]; simp [not_le.mpr hn, same_subset_iffW]

/-- A value without parts that evaluation tells apart is the same as another where the equality of
the semantics finds them equal. -/
theorem same_value_eqW {n : Int} (hn : 0 < n) {T : Ty} {a b : Value} (ha : baseV T a = true) :
    sameRW O qa P n a b ↔ ∃ m, O.value_eq P m a b = .Ok true := by
  rw [sameRW, same_upto_with.eq_def]
  cases T <;> cases a <;> simp only [baseV, Bool.false_eq_true] at ha <;> simp [not_le.mpr hn]

/-! ## First-order values -/

section Fo
variable {n : Int}

/-- Values that are the same where their normal forms are, position by position. -/
theorem sames_foW {s : Nat} (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameRW O qa P n a b ↔ canonD a = canonD b)) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      (∀ T ∈ Ts, FoKeys P T) →
      valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      (List.Forall₂ (sameRW O qa P n) xs ys ↔ canonDs xs = canonDs ys)
  | [], [], [], _, _, _, _, _, _ => by simp
  | T :: Ts, x :: xs, y :: ys, hT, hK, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    simp only [List.forall₂_cons, canonDs, List.cons.injEq]
    exact and_congr (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
      hT.1 (hK T List.mem_cons_self) hx.1 hy.1)
      (sames_foW IH hT.2 (fun U hU => hK U (List.mem_cons_of_mem _ hU)) hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz)) (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, _, hx, _, _, _ | _ :: _, _, [], _, _, _, hy, _, _ => by simp [valTys] at *

theorem same_key_iffW {k : Value} : ∀ {seen : List MapEntry},
    same_key_with O qa P n seen k = true ↔ ∃ z ∈ seen, sameRW O qa P n k (entryKey z)
  | [] => by rw [same_key_with.eq_def]; simp
  | .MapEntry z v :: seen => by
    rw [same_key_with.eq_def]; simp [same_key_iffW (seen := seen), sameRW, entryKey]

/-- The value `v` of the key `k` is the same as what a lookup of `k` finds, where the keys and the
values are the same where their normal forms are. -/
theorem same_entry_foW {k v e : Value} (he : sameRW O qa P n v e ↔ canonD v = canonD e) :
    ∀ {ys : List MapEntry},
    (∀ y ∈ ys, (sameRW O qa P n k (entryKey y) ↔ canonD k = canonD (entryKey y)) ∧
      (sameRW O qa P n v (entryVal y) ↔ canonD v = canonD (entryVal y))) →
    (same_entry_with O qa P n ys e k v = true ↔ canonD v = lookupC (canonDE ys) (canonD k) (canonD e))
  | [], _ => by rw [same_entry_with.eq_def]; simpa [canonDE, lookupC, sameRW] using he
  | .MapEntry k2 v2 :: ys, h => by
    obtain ⟨hk, hv⟩ := h _ List.mem_cons_self
    simp only [entryKey, entryVal, sameRW] at hk hv
    rw [same_entry_with.eq_def]; dsimp only
    simp only [canonDE, lookupC]
    by_cases hc : canonD k = canonD k2
    · rw [dite_eq_left (hk.2 hc), ite_eq_left hc.symm]; exact hv
    · rw [dite_eq_right (mt hk.1 hc), ite_eq_right (Ne.symm hc)]
      exact same_entry_foW he fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The entries that no entry before them hides have the values that lookups of their keys find in
`ys`, where the keys and the values are the same where their normal forms are. -/
theorem same_entries_foW' {ys : List MapEntry} {e δ : Value} : ∀ {xs seen : List MapEntry},
    (∀ z ∈ seen ++ xs, ∀ x ∈ xs,
      (sameRW O qa P n (entryKey x) (entryKey z) ↔ canonD (entryKey x) = canonD (entryKey z))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameRW O qa P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameRW O qa P n (entryVal x) (entryVal y) ↔ canonD (entryVal x) = canonD (entryVal y))) →
    (∀ x ∈ xs, (sameRW O qa P n (entryVal x) e ↔ canonD (entryVal x) = canonD e)) →
    (same_entries_of_with O qa P n seen xs ys e = true ↔ ∀ x ∈ xs,
      (∀ z ∈ seen, canonD (entryKey z) ≠ canonD (entryKey x)) →
      lookupC (canonDE xs) (canonD (entryKey x)) δ =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e))
  | [], seen, _, _, _, _ => by rw [same_entries_of_with.eq_def]; simp
  | .MapEntry k v :: xs, seen, hs, hk, hv, he => by
    have ih := same_entries_foW' (ys := ys) (e := e) (δ := δ) (xs := xs)
      (seen := .MapEntry k v :: seen)
      (fun z hz x hx => hs z (by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto) x
        (List.mem_cons_of_mem _ hx))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx)) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => he x (List.mem_cons_of_mem _ hx))
    have h1 : same_key_with O qa P n seen k = true ↔ ∃ z ∈ seen, canonD k = canonD (entryKey z) := by
      rw [same_key_iffW]
      exact exists_congr fun z => and_congr_right fun hz =>
        hs z (List.mem_append_left _ hz) _ List.mem_cons_self
    have h2 := same_entry_foW (k := k) (he _ List.mem_cons_self)
      fun y hy => ⟨hk _ List.mem_cons_self y hy, hv _ List.mem_cons_self y hy⟩
    simp only [entryVal] at h2
    rw [same_entries_of_with.eq_def]; dsimp only
    rw [Bool.and_eq_true, Bool.or_eq_true, ih, h1, h2]
    have ek : entryKey (.MapEntry k v) = k := rfl
    simp only [List.forall_mem_cons, ek, canonDE, lookupC, ite_true]
    refine ⟨fun ⟨ha, hb⟩ => ⟨fun hn => ha.resolve_left fun ⟨z, hz, h⟩ => hn z hz h.symm,
      fun x hx hn => ?_⟩, fun ⟨ha, hb⟩ => ⟨?_, fun x hx hn => ?_⟩⟩
    · by_cases hc : canonD k = canonD (entryKey x)
      · rw [ite_eq_left hc, ← hc]
        exact ha.resolve_left fun ⟨z, hz, h⟩ => hn z hz (h.symm.trans hc)
      · rw [ite_eq_right hc]; exact hb x hx ⟨hc, hn⟩
    · by_cases h : ∃ z ∈ seen, canonD k = canonD (entryKey z)
      · exact .inl h
      · exact .inr (ha fun z hz hc => h ⟨z, hz, hc.symm⟩)
    · have := hb x hx hn.2
      rwa [ite_eq_right hn.1] at this

/-- The entries of `xs` have the values that lookups of their keys find in `ys`, where the keys and
the values are the same where their normal forms are. -/
theorem same_entries_foW {xs ys : List MapEntry} {e δ : Value}
    (hs : ∀ z ∈ xs, ∀ x ∈ xs,
      (sameRW O qa P n (entryKey x) (entryKey z) ↔ canonD (entryKey x) = canonD (entryKey z)))
    (hk : ∀ x ∈ xs, ∀ y ∈ ys,
      (sameRW O qa P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y)))
    (hv : ∀ x ∈ xs, ∀ y ∈ ys,
      (sameRW O qa P n (entryVal x) (entryVal y) ↔ canonD (entryVal x) = canonD (entryVal y)))
    (he : ∀ x ∈ xs, (sameRW O qa P n (entryVal x) e ↔ canonD (entryVal x) = canonD e)) :
    same_entries_of_with O qa P n [] xs ys e = true ↔ ∀ x ∈ xs,
      lookupC (canonDE xs) (canonD (entryKey x)) δ =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e) := by
  rw [same_entries_foW' (δ := δ) (by simpa using hs) hk hv he]; simp

theorem same_entry_lookupW {k v e : Value} : ∀ {ys : List MapEntry},
    (∀ y ∈ ys, (sameRW O qa P n k (entryKey y) ↔ canonD k = canonD (entryKey y))) →
    (same_entry_with O qa P n ys e k v = true ↔ sameRW O qa P n v (lookupK (eqKey k) ys e))
  | [], _ => by rw [same_entry_with.eq_def]; simp [lookupK, clsE, sameRW]
  | .MapEntry k2 v2 :: ys, h => by
    have hk := h _ List.mem_cons_self
    simp only [entryKey, sameRW] at hk
    rw [same_entry_with.eq_def, lookupK_cons]; dsimp only
    have ek : entryKey (.MapEntry k2 v2) = k2 := rfl
    by_cases hc : canonD k = canonD k2
    · rw [dite_eq_left (hk.2 hc), ite_eq_left (eqKey_eq_iff.mpr (ek ▸ hc.symm))]; rfl
    · rw [dite_eq_right (mt hk.1 hc), ite_eq_right fun he => hc (ek ▸ eqKey_eq_iff.mp he).symm]
      exact same_entry_lookupW fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The entries that no entry before them hides have values that are the same as what lookups of
their keys find in `ys`, where the keys are the same where their normal forms are. -/
theorem same_entries_lookupW {ys : List MapEntry} {e δ : Value} : ∀ {xs seen : List MapEntry},
    (∀ z ∈ seen ++ xs, ∀ x ∈ xs,
      (sameRW O qa P n (entryKey x) (entryKey z) ↔ canonD (entryKey x) = canonD (entryKey z))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameRW O qa P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y))) →
    (same_entries_of_with O qa P n seen xs ys e = true ↔ ∀ x ∈ xs,
      (∀ z ∈ seen, eqKey (entryKey z) ≠ eqKey (entryKey x)) →
      sameRW O qa P n (lookupK (eqKey (entryKey x)) xs δ) (lookupK (eqKey (entryKey x)) ys e))
  | [], seen, _, _ => by rw [same_entries_of_with.eq_def]; simp
  | .MapEntry k v :: xs, seen, hs, hk => by
    have ih := same_entries_lookupW (ys := ys) (e := e) (δ := δ) (xs := xs)
      (seen := .MapEntry k v :: seen)
      (fun z hz x hx => hs z (by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto) x
        (List.mem_cons_of_mem _ hx))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    have h1 : same_key_with O qa P n seen k = true ↔ ∃ z ∈ seen, eqKey k = eqKey (entryKey z) := by
      rw [same_key_iffW]
      exact exists_congr fun z => and_congr_right fun hz =>
        (hs z (List.mem_append_left _ hz) _ List.mem_cons_self).trans eqKey_eq_iff.symm
    have h2 := same_entry_lookupW (v := v) (e := e) (k := k) fun y hy => hk _ List.mem_cons_self y hy
    rw [same_entries_of_with.eq_def]; dsimp only
    rw [Bool.and_eq_true, Bool.or_eq_true, ih, h1, h2]
    have ek : entryKey (.MapEntry k v) = k := rfl
    have ev : entryVal (.MapEntry k v) = v := rfl
    simp only [List.forall_mem_cons, ek, ev, lookupK_cons, ite_true]
    refine ⟨fun ⟨ha, hb⟩ => ⟨fun hn => ha.resolve_left fun ⟨z, hz, h⟩ => hn z hz h.symm,
      fun x hx hn => ?_⟩, fun ⟨ha, hb⟩ => ⟨?_, fun x hx hn => ?_⟩⟩
    · by_cases hc : eqKey k = eqKey (entryKey x)
      · rw [ite_eq_left hc, ← hc]
        exact ha.resolve_left fun ⟨z, hz, h⟩ => hn z hz (h.symm.trans hc)
      · rw [ite_eq_right hc]; exact hb x hx ⟨hc, hn⟩
    · by_cases h : ∃ z ∈ seen, eqKey k = eqKey (entryKey z)
      · exact .inl h
      · exact .inr (ha fun z hz hc => h ⟨z, hz, hc.symm⟩)
    · have := hb x hx hn.2
      rwa [ite_eq_right hn.1] at this

theorem same_mapW (hn : 0 < n) {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : keysInf P k = true) :
    sameRW O qa P n (.MapV k t xs d) (.MapV k' t' ys e) ↔ sameRW O qa P n d e ∧
      same_entries_of_with O qa P n [] xs ys e = true ∧ same_entries_of_with O qa P n [] ys xs d = true := by
  rw [sameRW, same_upto_with.eq_def]; simp [not_le.mpr hn, sameRW, keys_cover_keysInf hk]

theorem same_stepW (hO : O.SoundRest) (hn : 0 < n) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameRW O qa P n a b ↔ canonD a = canonD b)) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameRW O qa P n a b ↔ canonD a = canonD b)
  | .RefinementType _ U _, a, b, hs, hT, hK, ha, hb => by
    simp only [foTy] at hT
    rw [valTy_refine] at ha hb
    exact same_stepW hO hn IH U a b hs hT (FoKeys.refine hK) ha hb
  | .IntegerType, a, b, _, hT, hK, ha, hb | .BooleanType, a, b, _, hT, hK, ha, hb
  | .UnitType, a, b, _, hT, hK, ha, hb | .CharType, a, b, _, hT, hK, ha, hb
  | .RealType, a, b, _, hT, hK, ha, hb | .StringType, a, b, _, hT, hK, ha, hb
  | .BVType _ _, a, b, _, hT, hK, ha, hb | .FPType _ _, a, b, _, hT, hK, ha, hb
  | .RoundingModeType, a, b, _, hT, hK, ha, hb | .TypeParameter _, a, b, _, hT, hK, ha, hb => by
    have h := fun m => value_eq_canonD (n := m) hO hT hK ha hb
    refine (same_value_eqW hn (by simp only [valTy] at ha; exact ha)).trans ?_
    simp [h]
  | .TupleType Ts, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [same_tupleW hn, sames_foW IH hT (FoKeys.tuple hK) ha hb
      (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
      (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega)]
    simp [canonD]
  | .ADTType sn tps, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [same_adtW hn (sort_equality_none_of_fo hF hT)]
        by_cases hcd : c = d
        · subst hcd
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [sames_foW IH (ctorTys_foTys hF hT) (FoKeys.ctorTys hF hK) ha.2 hb.2
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; omega)]
          simp [canonD]
        · simp [canonD, hcd]
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    have hc : ∀ x ∈ xs, ∀ y ∈ ys, (sameRW O qa P n x y ↔ canonD y = canonD x) ∧
        (sameRW O qa P n y x ↔ canonD x = canonD y) := fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨(IH U x y (by omega) hT (FoKeys.set hK) (ha x hx) (hb y hy)).trans eq_comm,
        (IH U y x (by omega) hT (FoKeys.set hK) (hb y hy) (ha x hx)).trans eq_comm⟩
    rw [same_setW hn, canonD_set_eq]
    exact and_congr
      (forall₂_congr fun x hx => exists_congr fun y => and_congr_right fun hy => (hc x hx y hy).1)
      (forall₂_congr fun y hy => exists_congr fun x => and_congr_right fun hx => (hc x hx y hy).2)
  | .MapType K V, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    have hki := FoKeys.keysInf hK ha.1.2
    replace ha := ha.1.1
    replace hb := hb.1.1
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have sz : ∀ z ∈ xs ++ ys, (sizeOf (entryKey z) < s ∧ valTy (pCs P) (pSs P) K (entryKey z) = true) ∧
        sizeOf (entryVal z) < s ∧ valTy (pCs P) (pSs P) V (entryVal z) = true := fun z hz => by
      have hz' : sizeOf z < s ∧ valTy (pCs P) (pSs P) K (entryKey z) = true ∧
          valTy (pCs P) (pSs P) V (entryVal z) = true := by
        rcases List.mem_append.mp hz with hz | hz
        · have := List.sizeOf_lt_of_mem hz
          exact ⟨by omega, ha.1 _ hz⟩
        · have := List.sizeOf_lt_of_mem hz
          exact ⟨by omega, hb.1 _ hz⟩
      obtain ⟨z1, z2⟩ := z
      simp only [entryKey, entryVal, MapEntry.MapEntry.sizeOf_spec] at hz' ⊢
      exact ⟨⟨by omega, hz'.2.1⟩, by omega, hz'.2.2⟩
    have hKs : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys,
        (sameRW O qa P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y)) :=
      fun x hx y hy => IH K _ _ (max_lt (sz x hx).1.1 (sz y hy).1.1) hT.1 (FoKeys.mapK hK) (sz x hx).1.2 (sz y hy).1.2
    have hV : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys,
        (sameRW O qa P n (entryVal x) (entryVal y) ↔ canonD (entryVal x) = canonD (entryVal y)) :=
      fun x hx y hy => IH V _ _ (max_lt (sz x hx).2.1 (sz y hy).2.1) hT.2 (FoKeys.mapV hK) (sz x hx).2.2 (sz y hy).2.2
    have hd : sizeOf d < s := by omega
    have he : sizeOf e < s := by omega
    have hVd : ∀ x ∈ xs ++ ys, (sameRW O qa P n (entryVal x) d ↔ canonD (entryVal x) = canonD d) :=
      fun x hx => IH V _ _ (max_lt (sz x hx).2.1 hd) hT.2 (FoKeys.mapV hK) (sz x hx).2.2 ha.2
    have hVe : ∀ x ∈ xs ++ ys, (sameRW O qa P n (entryVal x) e ↔ canonD (entryVal x) = canonD e) :=
      fun x hx => IH V _ _ (max_lt (sz x hx).2.1 he) hT.2 (FoKeys.mapV hK) (sz x hx).2.2 hb.2
    have inl : ∀ x ∈ xs, x ∈ xs ++ ys := fun x hx => List.mem_append_left _ hx
    have inr : ∀ y ∈ ys, y ∈ xs ++ ys := fun y hy => List.mem_append_right _ hy
    rw [same_mapW hn hki, canonD_map_eq, IH V d e (max_lt hd he) hT.2 (FoKeys.mapV hK) ha.2 hb.2,
      same_entries_foW (fun x hx y hy => hKs y (inl y hy) x (inl x hx))
        (fun x hx y hy => hKs x (inl x hx) y (inr y hy)) (fun x hx y hy => hV x (inl x hx) y (inr y hy))
        (fun x hx => hVe x (inl x hx)) (δ := canonD d),
      same_entries_foW (fun x hx y hy => hKs y (inr y hy) x (inr x hx))
        (fun x hx y hy => hKs x (inr x hx) y (inl y hy)) (fun x hx y hy => hV x (inr x hx) y (inl y hy))
        (fun x hx => hVd x (inr x hx)) (δ := canonD e)]
  | .BagType _, _, _, _, hT, _, _, _ | .FunctionType _ _, _, _, _, hT, _, _, _
  | .PropType, _, _, _, hT, _, _, _ | .PiType _ _, _, _, _, hT, _, _, _
  | .SigmaType _ _, _, _, _, hT, _, _, _ => by simp [foTy] at hT

/-- At a first-order type, the values that are the same are those of the same normal form. -/
theorem same_foW (hO : O.SoundRest) (hn : 0 < n) {T : Ty} {a b : Value} (hT : FoTy P T)
    (hTk : FoKeys P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    sameRW O qa P n a b ↔ canonD a = canonD b := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameRW O qa P n a b ↔ canonD a = canonD b) from h _ T a b (Nat.lt_succ_self _) hT hTk ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact same_stepW hO hn ih

end Fo

end Inox.Joined
