/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SameTcv
public import Inox.Joined.FoEq
public import Inox.TypingClass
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
# `same-upto` of the semantics tells what evaluation finds of values

`sameR n`, `same-upto` of `semantics.md` at the depth `n`, is a relation of `SameUpto`
(`sameUpto_sameR`): at first-order types, it holds of the values of the same normal form
(`same_fo`), so of a value and itself, whatever elements, keys and entries it repeats. A closure is
`congruent` where it takes arguments that are the same to results that are (`congruent_of_takesSame`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- The values are the same at the depth `n`, as `same-upto` of `semantics.md` says. -/
def sameR (O : Oracle) (P : Program) (n : Int) (a b : Value) : Prop := same_upto O P n a b = true

/-! ## The parts of values -/

theorem same_zero {n : Int} (hn : n ≤ 0) (a b : Value) : sameR O P n a b := by
  rw [sameR, same_upto.eq_def]; simp [hn]

theorem all_same_iff {n : Int} : ∀ {xs ys : List Value},
    all_same_upto O P n xs ys = true ↔ List.Forall₂ (sameR O P n) xs ys
  | [], [] => by rw [all_same_upto.eq_def]; simp
  | [], _ :: _ => by rw [all_same_upto.eq_def]; simp
  | _ :: _, [] => by rw [all_same_upto.eq_def]; simp
  | x :: xs, y :: ys => by
    rw [all_same_upto.eq_def]
    simp [List.forall₂_cons, all_same_iff (xs := xs) (ys := ys), sameR]

theorem same_member_iff {n : Int} {v : Value} : ∀ {xs : List Value},
    same_member O P n xs v = true ↔ ∃ x ∈ xs, sameR O P n v x
  | [] => by rw [same_member.eq_def]; simp
  | x :: xs => by
    rw [same_member.eq_def]; simp [same_member_iff (xs := xs), sameR]

theorem same_subset_iff {n : Int} {ys : List Value} : ∀ {xs : List Value},
    same_subset O P n xs ys = true ↔ ∀ x ∈ xs, ∃ y ∈ ys, sameR O P n x y
  | [] => by rw [same_subset.eq_def]; simp
  | x :: xs => by
    rw [same_subset.eq_def]; simp [same_subset_iff (xs := xs), same_member_iff]

theorem same_tuple {n : Int} (hn : 0 < n) {xs ys : List Value} :
    sameR O P n (.TupleV xs) (.TupleV ys) ↔ List.Forall₂ (sameR O P n) xs ys := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, all_same_iff]

theorem same_adt {n : Int} (hn : 0 < n) {c d : Id} {t t' : List Ty} {xs ys : List Value}
    (hc : sort_equality P c = none) :
    sameR O P n (.ADTV c t xs) (.ADTV d t' ys) ↔ c = d ∧ List.Forall₂ (sameR O P n) xs ys := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, all_same_iff, hc]

theorem same_set {n : Int} (hn : 0 < n) {t t' : Ty} {xs ys : List Value} :
    sameR O P n (.SetV t xs) (.SetV t' ys) ↔ (∀ x ∈ xs, ∃ y ∈ ys, sameR O P n x y) ∧
      ∀ y ∈ ys, ∃ x ∈ xs, sameR O P n y x := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, same_subset_iff]

theorem same_clo {n : Int} (hn : 0 < n) {ps : List Param} {b : Expr} {e : Env} {g : Value} :
    sameR O P n (.ClosureV ps b e) g ↔ (∃ ps' b' e', g = .ClosureV ps' b' e') ∧
      ∀ vs, O.have_types P (.Env [] []) vs
          (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
        (∀ m x, apply O P true m (.ClosureV ps b e) vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
        ∃ m x y, apply O P true m (.ClosureV ps b e) vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧
          sameR O P (n - 1) x y := by
  rw [sameR, same_upto.eq_def]
  cases g <;> simp [not_le.mpr hn, sameR, and_assoc]
  exact forall_congr' fun vs => by
    cases O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) <;> simp

/-- A value without parts that evaluation tells apart is the same as another where the equality of
the semantics finds them equal. -/
theorem same_value_eq {n : Int} (hn : 0 < n) {T : Ty} {a b : Value} (ha : baseV T a = true) :
    sameR O P n a b ↔ ∃ m, O.value_eq P m a b = .Ok true := by
  rw [sameR, same_upto.eq_def]
  cases T <;> cases a <;> simp only [baseV, Bool.false_eq_true] at ha <;> simp [not_le.mpr hn]

/-! ## First-order values -/

section Fo
variable {n : Int}

/-- Values that are the same where their normal forms are, position by position. -/
theorem sames_fo {s : Nat} (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameR O P n a b ↔ canonD a = canonD b)) :
    ∀ {Ts : List Ty} {xs ys : List Value}, foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
      (∀ T ∈ Ts, FoKeys P T) →
      valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
      (∀ x ∈ xs, sizeOf x < s) → (∀ y ∈ ys, sizeOf y < s) →
      (List.Forall₂ (sameR O P n) xs ys ↔ canonDs xs = canonDs ys)
  | [], [], [], _, _, _, _, _, _ => by simp
  | T :: Ts, x :: xs, y :: ys, hT, hK, hx, hy, hsx, hsy => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hx hy
    simp only [List.forall₂_cons, canonDs, List.cons.injEq]
    exact and_congr (IH T x y (max_lt (hsx x List.mem_cons_self) (hsy y List.mem_cons_self))
      hT.1 (hK T List.mem_cons_self) hx.1 hy.1)
      (sames_fo IH hT.2 (fun U hU => hK U (List.mem_cons_of_mem _ hU)) hx.2 hy.2
        (fun z hz => hsx z (List.mem_cons_of_mem _ hz)) (fun z hz => hsy z (List.mem_cons_of_mem _ hz)))
  | [], _ :: _, _, _, _, hx, _, _, _ | [], _, _ :: _, _, _, _, hy, _, _ => by simp [valTys] at *
  | _ :: _, [], _, _, _, hx, _, _, _ | _ :: _, _, [], _, _, _, hy, _, _ => by simp [valTys] at *

theorem same_key_iff {k : Value} : ∀ {seen : List MapEntry},
    same_key O P n seen k = true ↔ ∃ z ∈ seen, sameR O P n k (entryKey z)
  | [] => by rw [same_key.eq_def]; simp
  | .MapEntry z v :: seen => by
    rw [same_key.eq_def]; simp [same_key_iff (seen := seen), sameR, entryKey]

/-- The value `v` of the key `k` is the same as what a lookup of `k` finds, where the keys and the
values are the same where their normal forms are. -/
theorem same_entry_fo {k v e : Value} (he : sameR O P n v e ↔ canonD v = canonD e) :
    ∀ {ys : List MapEntry},
    (∀ y ∈ ys, (sameR O P n k (entryKey y) ↔ canonD k = canonD (entryKey y)) ∧
      (sameR O P n v (entryVal y) ↔ canonD v = canonD (entryVal y))) →
    (same_entry O P n ys e k v = true ↔ canonD v = lookupC (canonDE ys) (canonD k) (canonD e))
  | [], _ => by rw [same_entry.eq_def]; simpa [canonDE, lookupC, sameR] using he
  | .MapEntry k2 v2 :: ys, h => by
    obtain ⟨hk, hv⟩ := h _ List.mem_cons_self
    simp only [entryKey, entryVal, sameR] at hk hv
    rw [same_entry.eq_def]; dsimp only
    simp only [canonDE, lookupC]
    by_cases hc : canonD k = canonD k2
    · rw [dite_eq_left (hk.2 hc), ite_eq_left hc.symm]; exact hv
    · rw [dite_eq_right (mt hk.1 hc), ite_eq_right (Ne.symm hc)]
      exact same_entry_fo he fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The entries that no entry before them hides have the values that lookups of their keys find in
`ys`, where the keys and the values are the same where their normal forms are. -/
theorem same_entries_fo' {ys : List MapEntry} {e δ : Value} : ∀ {xs seen : List MapEntry},
    (∀ z ∈ seen ++ xs, ∀ x ∈ xs,
      (sameR O P n (entryKey x) (entryKey z) ↔ canonD (entryKey x) = canonD (entryKey z))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameR O P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameR O P n (entryVal x) (entryVal y) ↔ canonD (entryVal x) = canonD (entryVal y))) →
    (∀ x ∈ xs, (sameR O P n (entryVal x) e ↔ canonD (entryVal x) = canonD e)) →
    (same_entries_of O P n seen xs ys e = true ↔ ∀ x ∈ xs,
      (∀ z ∈ seen, canonD (entryKey z) ≠ canonD (entryKey x)) →
      lookupC (canonDE xs) (canonD (entryKey x)) δ =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e))
  | [], seen, _, _, _, _ => by rw [same_entries_of.eq_def]; simp
  | .MapEntry k v :: xs, seen, hs, hk, hv, he => by
    have ih := same_entries_fo' (ys := ys) (e := e) (δ := δ) (xs := xs)
      (seen := .MapEntry k v :: seen)
      (fun z hz x hx => hs z (by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto) x
        (List.mem_cons_of_mem _ hx))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx)) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => he x (List.mem_cons_of_mem _ hx))
    have h1 : same_key O P n seen k = true ↔ ∃ z ∈ seen, canonD k = canonD (entryKey z) := by
      rw [same_key_iff]
      exact exists_congr fun z => and_congr_right fun hz =>
        hs z (List.mem_append_left _ hz) _ List.mem_cons_self
    have h2 := same_entry_fo (k := k) (he _ List.mem_cons_self)
      fun y hy => ⟨hk _ List.mem_cons_self y hy, hv _ List.mem_cons_self y hy⟩
    simp only [entryVal] at h2
    rw [same_entries_of.eq_def]; dsimp only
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
theorem same_entries_fo {xs ys : List MapEntry} {e δ : Value}
    (hs : ∀ z ∈ xs, ∀ x ∈ xs,
      (sameR O P n (entryKey x) (entryKey z) ↔ canonD (entryKey x) = canonD (entryKey z)))
    (hk : ∀ x ∈ xs, ∀ y ∈ ys,
      (sameR O P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y)))
    (hv : ∀ x ∈ xs, ∀ y ∈ ys,
      (sameR O P n (entryVal x) (entryVal y) ↔ canonD (entryVal x) = canonD (entryVal y)))
    (he : ∀ x ∈ xs, (sameR O P n (entryVal x) e ↔ canonD (entryVal x) = canonD e)) :
    same_entries_of O P n [] xs ys e = true ↔ ∀ x ∈ xs,
      lookupC (canonDE xs) (canonD (entryKey x)) δ =
        lookupC (canonDE ys) (canonD (entryKey x)) (canonD e) := by
  rw [same_entries_fo' (δ := δ) (by simpa using hs) hk hv he]; simp

theorem same_entry_lookup {k v e : Value} : ∀ {ys : List MapEntry},
    (∀ y ∈ ys, (sameR O P n k (entryKey y) ↔ canonD k = canonD (entryKey y))) →
    (same_entry O P n ys e k v = true ↔ sameR O P n v (lookupK (eqKey k) ys e))
  | [], _ => by rw [same_entry.eq_def]; simp [lookupK, clsE, sameR]
  | .MapEntry k2 v2 :: ys, h => by
    have hk := h _ List.mem_cons_self
    simp only [entryKey, sameR] at hk
    rw [same_entry.eq_def, lookupK_cons]; dsimp only
    have ek : entryKey (.MapEntry k2 v2) = k2 := rfl
    by_cases hc : canonD k = canonD k2
    · rw [dite_eq_left (hk.2 hc), ite_eq_left (eqKey_eq_iff.mpr (ek ▸ hc.symm))]; rfl
    · rw [dite_eq_right (mt hk.1 hc), ite_eq_right fun he => hc (ek ▸ eqKey_eq_iff.mp he).symm]
      exact same_entry_lookup fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The entries that no entry before them hides have values that are the same as what lookups of
their keys find in `ys`, where the keys are the same where their normal forms are. -/
theorem same_entries_lookup {ys : List MapEntry} {e δ : Value} : ∀ {xs seen : List MapEntry},
    (∀ z ∈ seen ++ xs, ∀ x ∈ xs,
      (sameR O P n (entryKey x) (entryKey z) ↔ canonD (entryKey x) = canonD (entryKey z))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameR O P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y))) →
    (same_entries_of O P n seen xs ys e = true ↔ ∀ x ∈ xs,
      (∀ z ∈ seen, eqKey (entryKey z) ≠ eqKey (entryKey x)) →
      sameR O P n (lookupK (eqKey (entryKey x)) xs δ) (lookupK (eqKey (entryKey x)) ys e))
  | [], seen, _, _ => by rw [same_entries_of.eq_def]; simp
  | .MapEntry k v :: xs, seen, hs, hk => by
    have ih := same_entries_lookup (ys := ys) (e := e) (δ := δ) (xs := xs)
      (seen := .MapEntry k v :: seen)
      (fun z hz x hx => hs z (by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto) x
        (List.mem_cons_of_mem _ hx))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    have h1 : same_key O P n seen k = true ↔ ∃ z ∈ seen, eqKey k = eqKey (entryKey z) := by
      rw [same_key_iff]
      exact exists_congr fun z => and_congr_right fun hz =>
        (hs z (List.mem_append_left _ hz) _ List.mem_cons_self).trans eqKey_eq_iff.symm
    have h2 := same_entry_lookup (v := v) (e := e) (k := k) fun y hy => hk _ List.mem_cons_self y hy
    rw [same_entries_of.eq_def]; dsimp only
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

theorem same_map (hn : 0 < n) {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (hk : keysInf P k = true) :
    sameR O P n (.MapV k t xs d) (.MapV k' t' ys e) ↔ sameR O P n d e ∧
      same_entries_of O P n [] xs ys e = true ∧ same_entries_of O P n [] ys xs d = true := by
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, sameR, keys_cover_keysInf hk]

/-- Maps whose defaults and entries are the same are the same, whatever their keys. -/
theorem same_map_of (hn : 0 < n) {k t k' t' : Ty} {xs ys : List MapEntry} {d e : Value}
    (h : sameR O P n d e ∧ same_entries_of O P n [] xs ys e = true ∧
      same_entries_of O P n [] ys xs d = true) :
    sameR O P n (.MapV k t xs d) (.MapV k' t' ys e) := by
  simp only [sameR] at h
  rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, h]


/-- The value `v` of the key `k` is the same as what a lookup of the class of `k` finds, where the
keys are the same where they are of one class. -/
theorem same_entry_cls {k v e : Value} : ∀ {ys : List MapEntry},
    (∀ y ∈ ys, sameR O P n k (entryKey y) ↔ eqKey k = eqKey (entryKey y)) →
    (same_entry O P n ys e k v = true ↔ sameR O P n v (lookupK (eqKey k) ys e))
  | [], _ => by rw [same_entry.eq_def]; simp [lookupK, clsE, sameR]
  | .MapEntry k2 v2 :: ys, h => by
    have hk := h _ List.mem_cons_self
    simp only [entryKey, sameR] at hk
    rw [same_entry.eq_def]; dsimp only
    rw [lookupK_cons]
    simp only [entryKey, entryVal]
    by_cases hc : eqKey k = eqKey k2
    · have hc' : eqKey k2 = eqKey k := hc.symm
      rw [dite_eq_left (hk.2 hc)]
      simp only [hc', ite_true]; rfl
    · have hc' : ¬eqKey k2 = eqKey k := Ne.symm hc
      rw [dite_eq_right (mt hk.1 hc)]
      simp only [hc', ite_false]
      exact same_entry_cls fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- The entries that no entry before them hides have the values that lookups of their classes of
keys find in `ys`, where the keys are the same where they are of one class. -/
theorem same_entries_cls {ys : List MapEntry} {e : Value} : ∀ {xs seen : List MapEntry} {d : Value},
    (∀ x ∈ xs, ∀ z ∈ seen ++ xs,
      (sameR O P n (entryKey x) (entryKey z) ↔ eqKey (entryKey x) = eqKey (entryKey z))) →
    (∀ x ∈ xs, ∀ y ∈ ys,
      (sameR O P n (entryKey x) (entryKey y) ↔ eqKey (entryKey x) = eqKey (entryKey y))) →
    (same_entries_of O P n seen xs ys e = true ↔ ∀ x ∈ xs,
      (∀ z ∈ seen, eqKey (entryKey z) ≠ eqKey (entryKey x)) →
      sameR O P n (lookupK (eqKey (entryKey x)) xs d) (lookupK (eqKey (entryKey x)) ys e))
  | [], seen, _, _, _ => by rw [same_entries_of.eq_def]; simp
  | .MapEntry k v :: xs, seen, d, hs, hk => by
    have ih := same_entries_cls (ys := ys) (e := e) (xs := xs) (seen := .MapEntry k v :: seen) (d := d)
      (fun x hx z hz => hs x (List.mem_cons_of_mem _ hx) z (by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢; tauto))
      (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    have h1 : same_key O P n seen k = true ↔ ∃ z ∈ seen, eqKey k = eqKey (entryKey z) := by
      rw [same_key_iff]
      exact exists_congr fun z => and_congr_right fun hz =>
        hs _ List.mem_cons_self z (List.mem_append_left _ hz)
    have h2 := same_entry_cls (k := k) (v := v) (e := e) (ys := ys) (hk _ List.mem_cons_self)
    rw [same_entries_of.eq_def]; dsimp only
    rw [Bool.and_eq_true, Bool.or_eq_true, ih, h1, h2]
    have ek : entryKey (.MapEntry k v) = k := rfl
    simp only [List.forall_mem_cons, ek, lookupK_cons, entryVal, ite_true]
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

theorem same_step (hO : O.SoundRest) (hn : 0 < n) {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameR O P n a b ↔ canonD a = canonD b)) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameR O P n a b ↔ canonD a = canonD b)
  | .RefinementType _ U _, a, b, hs, hT, hK, ha, hb => by
    simp only [foTy] at hT
    rw [valTy_refine] at ha hb
    exact same_step hO hn IH U a b hs hT (FoKeys.refine hK) ha hb
  | .IntegerType, a, b, _, hT, hK, ha, hb | .BooleanType, a, b, _, hT, hK, ha, hb
  | .UnitType, a, b, _, hT, hK, ha, hb | .CharType, a, b, _, hT, hK, ha, hb
  | .RealType, a, b, _, hT, hK, ha, hb | .StringType, a, b, _, hT, hK, ha, hb
  | .BVType _ _, a, b, _, hT, hK, ha, hb | .FPType _ _, a, b, _, hT, hK, ha, hb
  | .RoundingModeType, a, b, _, hT, hK, ha, hb | .TypeParameter _, a, b, _, hT, hK, ha, hb => by
    have h := fun m => value_eq_canonD (n := m) hO hT hK ha hb
    refine (same_value_eq hn (by simp only [valTy] at ha; exact ha)).trans ?_
    simp [h]
  | .TupleType Ts, a, b, hs, hT, hK, ha, hb => by
    cases a <;> simp [valTy, baseV] at ha
    rename_i xs
    cases b <;> simp [valTy, baseV] at hb
    rename_i ys
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [same_tuple hn, sames_fo IH hT (FoKeys.tuple hK) ha hb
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
        rw [same_adt hn (sort_equality_none_of_fo hF hT)]
        by_cases hcd : c = d
        · subst hcd
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          rw [sames_fo IH (ctorTys_foTys hF hT) (FoKeys.ctorTys hF hK) ha.2 hb.2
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
    have hc : ∀ x ∈ xs, ∀ y ∈ ys, (sameR O P n x y ↔ canonD y = canonD x) ∧
        (sameR O P n y x ↔ canonD x = canonD y) := fun x hx y hy => by
      have h1 := List.sizeOf_lt_of_mem hx; have h2 := List.sizeOf_lt_of_mem hy
      exact ⟨(IH U x y (by omega) hT (FoKeys.set hK) (ha x hx) (hb y hy)).trans eq_comm,
        (IH U y x (by omega) hT (FoKeys.set hK) (hb y hy) (ha x hx)).trans eq_comm⟩
    rw [same_set hn, canonD_set_eq]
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
        (sameR O P n (entryKey x) (entryKey y) ↔ canonD (entryKey x) = canonD (entryKey y)) :=
      fun x hx y hy => IH K _ _ (max_lt (sz x hx).1.1 (sz y hy).1.1) hT.1 (FoKeys.mapK hK) (sz x hx).1.2 (sz y hy).1.2
    have hV : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys,
        (sameR O P n (entryVal x) (entryVal y) ↔ canonD (entryVal x) = canonD (entryVal y)) :=
      fun x hx y hy => IH V _ _ (max_lt (sz x hx).2.1 (sz y hy).2.1) hT.2 (FoKeys.mapV hK) (sz x hx).2.2 (sz y hy).2.2
    have hd : sizeOf d < s := by omega
    have he : sizeOf e < s := by omega
    have hVd : ∀ x ∈ xs ++ ys, (sameR O P n (entryVal x) d ↔ canonD (entryVal x) = canonD d) :=
      fun x hx => IH V _ _ (max_lt (sz x hx).2.1 hd) hT.2 (FoKeys.mapV hK) (sz x hx).2.2 ha.2
    have hVe : ∀ x ∈ xs ++ ys, (sameR O P n (entryVal x) e ↔ canonD (entryVal x) = canonD e) :=
      fun x hx => IH V _ _ (max_lt (sz x hx).2.1 he) hT.2 (FoKeys.mapV hK) (sz x hx).2.2 hb.2
    have inl : ∀ x ∈ xs, x ∈ xs ++ ys := fun x hx => List.mem_append_left _ hx
    have inr : ∀ y ∈ ys, y ∈ xs ++ ys := fun y hy => List.mem_append_right _ hy
    rw [same_map hn hki, canonD_map_eq, IH V d e (max_lt hd he) hT.2 (FoKeys.mapV hK) ha.2 hb.2,
      same_entries_fo (fun x hx y hy => hKs y (inl y hy) x (inl x hx))
        (fun x hx y hy => hKs x (inl x hx) y (inr y hy)) (fun x hx y hy => hV x (inl x hx) y (inr y hy))
        (fun x hx => hVe x (inl x hx)) (δ := canonD d),
      same_entries_fo (fun x hx y hy => hKs y (inr y hy) x (inr x hx))
        (fun x hx y hy => hKs x (inr x hx) y (inl y hy)) (fun x hx y hy => hV x (inr x hx) y (inl y hy))
        (fun x hx => hVd x (inr x hx)) (δ := canonD e)]
  | .BagType _, _, _, _, hT, _, _, _ | .FunctionType _ _, _, _, _, hT, _, _, _
  | .PropType, _, _, _, hT, _, _, _ | .PiType _ _, _, _, _, hT, _, _, _
  | .SigmaType _ _, _, _, _, hT, _, _, _ => by simp [foTy] at hT

/-- At a first-order type, the values that are the same are those of the same normal form. -/
theorem same_fo (hO : O.SoundRest) (hn : 0 < n) {T : Ty} {a b : Value} (hT : FoTy P T)
    (hTk : FoKeys P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true) :
    sameR O P n a b ↔ canonD a = canonD b := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s →
      foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → FoKeys P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      (sameR O P n a b ↔ canonD a = canonD b) from h _ T a b (Nat.lt_succ_self _) hT hTk ha hb
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact same_step hO hn ih

/-- Maps of first-order keys are the same when their defaults are, and the lookups of the classes of
their keys. -/
theorem same_map_cls (hO : O.SoundRest) (hn : 0 < n) {K : Ty} (hK : FoTy P K) (hKk : FoKeys P K)
    {k t k' t' : Ty} (hki : keysInf P k = true) {xs ys : List MapEntry} {d e : Value}
    (hk : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) K (entryKey x) = true) :
    sameR O P n (.MapV k t xs d) (.MapV k' t' ys e) ↔ sameR O P n d e ∧
      (∀ x ∈ xs, sameR O P n (lookupK (eqKey (entryKey x)) xs d) (lookupK (eqKey (entryKey x)) ys e)) ∧
      ∀ y ∈ ys, sameR O P n (lookupK (eqKey (entryKey y)) ys e) (lookupK (eqKey (entryKey y)) xs d) := by
  have key : ∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys,
      (sameR O P n (entryKey a) (entryKey b) ↔ eqKey (entryKey a) = eqKey (entryKey b)) :=
    fun a ha b hb => (same_fo hO hn hK hKk (hk a ha) (hk b hb)).trans eqKey_eq_iff.symm
  rw [same_map hn hki,
    same_entries_cls (d := d) (fun x hx z hz => key x (List.mem_append_left _ hx) z
      (List.mem_append_left _ (by simpa using hz)))
      (fun x hx y hy => key x (List.mem_append_left _ hx) y (List.mem_append_right _ hy)),
    same_entries_cls (d := e) (fun x hx z hz => key x (List.mem_append_right _ hx) z
      (List.mem_append_right _ (by simpa using hz)))
      (fun x hx y hy => key x (List.mem_append_right _ hx) y (List.mem_append_left _ hy))]
  simp

end Fo

/-! ## The relation, and congruence -/

theorem same_count_rb {n : Int} {V : Value → Prop} (hE : ∀ v w, V v → V w → (sameR O P n v w ↔ canonD v = canonD w))
    {v : Value} (hv : V v) {xs ys : List BagEntry} (h : RB (fun x y => canonD x = canonD y) xs ys) :
    (∀ x k, .BagEntry x k ∈ xs → V x) → (∀ y k, .BagEntry y k ∈ ys → V y) →
      same_count O P n xs v = same_count O P n ys v := by
  induction h with
  | nil => exact fun _ _ => rfl
  | @cons a b k as bs h t ih =>
    intro hx hy
    have e : sameR O P n v a ↔ sameR O P n v b := by
      rw [hE v a hv (hx _ _ (.head _)), hE v b hv (hy _ _ (.head _)), h]
    rw [same_count.eq_def, same_count.eq_def O P n (_ :: bs)]
    simp only [ih (fun x k h => hx x k (.tail _ h)) fun y k h => hy y k (.tail _ h)]
    simp only [sameR] at e
    by_cases ha : same_upto O P n v a = true
    · simp [ha, e.1 ha]
    · have hb : same_upto O P n v b = false := by simpa using fun h => ha (e.2 h)
      simp [ha, hb]

theorem same_count_zero {n : Int} {v : Value} : ∀ {xs : List BagEntry}, same_element O P n xs v = false →
    same_count O P n xs v = 0
  | [], _ => by rw [same_count.eq_def]
  | .BagEntry x k :: xs, h => by
    rw [same_element.eq_def] at h
    simp only [Bool.or_eq_false_iff] at h
    rw [same_count.eq_def]
    simp [h.1, same_count_zero h.2]

theorem same_counts_of {n : Int} {V : Value → Prop} (hr : ∀ v, V v → sameR O P n v v) {ys : List BagEntry} :
    ∀ {xs seen : List BagEntry}, (∀ x k, .BagEntry x k ∈ xs → V x) →
      (∀ v, V v → same_count O P n seen v + same_count O P n xs v = same_count O P n ys v) →
      same_counts O P n seen xs ys = true
  | [], _, _, _ => by rw [same_counts.eq_def]
  | .BagEntry x k :: xs, seen, hx, hc => by
    have step : ∀ (l : List BagEntry) (v : Value), same_count O P n (.BagEntry x k :: l) v =
        (if same_upto O P n v x = true then k else 0) + same_count O P n l v := fun l v => by
      rw [same_count.eq_def]
      by_cases h : same_upto O P n v x = true <;> simp [h]
    have h0 := hx x k (.head _)
    rw [same_counts.eq_def]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, same_counts_of hr (fun y m h => hx y m (.tail _ h)) fun v hv => ?_⟩
    · by_cases he : same_element O P n seen x = true
      · exact .inl he
      · refine .inr ?_
        have := hc x h0
        rw [same_count_zero (by simpa using he), step] at this
        have hr := hr x h0
        simp only [sameR] at hr
        simp only [hr, ite_true] at this
        omega
    · have := hc v hv
      rw [step] at this ⊢
      omega

theorem sameUpto_sameR (hO : O.SoundRest) : SameUpto O P (sameR O P) where
  zero hn := same_zero hn _ _
  clo hn := same_clo hn
  tuple hn := same_tuple hn
  adt {_ s _ c _ _ _ _ _ _} hn hs hF := same_adt hn (by
    cases hc : sort_equality P c with
    | none => rfl
    | some f => rw [sortEq_of_ctorTys hF hc] at hs; cases hs)
  set hn := same_set hn
  bag {n K t t' xs ys} hn hK hKk hx hy h := by
    have hE : ∀ v w, valTy (pCs P) (pSs P) K v = true → valTy (pCs P) (pSs P) K w = true →
        (sameR O P n v w ↔ canonD v = canonD w) := fun v w hv hw => same_fo hO hn hK hKk hv hw
    have hr : ∀ v, valTy (pCs P) (pSs P) K v = true → sameR O P n v v := fun v hv => (hE v v hv hv).2 rfl
    have z : ∀ v, same_count O P n [] v = 0 := fun v => by rw [same_count.eq_def]
    have hc := fun v hv => same_count_rb hE (v := v) hv h hx hy
    rw [sameR, same_upto.eq_def]
    simp only [not_le.mpr hn, dite_false, Bool.and_eq_true]
    exact ⟨same_counts_of hr hx fun v hv => by rw [z, Int.zero_add, hc v hv],
      same_counts_of hr hy fun v hv => by rw [z, Int.zero_add, hc v hv]⟩
  eq {_ s _ c _ _ _ _} hn hs hF := by
    obtain ⟨f, hf⟩ := sort_equality_of_sortEq hF hs
    rw [sameR, same_upto.eq_def]; simp [not_le.mpr hn, hf]
  fo hn hT hTk ha hb := same_fo hO hn hT hTk ha hb
  map {n _ _ _ _ _ xs ys _ _} hn hK hKk hki hx hy := by
    have key : ∀ x ∈ xs ++ ys, ∀ y ∈ xs ++ ys, (sameR O P n (entryKey x) (entryKey y) ↔
        canonD (entryKey x) = canonD (entryKey y)) := by
      have hv : ∀ x ∈ xs ++ ys, valTy (pCs P) (pSs P) _ (entryKey x) = true := fun x hm =>
        (List.mem_append.mp hm).elim (hx x) (hy x)
      exact fun x hx y hy => same_fo hO hn hK hKk (hv x hx) (hv y hy)
    have inl : ∀ x ∈ xs, x ∈ xs ++ ys := fun x hx => List.mem_append_left _ hx
    have inr : ∀ y ∈ ys, y ∈ xs ++ ys := fun y hy => List.mem_append_right _ hy
    rw [same_map hn hki, same_entries_lookup (fun z hz x hx => key x (inl x hx) z (inl z hz))
        (fun x hx y hy => key x (inl x hx) y (inr y hy)),
      same_entries_lookup (fun z hz x hx => key x (inr x hx) z (inr z hz))
        (fun x hx y hy => key x (inr x hx) y (inl y hy))]
    simp only [List.not_mem_nil, false_imp_iff, implies_true, true_imp_iff]
    exact .rfl

/-- More fuel keeps the results of calls, whatever answers the oracle is given. -/
theorem applyMono_withAnswers (hO : O.Sound) (qa : Question → Bool) :
    ApplyMono (O.withAnswers qa) P :=
  fun n m h f vs x hx => by
    rw [← Inox.QEquiv.apply_with_eq] at hx ⊢
    exact (Inox.BridgeWith.apply_mono_all hO h f vs).ok hx

/-- The closure takes arguments that Inox gives the types of its parameters and that are the same
at every depth to results that are, as `congruent` of `semantics.md` asks. -/
def TakesSame (O : Oracle) (P : Program) (ps : List Param) (b : Expr) (e : Env) : Prop :=
  ∀ vs ws,
    O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
    O.have_types P (.Env [] []) ws
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
    (∀ n, 0 < n → List.Forall₂ (sameR O P n) vs ws) →
    (∀ m x, apply O P true m (.ClosureV ps b e) vs ≠ .Ok x ∧
      apply O P true m (.ClosureV ps b e) ws ≠ .Ok x) ∨
    ∃ m x y, apply O P true m (.ClosureV ps b e) vs = .Ok x ∧
      apply O P true m (.ClosureV ps b e) ws = .Ok y ∧ ∀ n, sameR O P n x y

/-- A closure is congruent where it takes arguments that are the same to results that are, whatever
the answers to the questions that agree with determination. -/
theorem congruent_of_takesSame (hTW : O.Answered) {ps : List Param} {b : Expr}
    {e : Env} (h : ∀ qa, O.ConsistentC qa → TakesSame (O.withAnswers qa) P ps b e) :
    O.congruent P (.ClosureV ps b e) = true := by
  refine hTW.detC (.congruent P (.ClosureV ps b e)) _ (hTW.step fun qa hqa => ?_)
  have h := h qa hqa
  rw [show O.rhsWith qa = (O.withAnswers qa).rhsWith (O.withAnswers qa).answer by
    rw [Oracle.rhsWith_withAnswers, Oracle.answer_withAnswers]]
  revert h
  generalize O.withAnswers qa = O
  intro h
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs ws
  simp only [Oracle.answer, apply_with_answer', same_upto_with_answer, all_same_upto_with_answer]
  by_cases hv : O.have_types P (.Env [] []) vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true
  swap
  · simp [hv]
  by_cases hw : O.have_types P (.Env [] []) ws
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true
  swap
  · simp [hw]
  by_cases hs : ∀ n, all_same_upto O P n vs ws = true
  swap
  · simp [hs]
  have := h vs ws hv hw fun n _ => all_same_iff.1 (hs n)
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  refine .inr ?_
  rcases this with h | ⟨m, x, y, hx, hy, hxy⟩
  · exact .inl fun m x => by simp [(h m x).1, (h m x).2]
  · refine .inr ⟨m, x, y, ?_⟩
    simp only [apply_with_answer', same_upto_with_answer, hx, hy, decide_true, Bool.and_self,
      Bool.true_and, decide_eq_true_eq]
    exact hxy

/-- The value is the same as itself at every depth, whatever the answers to the questions that agree
with determination. -/
def SelfSame (O : Oracle) (P : Program) (v : Value) : Prop :=
  ∀ qa, O.ConsistentC qa → ∀ n, sameR (O.withAnswers qa) P n v v

theorem sameR_base (hO : O.SoundRest) {n : Int} {T : Ty} {v : Value} (h : baseV T v = true) :
    sameR O P n v v := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  refine (same_value_eq (by omega) h).2 ⟨0, ?_⟩
  cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true] at h <;> rw [hO.value_eq] <;> simp

theorem sameR_set_nil {n : Int} {t : Ty} : sameR O P n (.SetV t []) (.SetV t []) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · exact (same_set (by omega)).2 (by simp)

theorem sameR_bag_nil {n : Int} {t : Ty} : sameR O P n (.BagV t []) (.BagV t []) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · rw [sameR, same_upto.eq_def]; simp [hn, same_counts.eq_def]

theorem sameR_map_nil {n : Int} {k t : Ty} {d : Value} (h : sameR O P n d d) :
    sameR O P n (.MapV k t [] d) (.MapV k t [] d) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · exact same_map_of (by omega) ⟨h, by rw [same_entries_of.eq_def], by rw [same_entries_of.eq_def]⟩

theorem sameR_adt {n : Int} {c : Id} {t t' : List Ty} {xs ys : List Value}
    (hc : sort_equality P c = none) (h : List.Forall₂ (sameR O P n) xs ys) :
    sameR O P n (.ADTV c t xs) (.ADTV c t' ys) := by
  by_cases hn : n ≤ 0
  · exact same_zero hn _ _
  · exact (same_adt (by omega) hc).2 ⟨rfl, h⟩

end Inox.Joined
